//! Explicit opt-in plain-English local IO runner (`bean effects <path>`).
//!
//! Strictly outside the verifier:
//! - Requires an explicit `effects <Name>` header (never executes `program`, `model`, or `theory`).
//! - Restricts all file writes to a fresh per-run temp sandbox with non-destructive `create_new` / append.
//! - Restricts all TCP, UDP, DNS, and local HTTP endpoints to loopback (`127.0.0.1` / `::1` / `localhost`).

mod async_io;
mod files;
mod net;
mod parse;

use std::collections::HashMap;
use std::fs;
use std::io::{self, Write};
use std::net::SocketAddr;
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};

use async_io::{
    check_timeout_ms, race_http_get, resolve_loopback_host, CancelToken, LocalHttpServer,
};
use files::{FileHandle, TempSandbox};
use net::{TcpListenerHandle, TcpStreamHandle, UdpHandle, MAX_NET_SEND_REPEAT};
use parse::{parse_script, Action, ExpectCheck};

#[derive(Debug, Clone, PartialEq, Eq)]
enum Value {
    Text(String),
    Int(i64),
}

impl Value {
    fn display(&self) -> String {
        match self {
            Value::Text(s) => s.clone(),
            Value::Int(n) => n.to_string(),
        }
    }
}

enum Handle {
    File(FileHandle),
    TcpListener(TcpListenerHandle),
    TcpStream(TcpStreamHandle),
    Udp(UdpHandle),
    LocalHttp(LocalHttpServer),
    Cancel(CancelToken),
}

struct Runtime<'a> {
    sandbox: TempSandbox,
    started: Instant,
    vars: HashMap<String, Value>,
    handles: HashMap<String, Handle>,
    out: &'a mut dyn Write,
}

/// Entry point invoked by `bean effects <path>`.
pub fn run(path: &str) -> Result<(), String> {
    let mut stdout = io::stdout().lock();
    run_file(Path::new(path), &mut stdout)
}

fn run_file(path: &Path, out: &mut dyn Write) -> Result<(), String> {
    let source = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    run_source(&source, out).map_err(|e| format!("{}: {e}", path.display()))
}

fn run_source(source: &str, out: &mut dyn Write) -> Result<(), String> {
    let script = parse_script(source)?;
    let sandbox = TempSandbox::new()?;
    let mut rt = Runtime {
        sandbox,
        started: Instant::now(),
        vars: HashMap::new(),
        handles: HashMap::new(),
        out,
    };
    for step in &script.steps {
        rt.exec(&step.action)
            .map_err(|e| format!("line {}: {e}", step.line))?;
    }
    writeln!(
        rt.out,
        "EFFECTS OK ({}: {} steps).",
        script.name,
        script.steps.len()
    )
    .map_err(|e| format!("failed to write effects summary: {e}"))?;
    Ok(())
}

impl<'a> Runtime<'a> {
    fn exec(&mut self, action: &Action) -> Result<(), String> {
        match action {
            // B29: Files
            Action::CreateTempFile { handle, spec } => {
                let fh = FileHandle::create_temp(&mut self.sandbox, spec)?;
                self.handles.insert(handle.clone(), Handle::File(fh));
            }
            Action::OpenReadFile { handle, spec } => {
                let fh = FileHandle::open_read(&self.sandbox, spec)?;
                self.handles.insert(handle.clone(), Handle::File(fh));
            }
            Action::OpenAppendFile { handle, spec } => {
                let fh = FileHandle::open_append(&self.sandbox, spec)?;
                self.handles.insert(handle.clone(), Handle::File(fh));
            }
            Action::WriteFile { handle, payload } => {
                self.file_mut(handle)?.write_payload(handle, payload)?;
            }
            Action::FlushFile { handle } => {
                self.file_mut(handle)?.flush(handle)?;
            }
            Action::FileSize { handle, out } => {
                let sz = self.file_mut(handle)?.size(handle)?;
                self.vars.insert(out.clone(), Value::Int(sz));
            }
            Action::FilePosition { handle, out } => {
                let pos = self.file_mut(handle)?.position(handle)?;
                self.vars.insert(out.clone(), Value::Int(pos));
            }
            Action::ReadBytes { handle, count, out } => {
                let data = self.file_mut(handle)?.read_bytes(handle, *count)?;
                self.vars.insert(out.clone(), Value::Text(data));
            }
            Action::ReadBytesAt {
                handle,
                count,
                offset,
                out,
            } => {
                let data = self
                    .file_mut(handle)?
                    .read_bytes_at(handle, *count, *offset)?;
                self.vars.insert(out.clone(), Value::Text(data));
            }
            Action::ReadLine { handle, out } => {
                let line = self.file_mut(handle)?.read_line(handle)?;
                self.vars.insert(out.clone(), Value::Text(line));
            }

            // B30: Loopback TCP (strictly between handles created in this script)
            Action::TcpListen { handle } => {
                let listener = TcpListenerHandle::bind_loopback()?;
                self.handles
                    .insert(handle.clone(), Handle::TcpListener(listener));
            }
            Action::TcpConnectHandle { handle, listener } => {
                let addr = self.tcp_listener_addr(listener)?;
                let stream = TcpStreamHandle::connect_loopback(addr)?;
                self.handles
                    .insert(handle.clone(), Handle::TcpStream(stream));
            }
            Action::TcpAccept { handle, listener } => {
                let stream = self.tcp_listener_mut(listener)?.accept(listener)?;
                self.handles
                    .insert(handle.clone(), Handle::TcpStream(stream));
            }
            Action::TcpSetNonblocking { handle } => {
                self.tcp_stream_mut(handle)?.set_nonblocking(handle)?;
            }
            Action::TcpSend {
                handle,
                payload,
                written_out,
            } => {
                let n = self.tcp_stream_mut(handle)?.send_payload(handle, payload)?;
                if let Some(out) = written_out {
                    self.vars.insert(out.clone(), Value::Int(n));
                }
            }
            Action::TcpSendRepeat {
                handle,
                byte,
                count,
                written_out,
            } => {
                if *count > MAX_NET_SEND_REPEAT {
                    return Err(format!(
                        "TCP send repeat count {count} exceeds limit of {MAX_NET_SEND_REPEAT} bytes"
                    ));
                }
                let buf = vec![*byte; *count];
                let n = self.tcp_stream_mut(handle)?.send_bytes(handle, &buf)?;
                self.vars.insert(written_out.clone(), Value::Int(n));
            }
            Action::TcpPollRecv {
                handle,
                count,
                state_out,
                data_out,
            } => {
                let (state, data) = self.tcp_stream_mut(handle)?.poll_recv(handle, *count)?;
                self.vars.insert(state_out.clone(), Value::Text(state));
                self.vars.insert(data_out.clone(), Value::Text(data));
            }
            Action::TcpRecv {
                handle,
                count,
                state_out,
                data_out,
            } => {
                let (state, data) = self.tcp_stream_mut(handle)?.recv(handle, *count)?;
                self.vars.insert(state_out.clone(), Value::Text(state));
                self.vars.insert(data_out.clone(), Value::Text(data));
            }
            Action::TcpShutdownWrite { handle } => {
                self.tcp_stream_mut(handle)?.shutdown_write(handle)?;
            }

            // B31: Loopback UDP (strictly between handles created in this script)
            Action::UdpBind { handle } => {
                let udp = UdpHandle::bind_loopback()?;
                self.handles.insert(handle.clone(), Handle::Udp(udp));
            }
            Action::UdpSendToHandle {
                handle,
                target,
                payload,
            } => {
                let addr = self.udp_addr(target)?;
                self.udp_mut(handle)?.send_to(handle, addr, payload)?;
            }
            Action::UdpPollRecv {
                handle,
                count,
                state_out,
                data_out,
                sender_out,
            } => {
                let (state, data, sender) = self.udp_mut(handle)?.poll_recv(handle, *count)?;
                self.vars.insert(state_out.clone(), Value::Text(state));
                self.vars.insert(data_out.clone(), Value::Text(data));
                self.vars.insert(sender_out.clone(), Value::Text(sender));
            }
            Action::UdpRecv {
                handle,
                count,
                state_out,
                data_out,
                sender_out,
            } => {
                let (state, data, sender) = self.udp_mut(handle)?.recv(handle, *count)?;
                self.vars.insert(state_out.clone(), Value::Text(state));
                self.vars.insert(data_out.clone(), Value::Text(data));
                self.vars.insert(sender_out.clone(), Value::Text(sender));
            }

            // Shared handles
            Action::AddressOf { handle, out } => {
                let addr = self.handle_addr(handle)?;
                self.vars.insert(out.clone(), Value::Text(addr.to_string()));
            }
            Action::CloseHandle { handle } => match self.handles.get_mut(handle) {
                Some(Handle::File(f)) => f.close(handle)?,
                Some(Handle::TcpListener(l)) => l.close(handle)?,
                Some(Handle::TcpStream(s)) => s.close(handle)?,
                Some(Handle::Udp(u)) => u.close(handle)?,
                Some(Handle::LocalHttp(h)) => h.stop(handle)?,
                Some(Handle::Cancel(_)) => {
                    return Err(format!(
                        "handle '{handle}' is a cancel token and cannot be closed"
                    ));
                }
                None => return Err(format!("unknown handle '{handle}'")),
            },

            // L55: Time, cancel, local DNS, controlled local HTTP
            Action::ClockNow { out } => {
                let ms = i64::try_from(self.started.elapsed().as_millis())
                    .map_err(|_| "elapsed clock exceeds i64".to_string())?;
                self.vars.insert(out.clone(), Value::Int(ms));
            }
            Action::SleepMs { ms } => {
                check_timeout_ms("sleep duration", *ms)?;
                thread::sleep(Duration::from_millis(*ms));
            }
            Action::ResolveLoopback { host, out } => {
                let ip = resolve_loopback_host(host)?;
                self.vars.insert(out.clone(), Value::Text(ip));
            }
            Action::StartLocalHttp {
                handle,
                status,
                delay_ms,
                body,
            } => {
                check_timeout_ms("local HTTP delay", *delay_ms)?;
                let srv = LocalHttpServer::start(*status, *delay_ms, body.clone())?;
                self.handles.insert(handle.clone(), Handle::LocalHttp(srv));
            }
            Action::StopLocalHttp { handle } => {
                self.local_http_mut(handle)?.stop(handle)?;
            }
            Action::NewCancelToken { handle } => {
                self.handles
                    .insert(handle.clone(), Handle::Cancel(CancelToken::new()));
            }
            Action::CancelNow { handle } => {
                self.cancel_token(handle)?.cancel();
            }
            Action::CancelAfter { handle, delay_ms } => {
                check_timeout_ms("cancel delay", *delay_ms)?;
                self.cancel_token(handle)?.cancel_after(*delay_ms);
            }
            Action::RaceTimerCancel {
                delay_ms,
                token,
                out,
            } => {
                check_timeout_ms("timer duration", *delay_ms)?;
                let tok = self.cancel_token(token)?;
                let cancelled = tok.wait_until_cancelled(Duration::from_millis(*delay_ms));
                let outcome = if cancelled { "cancelled" } else { "timed_out" };
                self.vars
                    .insert(out.clone(), Value::Text(outcome.to_string()));
            }
            Action::RaceHttpGet {
                server,
                path,
                token,
                timeout_ms,
                outcome_out,
                status_out,
                body_out,
            } => {
                check_timeout_ms("HTTP timeout", *timeout_ms)?;
                let addr = self.local_http_addr(server)?;
                let tok = self.cancel_token(token)?;
                let (outcome, status, body) = race_http_get(addr, path, tok, *timeout_ms)?;
                self.vars.insert(outcome_out.clone(), Value::Text(outcome));
                self.vars.insert(status_out.clone(), Value::Int(status));
                self.vars.insert(body_out.clone(), Value::Text(body));
            }

            // Assertions & output
            Action::Expect { var, check } => {
                let actual = self
                    .vars
                    .get(var)
                    .ok_or_else(|| format!("unknown variable '{var}'"))?
                    .clone();
                self.check_expect(var, &actual, check)?;
            }
            Action::ExpectFailure { contains, inner } => match self.exec(inner) {
                Ok(()) => {
                    return Err(format!(
                        "expected failure containing \"{contains}\", but action succeeded"
                    ));
                }
                Err(msg) => {
                    if !msg.contains(contains.as_str()) {
                        return Err(format!(
                            "expected failure containing \"{contains}\", got \"{msg}\""
                        ));
                    }
                }
            },
            Action::PrintText(msg) => {
                writeln!(self.out, "{msg}").map_err(|e| format!("output write failed: {e}"))?;
            }
            Action::PrintVar(var) => {
                let val = self
                    .vars
                    .get(var)
                    .ok_or_else(|| format!("unknown variable '{var}'"))?;
                writeln!(self.out, "{var} = {}", val.display())
                    .map_err(|e| format!("output write failed: {e}"))?;
            }
        }
        Ok(())
    }

    fn check_expect(&self, var: &str, actual: &Value, check: &ExpectCheck) -> Result<(), String> {
        match check {
            ExpectCheck::EqText(expected) => match actual {
                Value::Text(s) if s == expected => Ok(()),
                _ => Err(format!(
                    "expectation failed: '{var}' was {:?}, expected \"{}\"",
                    actual.display(),
                    expected
                )),
            },
            ExpectCheck::EqInt(expected) => match actual {
                Value::Int(n) if n == expected => Ok(()),
                _ => Err(format!(
                    "expectation failed: '{var}' was {}, expected {expected}",
                    actual.display()
                )),
            },
            ExpectCheck::AtLeast(min) => match actual {
                Value::Int(n) if *n >= *min => Ok(()),
                _ => Err(format!(
                    "expectation failed: '{var}' was {}, expected at least {min}",
                    actual.display()
                )),
            },
            ExpectCheck::LessThan(max) => match actual {
                Value::Int(n) if *n < *max => Ok(()),
                _ => Err(format!(
                    "expectation failed: '{var}' was {}, expected less than {max}",
                    actual.display()
                )),
            },
            ExpectCheck::EqVar(other) => {
                let rhs = self
                    .vars
                    .get(other)
                    .ok_or_else(|| format!("unknown variable '{other}'"))?;
                if actual == rhs {
                    Ok(())
                } else {
                    Err(format!(
                        "expectation failed: '{var}' ({}) did not equal '{other}' ({})",
                        actual.display(),
                        rhs.display()
                    ))
                }
            }
            ExpectCheck::StartsWith(prefix) => match actual {
                Value::Text(s) if s.starts_with(prefix.as_str()) => Ok(()),
                _ => Err(format!(
                    "expectation failed: '{var}' ({:?}) did not start with \"{prefix}\"",
                    actual.display()
                )),
            },
        }
    }

    fn file_mut(&mut self, name: &str) -> Result<&mut FileHandle, String> {
        match self.handles.get_mut(name) {
            Some(Handle::File(f)) => Ok(f),
            Some(_) => Err(format!("handle '{name}' is not a file")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn tcp_listener_mut(&mut self, name: &str) -> Result<&mut TcpListenerHandle, String> {
        match self.handles.get_mut(name) {
            Some(Handle::TcpListener(l)) => Ok(l),
            Some(_) => Err(format!("handle '{name}' is not a TCP listener")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn tcp_stream_mut(&mut self, name: &str) -> Result<&mut TcpStreamHandle, String> {
        match self.handles.get_mut(name) {
            Some(Handle::TcpStream(s)) => Ok(s),
            Some(_) => Err(format!("handle '{name}' is not a TCP socket")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn udp_mut(&mut self, name: &str) -> Result<&mut UdpHandle, String> {
        match self.handles.get_mut(name) {
            Some(Handle::Udp(u)) => Ok(u),
            Some(_) => Err(format!("handle '{name}' is not a UDP socket")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn local_http_mut(&mut self, name: &str) -> Result<&mut LocalHttpServer, String> {
        match self.handles.get_mut(name) {
            Some(Handle::LocalHttp(h)) => Ok(h),
            Some(_) => Err(format!("handle '{name}' is not a local HTTP server")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn cancel_token(&mut self, name: &str) -> Result<&mut CancelToken, String> {
        match self.handles.get_mut(name) {
            Some(Handle::Cancel(t)) => Ok(t),
            Some(_) => Err(format!("handle '{name}' is not a cancel token")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn tcp_listener_addr(&self, name: &str) -> Result<SocketAddr, String> {
        match self.handles.get(name) {
            Some(Handle::TcpListener(l)) => l.addr(name),
            Some(_) => Err(format!("handle '{name}' is not a TCP listener")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn udp_addr(&self, name: &str) -> Result<SocketAddr, String> {
        match self.handles.get(name) {
            Some(Handle::Udp(u)) => u.addr(name),
            Some(_) => Err(format!("handle '{name}' is not a UDP socket")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn local_http_addr(&self, name: &str) -> Result<SocketAddr, String> {
        match self.handles.get(name) {
            Some(Handle::LocalHttp(h)) => h.addr(name),
            Some(_) => Err(format!("handle '{name}' is not a local HTTP server")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }

    fn handle_addr(&self, name: &str) -> Result<SocketAddr, String> {
        match self.handles.get(name) {
            Some(Handle::TcpListener(l)) => l.addr(name),
            Some(Handle::TcpStream(s)) => s.local_addr(name),
            Some(Handle::Udp(u)) => u.addr(name),
            Some(Handle::LocalHttp(h)) => h.addr(name),
            Some(_) => Err(format!("handle '{name}' does not have a network address")),
            None => Err(format!("unknown handle '{name}'")),
        }
    }
}
