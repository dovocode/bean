use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const MAX_HTTP_RESPONSE_BYTES: u64 = 64 * 1024;
const MAX_HTTP_CONNECTIONS: usize = 16;
pub(crate) const MAX_TIMEOUT_MS: u64 = 5_000;

pub(crate) fn check_timeout_ms(label: &str, ms: u64) -> Result<(), String> {
    if ms > MAX_TIMEOUT_MS {
        return Err(format!(
            "{label} {ms} ms exceeds maximum of {MAX_TIMEOUT_MS} ms"
        ));
    }
    Ok(())
}

pub(crate) fn resolve_loopback_host(host: &str) -> Result<String, String> {
    let clean = host.trim();
    if !(clean.eq_ignore_ascii_case("localhost") || clean == "127.0.0.1" || clean == "::1") {
        return Err(format!(
            "refusing non-loopback DNS lookup '{clean}': external endpoints are forbidden"
        ));
    }
    let addrs = (clean, 0)
        .to_socket_addrs()
        .map_err(|e| format!("loopback DNS lookup for '{clean}' failed: {e}"))?;
    for addr in addrs {
        if addr.ip().is_loopback() {
            return Ok(addr.ip().to_string());
        }
    }
    Err(format!("'{clean}' did not resolve to a loopback IP"))
}

// A script schedules cancellation before starting the race. Keep the
// earliest deadline so thread scheduling cannot reverse the two timers.
pub(crate) struct CancelToken {
    at: Option<Instant>,
}

impl CancelToken {
    pub(crate) fn new() -> Self {
        Self { at: None }
    }

    pub(crate) fn cancel(&mut self) {
        self.cancel_after(0);
    }

    pub(crate) fn cancel_after(&mut self, delay_ms: u64) {
        let next = Instant::now() + Duration::from_millis(delay_ms);
        self.at = Some(self.at.map_or(next, |old| old.min(next)));
    }

    fn deadline(&self, timeout: Duration) -> (Instant, bool) {
        let end = Instant::now() + timeout;
        match self.at {
            Some(at) if at <= end => (at, true),
            _ => (end, false),
        }
    }

    pub(crate) fn wait_until_cancelled(&self, timeout: Duration) -> bool {
        let (end, cancelled) = self.deadline(timeout);
        thread::sleep(end.saturating_duration_since(Instant::now()));
        cancelled
    }
}

pub(crate) struct LocalHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    worker: Option<JoinHandle<()>>,
}

impl LocalHttpServer {
    pub(crate) fn start(status: u16, delay_ms: u64, body: String) -> Result<Self, String> {
        if body.len() as u64 > MAX_HTTP_RESPONSE_BYTES {
            return Err(format!(
                "local HTTP response body ({} bytes) exceeds limit of {MAX_HTTP_RESPONSE_BYTES} bytes",
                body.len()
            ));
        }
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("failed to bind local loopback HTTP server: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("failed to inspect local HTTP server address: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to configure local HTTP server: {e}"))?;

        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let worker = thread::spawn(move || {
            let mut served = 0usize;
            while !stop_flag.load(Ordering::Relaxed) && served < MAX_HTTP_CONNECTIONS {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        served += 1;
                        let body = body.clone();
                        let stop_req = Arc::clone(&stop_flag);
                        thread::spawn(move || {
                            let _ = stream.set_nonblocking(false);
                            let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
                            let _ = stream.set_write_timeout(Some(Duration::from_millis(500)));
                            let mut req = [0u8; 1024];
                            let _ = stream.read(&mut req);

                            let deadline = Instant::now() + Duration::from_millis(delay_ms);
                            while Instant::now() < deadline {
                                if stop_req.load(Ordering::Relaxed) {
                                    return;
                                }
                                let rem = deadline.saturating_duration_since(Instant::now());
                                thread::sleep(rem.min(Duration::from_millis(5)));
                            }
                            if stop_req.load(Ordering::Relaxed) {
                                return;
                            }
                            let reason = match status {
                                200 => "OK",
                                201 => "Created",
                                404 => "Not Found",
                                500 => "Internal Server Error",
                                _ => "Status",
                            };
                            let response = format!(
                                "HTTP/1.1 {status} {reason}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                body.len()
                            );
                            let _ = stream.write_all(response.as_bytes());
                            let _ = stream.flush();
                        });
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => break,
                }
            }
        });

        Ok(Self {
            addr,
            stop,
            worker: Some(worker),
        })
    }

    pub(crate) fn addr(&self, name: &str) -> Result<SocketAddr, String> {
        if self.worker.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(self.addr)
    }

    pub(crate) fn stop(&mut self, name: &str) -> Result<(), String> {
        let Some(handle) = self.worker.take() else {
            return Err(format!("handle '{name}' is already closed"));
        };
        self.stop.store(true, Ordering::Relaxed);
        let _ = handle.join();
        Ok(())
    }
}

impl Drop for LocalHttpServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(handle) = self.worker.take() {
            let _ = handle.join();
        }
    }
}

pub(crate) fn race_http_get(
    addr: SocketAddr,
    path: &str,
    token: &CancelToken,
    timeout_ms: u64,
) -> Result<(String, i64, String), String> {
    if !addr.ip().is_loopback() {
        return Err(format!(
            "refusing non-loopback HTTP target '{addr}': external endpoints are forbidden"
        ));
    }
    if !path.starts_with('/') || path.contains('\r') || path.contains('\n') {
        return Err(format!("invalid local HTTP request path '{path}'"));
    }
    let timeout = Duration::from_millis(timeout_ms);
    let (end, cancelled) = token.deadline(timeout);
    let expired = || {
        Ok((
            (if cancelled { "cancelled" } else { "timed_out" }).into(),
            0,
            String::new(),
        ))
    };
    if Instant::now() >= end {
        return expired();
    }
    let (tx, rx) = mpsc::channel();
    let path_owned = path.to_string();
    thread::spawn(move || {
        let result = perform_loopback_http_get(addr, &path_owned, timeout);
        let _ = tx.send((Instant::now(), result));
    });
    // macOS may wake the receiver after both the deadline and an OS socket
    // timeout. Decide using the completion time recorded by the worker.
    match rx.recv_timeout(end.saturating_duration_since(Instant::now())) {
        Ok((finished, _)) if finished >= end => expired(),
        Ok((_, result)) => result.map(|(status, body)| ("completed".into(), status, body)),
        Err(mpsc::RecvTimeoutError::Timeout) => expired(),
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            Err("HTTP race worker disconnected unexpectedly".into())
        }
    }
}

fn perform_loopback_http_get(
    addr: SocketAddr,
    path: &str,
    io_timeout: Duration,
) -> Result<(i64, String), String> {
    let mut stream = TcpStream::connect_timeout(&addr, io_timeout)
        .map_err(|e| format!("local HTTP connect to {addr} failed: {e}"))?;
    let _ = stream.set_read_timeout(Some(io_timeout));
    let _ = stream.set_write_timeout(Some(io_timeout));

    let req = format!("GET {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n");
    stream
        .write_all(req.as_bytes())
        .map_err(|e| format!("local HTTP request write failed: {e}"))?;
    let mut raw = Vec::new();
    stream
        .take(MAX_HTTP_RESPONSE_BYTES + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("local HTTP response read failed: {e}"))?;
    if raw.len() as u64 > MAX_HTTP_RESPONSE_BYTES {
        return Err(format!(
            "local HTTP response exceeded limit of {MAX_HTTP_RESPONSE_BYTES} bytes"
        ));
    }
    let text = String::from_utf8(raw)
        .map_err(|_| "local HTTP response was not valid UTF-8".to_string())?;
    let (headers, body) = text
        .split_once("\r\n\r\n")
        .ok_or_else(|| "malformed local HTTP response (missing header separator)".to_string())?;
    let status_line = headers
        .lines()
        .next()
        .ok_or_else(|| "malformed local HTTP response (missing status line)".to_string())?;
    let status_code: i64 = status_line
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("malformed HTTP status line '{status_line}'"))?
        .parse()
        .map_err(|_| format!("invalid HTTP status code in '{status_line}'"))?;
    Ok((status_code, body.to_string()))
}
