use std::fmt;

#[derive(Debug, Clone)]
pub(crate) struct Script {
    pub name: String,
    pub steps: Vec<Step>,
}

#[derive(Debug, Clone)]
pub(crate) struct Step {
    pub line: usize,
    pub action: Action,
}

#[derive(Debug, Clone)]
pub(crate) enum Payload {
    Text(String),
    Bytes(Vec<u8>),
    Empty,
}

const MAX_SCRIPT_STEPS: usize = 1024;
const MAX_HEX_BYTES: usize = 64 * 1024;

#[derive(Debug, Clone)]
pub(crate) enum PathSpec {
    TempText(String),
    TempBytes(Vec<u8>),
}

#[derive(Debug, Clone)]
pub(crate) enum ExpectCheck {
    EqText(String),
    EqInt(i64),
    AtLeast(i64),
    LessThan(i64),
    EqVar(String),
    StartsWith(String),
}

#[derive(Debug, Clone)]
pub(crate) enum Action {
    // B29: Safe local files
    CreateTempFile {
        handle: String,
        spec: PathSpec,
    },
    OpenReadFile {
        handle: String,
        spec: PathSpec,
    },
    OpenAppendFile {
        handle: String,
        spec: PathSpec,
    },
    WriteFile {
        handle: String,
        payload: Payload,
    },
    FlushFile {
        handle: String,
    },
    FileSize {
        handle: String,
        out: String,
    },
    FilePosition {
        handle: String,
        out: String,
    },
    ReadBytes {
        handle: String,
        count: usize,
        out: String,
    },
    ReadBytesAt {
        handle: String,
        count: usize,
        offset: u64,
        out: String,
    },
    ReadLine {
        handle: String,
        out: String,
    },

    // B30: Loopback TCP (strictly between handles created in this script)
    TcpListen {
        handle: String,
    },
    TcpConnectHandle {
        handle: String,
        listener: String,
    },
    TcpAccept {
        handle: String,
        listener: String,
    },
    TcpSetNonblocking {
        handle: String,
    },
    TcpSend {
        handle: String,
        payload: Payload,
        written_out: Option<String>,
    },
    TcpSendRepeat {
        handle: String,
        byte: u8,
        count: usize,
        written_out: String,
    },
    TcpPollRecv {
        handle: String,
        count: usize,
        state_out: String,
        data_out: String,
    },
    TcpRecv {
        handle: String,
        count: usize,
        state_out: String,
        data_out: String,
    },
    TcpShutdownWrite {
        handle: String,
    },

    // B31: Loopback UDP (strictly between handles created in this script)
    UdpBind {
        handle: String,
    },
    UdpSendToHandle {
        handle: String,
        target: String,
        payload: Payload,
    },
    UdpPollRecv {
        handle: String,
        count: usize,
        state_out: String,
        data_out: String,
        sender_out: String,
    },
    UdpRecv {
        handle: String,
        count: usize,
        state_out: String,
        data_out: String,
        sender_out: String,
    },

    // Shared handle utilities
    AddressOf {
        handle: String,
        out: String,
    },
    CloseHandle {
        handle: String,
    },

    // L55: Time, cancellation, local DNS, controlled local HTTP
    ClockNow {
        out: String,
    },
    SleepMs {
        ms: u64,
    },
    ResolveLoopback {
        host: String,
        out: String,
    },
    StartLocalHttp {
        handle: String,
        status: u16,
        delay_ms: u64,
        body: String,
    },
    StopLocalHttp {
        handle: String,
    },
    NewCancelToken {
        handle: String,
    },
    CancelNow {
        handle: String,
    },
    CancelAfter {
        handle: String,
        delay_ms: u64,
    },
    RaceTimerCancel {
        delay_ms: u64,
        token: String,
        out: String,
    },
    RaceHttpGet {
        server: String,
        path: String,
        token: String,
        timeout_ms: u64,
        outcome_out: String,
        status_out: String,
        body_out: String,
    },

    // Verification / inspection inside scripts
    Expect {
        var: String,
        check: ExpectCheck,
    },
    ExpectFailure {
        contains: String,
        inner: Box<Action>,
    },
    PrintText(String),
    PrintVar(String),
}

impl fmt::Display for Payload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Payload::Text(s) => write!(f, "\"{s}\""),
            Payload::Bytes(b) => write!(f, "bytes({}B)", b.len()),
            Payload::Empty => write!(f, "empty"),
        }
    }
}

pub(crate) fn parse_script(source: &str) -> Result<Script, String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    let mut lines = Vec::new();
    for (idx, raw) in source.lines().enumerate() {
        let line_no = idx + 1;
        let stripped = strip_comment(raw).trim();
        if !stripped.is_empty() {
            lines.push((line_no, stripped));
        }
    }
    let Some(&(first_line, header)) = lines.first() else {
        return Err("empty effects file; expected header 'effects <Name>'".to_string());
    };
    let Some(name) = header
        .strip_prefix("effects ")
        .map(str::trim)
        .filter(|n| !n.is_empty())
    else {
        return Err(format!(
            "line {first_line}: 'bean effects' requires an explicit 'effects <Name>' header (verification files are never run with local IO)"
        ));
    };

    if lines.len().saturating_sub(1) > MAX_SCRIPT_STEPS {
        return Err(format!(
            "effects script has {} steps, exceeding limit of {MAX_SCRIPT_STEPS}",
            lines.len().saturating_sub(1)
        ));
    }
    let mut steps = Vec::with_capacity(lines.len().saturating_sub(1));
    for &(line_no, text) in &lines[1..] {
        let action = parse_action(text, line_no)?;
        steps.push(Step {
            line: line_no,
            action,
        });
    }
    Ok(Script {
        name: name.to_string(),
        steps,
    })
}

fn strip_comment(line: &str) -> &str {
    let mut in_quotes = false;
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
        } else if ch == '"' {
            in_quotes = true;
        } else if ch == '#' {
            return &line[..i];
        }
    }
    line
}

fn parse_action(text: &str, line: usize) -> Result<Action, String> {
    if let Some(rest) = text.strip_prefix("expect failure ") {
        let (contains, after) = parse_quoted_prefix(rest.trim(), line)?;
        let inner_text = after.trim().strip_prefix("on ").ok_or_else(|| {
            format!("line {line}: expected 'on <action>' after expect failure message")
        })?;
        if contains.is_empty() || inner_text.trim().starts_with("expect failure ") {
            return Err(format!(
                "line {line}: give one expected error and one action"
            ));
        }
        let inner = parse_action(inner_text.trim(), line)?;
        return Ok(Action::ExpectFailure {
            contains,
            inner: Box::new(inner),
        });
    }

    if let Some(rest) = text.strip_prefix("expect ") {
        return parse_expect(rest.trim(), line);
    }

    if let Some(rest) = text.strip_prefix("print ") {
        let rest = rest.trim();
        if rest.starts_with('"') {
            let (msg, tail) = parse_quoted_prefix(rest, line)?;
            ensure_empty(tail, line)?;
            return Ok(Action::PrintText(msg));
        }
        return Ok(Action::PrintVar(parse_ident(rest, line)?));
    }

    // B29: Files
    if let Some(rest) = text.strip_prefix("create temp file ") {
        let (handle, after) = split_keyword(rest, " named ", line)?;
        let spec = parse_temp_path_spec(after.trim(), line)?;
        return Ok(Action::CreateTempFile {
            handle: parse_ident(handle, line)?,
            spec,
        });
    }
    if let Some(rest) = text.strip_prefix("open file ") {
        if let Some((handle, after)) = try_split_keyword(rest, " for reading ") {
            let after = after.trim();
            if !(after.starts_with("temp ") || after.starts_with("temp bytes ")) {
                return Err(format!(
                    "line {line}: reading is only allowed on script-created temp files (use 'temp \"<name>\"')"
                ));
            }
            let spec = parse_temp_path_spec(after, line)?;
            return Ok(Action::OpenReadFile {
                handle: parse_ident(handle, line)?,
                spec,
            });
        }
        if let Some((handle, after)) = try_split_keyword(rest, " for appending ") {
            let after = after.trim();
            if !(after.starts_with("temp ") || after.starts_with("temp bytes ")) {
                return Err(format!(
                    "line {line}: appending is only allowed on script-created temp files (use 'temp \"<name>\"')"
                ));
            }
            let spec = parse_temp_path_spec(after, line)?;
            return Ok(Action::OpenAppendFile {
                handle: parse_ident(handle, line)?,
                spec,
            });
        }
        return Err(format!(
            "line {line}: expected 'for reading <path>' or 'for appending <temp path>'"
        ));
    }
    if let Some(rest) = text.strip_prefix("write ") {
        let (handle, after) = split_first_word(rest, line)?;
        let payload = parse_payload(after.trim(), line)?;
        return Ok(Action::WriteFile {
            handle: parse_ident(handle, line)?,
            payload,
        });
    }
    if let Some(rest) = text.strip_prefix("flush ") {
        return Ok(Action::FlushFile {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("file size of ") {
        let (handle, out) = split_keyword(rest, " into ", line)?;
        return Ok(Action::FileSize {
            handle: parse_ident(handle, line)?,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("position of ") {
        let (handle, out) = split_keyword(rest, " into ", line)?;
        return Ok(Action::FilePosition {
            handle: parse_ident(handle, line)?,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("read line from ") {
        let (handle, out) = split_keyword(rest, " into ", line)?;
        return Ok(Action::ReadLine {
            handle: parse_ident(handle, line)?,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("read ") {
        let (count_str, after) = split_keyword(rest, " bytes from ", line)?;
        let count = parse_usize(count_str, line)?;
        if let Some((handle, after_at)) = try_split_keyword(after, " at offset ") {
            let (off_str, out) = split_keyword(after_at, " into ", line)?;
            return Ok(Action::ReadBytesAt {
                handle: parse_ident(handle, line)?,
                count,
                offset: parse_u64(off_str, line)?,
                out: parse_ident(out, line)?,
            });
        }
        let (handle, out) = split_keyword(after, " into ", line)?;
        return Ok(Action::ReadBytes {
            handle: parse_ident(handle, line)?,
            count,
            out: parse_ident(out, line)?,
        });
    }

    // B30: Loopback TCP
    if let Some(rest) = text.strip_prefix("listen tcp ") {
        let handle = rest.strip_suffix(" on loopback").ok_or_else(|| {
            format!("line {line}: tcp listeners must use 'listen tcp <name> on loopback'")
        })?;
        return Ok(Action::TcpListen {
            handle: parse_ident(handle.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("connect tcp ") {
        let (handle, target) = split_keyword(rest, " to ", line)?;
        let target = target.trim();
        if target.starts_with('"') {
            return Err(format!(
                "line {line}: TCP connect must target a listener handle created in this script; arbitrary addresses are not allowed"
            ));
        }
        return Ok(Action::TcpConnectHandle {
            handle: parse_ident(handle, line)?,
            listener: parse_ident(target, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("accept tcp ") {
        let (handle, listener) = split_keyword(rest, " from ", line)?;
        return Ok(Action::TcpAccept {
            handle: parse_ident(handle, line)?,
            listener: parse_ident(listener, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("set nonblocking on ") {
        return Ok(Action::TcpSetNonblocking {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("shutdown write on ") {
        return Ok(Action::TcpShutdownWrite {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("send tcp ") {
        let (handle, after) = split_first_word(rest, line)?;
        let after = after.trim();
        if let Some(rep) = after.strip_prefix("repeat ") {
            let (hex, after_byte) = parse_quoted_prefix(rep.trim(), line)?;
            let bytes = decode_hex(&hex, line)?;
            if bytes.len() != 1 {
                return Err(format!(
                    "line {line}: repeat byte must be exactly 1 byte (2 hex digits)"
                ));
            }
            let after_times = after_byte
                .trim()
                .strip_prefix("times ")
                .ok_or_else(|| format!("line {line}: expected 'times <count> into <var>'"))?;
            let (count_str, out) = split_keyword(after_times, " into ", line)?;
            return Ok(Action::TcpSendRepeat {
                handle: parse_ident(handle, line)?,
                byte: bytes[0],
                count: parse_usize(count_str, line)?,
                written_out: parse_ident(out, line)?,
            });
        }
        if let Some((payload_str, out)) = try_split_keyword(after, " into ") {
            return Ok(Action::TcpSend {
                handle: parse_ident(handle, line)?,
                payload: parse_payload(payload_str.trim(), line)?,
                written_out: Some(parse_ident(out, line)?),
            });
        }
        return Ok(Action::TcpSend {
            handle: parse_ident(handle, line)?,
            payload: parse_payload(after, line)?,
            written_out: None,
        });
    }
    if let Some(rest) = text.strip_prefix("poll receive tcp ") {
        let (count, handle, state_out, data_out) = parse_tcp_recv_parts(rest, line)?;
        return Ok(Action::TcpPollRecv {
            handle,
            count,
            state_out,
            data_out,
        });
    }
    if let Some(rest) = text.strip_prefix("receive tcp ") {
        let (count, handle, state_out, data_out) = parse_tcp_recv_parts(rest, line)?;
        return Ok(Action::TcpRecv {
            handle,
            count,
            state_out,
            data_out,
        });
    }

    // B31: Loopback UDP
    if let Some(rest) = text.strip_prefix("bind udp ") {
        let handle = rest.strip_suffix(" on loopback").ok_or_else(|| {
            format!("line {line}: udp sockets must use 'bind udp <name> on loopback'")
        })?;
        return Ok(Action::UdpBind {
            handle: parse_ident(handle.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("send udp ") {
        let (handle, after) = split_keyword(rest, " to ", line)?;
        let after = after.trim();
        if after.starts_with('"') {
            return Err(format!(
                "line {line}: UDP send must target a socket handle created in this script; arbitrary addresses are not allowed"
            ));
        }
        let (target, payload_str) = split_first_word(after, line)?;
        return Ok(Action::UdpSendToHandle {
            handle: parse_ident(handle, line)?,
            target: parse_ident(target, line)?,
            payload: parse_payload(payload_str.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("poll receive udp ") {
        let (count, handle, state_out, data_out, sender_out) = parse_udp_recv_parts(rest, line)?;
        return Ok(Action::UdpPollRecv {
            handle,
            count,
            state_out,
            data_out,
            sender_out,
        });
    }
    if let Some(rest) = text.strip_prefix("receive udp ") {
        let (count, handle, state_out, data_out, sender_out) = parse_udp_recv_parts(rest, line)?;
        return Ok(Action::UdpRecv {
            handle,
            count,
            state_out,
            data_out,
            sender_out,
        });
    }

    // Shared handle ops
    if let Some(rest) = text.strip_prefix("address of ") {
        let (handle, out) = split_keyword(rest, " into ", line)?;
        return Ok(Action::AddressOf {
            handle: parse_ident(handle, line)?,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("close ") {
        return Ok(Action::CloseHandle {
            handle: parse_ident(rest.trim(), line)?,
        });
    }

    // L55: Time, cancel, local DNS, controlled local HTTP
    if let Some(rest) = text.strip_prefix("clock now into ") {
        return Ok(Action::ClockNow {
            out: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("sleep ") {
        let ms = rest
            .strip_suffix(" ms")
            .ok_or_else(|| format!("line {line}: expected 'sleep <N> ms'"))?;
        return Ok(Action::SleepMs {
            ms: parse_u64(ms, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("resolve loopback ") {
        let (host, after) = parse_quoted_prefix(rest.trim(), line)?;
        let out = after
            .trim()
            .strip_prefix("into ")
            .ok_or_else(|| format!("line {line}: expected 'into <var>'"))?;
        return Ok(Action::ResolveLoopback {
            host,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("start local http server ") {
        let (handle, after_status) = split_keyword(rest, " status ", line)?;
        let (status_str, after_delay) = split_keyword(after_status, " delay ", line)?;
        let (delay_str, after_body) = split_keyword(after_delay, " ms body ", line)?;
        let (body, tail) = parse_quoted_prefix(after_body.trim(), line)?;
        ensure_empty(tail, line)?;
        let status: u16 = status_str
            .trim()
            .parse()
            .map_err(|_| format!("line {line}: invalid HTTP status '{status_str}'"))?;
        return Ok(Action::StartLocalHttp {
            handle: parse_ident(handle, line)?,
            status,
            delay_ms: parse_u64(delay_str, line)?,
            body,
        });
    }
    if let Some(rest) = text.strip_prefix("stop ") {
        return Ok(Action::StopLocalHttp {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("new cancel token ") {
        return Ok(Action::NewCancelToken {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("cancel ") {
        if let Some((handle, after)) = try_split_keyword(rest, " after ") {
            let ms = after
                .strip_suffix(" ms")
                .ok_or_else(|| format!("line {line}: expected 'cancel <tok> after <N> ms'"))?;
            return Ok(Action::CancelAfter {
                handle: parse_ident(handle, line)?,
                delay_ms: parse_u64(ms, line)?,
            });
        }
        return Ok(Action::CancelNow {
            handle: parse_ident(rest.trim(), line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("race timer ") {
        let (delay_str, after) = split_keyword(rest, " ms with cancel ", line)?;
        let (token, out) = split_keyword(after, " into ", line)?;
        return Ok(Action::RaceTimerCancel {
            delay_ms: parse_u64(delay_str, line)?,
            token: parse_ident(token, line)?,
            out: parse_ident(out, line)?,
        });
    }
    if let Some(rest) = text.strip_prefix("race http get ") {
        let (server, after_path) = split_keyword(rest, " path ", line)?;
        let (path, after_quote) = parse_quoted_prefix(after_path.trim(), line)?;
        let after_cancel = after_quote
            .trim()
            .strip_prefix("with cancel ")
            .ok_or_else(|| {
                format!("line {line}: expected 'with cancel <tok> timeout <ms> ms ...'")
            })?;
        let (token, after_timeout) = split_keyword(after_cancel, " timeout ", line)?;
        let (timeout_str, after_into) = split_keyword(after_timeout, " ms into ", line)?;
        let (outcome_out, after_status) = split_keyword(after_into, " status ", line)?;
        let (status_out, body_out) = split_keyword(after_status, " body ", line)?;
        return Ok(Action::RaceHttpGet {
            server: parse_ident(server, line)?,
            path,
            token: parse_ident(token, line)?,
            timeout_ms: parse_u64(timeout_str, line)?,
            outcome_out: parse_ident(outcome_out, line)?,
            status_out: parse_ident(status_out, line)?,
            body_out: parse_ident(body_out, line)?,
        });
    }

    Err(format!("line {line}: unknown effect statement '{text}'"))
}

fn parse_tcp_recv_parts(
    rest: &str,
    line: usize,
) -> Result<(usize, String, String, String), String> {
    let (count_str, after) = split_keyword(rest, " bytes from ", line)?;
    let (handle, after_into) = split_keyword(after, " into ", line)?;
    let (state_out, data_out) = split_keyword(after_into, " data ", line)?;
    Ok((
        parse_usize(count_str, line)?,
        parse_ident(handle, line)?,
        parse_ident(state_out, line)?,
        parse_ident(data_out, line)?,
    ))
}

fn parse_udp_recv_parts(
    rest: &str,
    line: usize,
) -> Result<(usize, String, String, String, String), String> {
    let (count_str, after) = split_keyword(rest, " bytes on ", line)?;
    let (handle, after_into) = split_keyword(after, " into ", line)?;
    let (state_out, after_data) = split_keyword(after_into, " data ", line)?;
    let (data_out, sender_out) = split_keyword(after_data, " from ", line)?;
    Ok((
        parse_usize(count_str, line)?,
        parse_ident(handle, line)?,
        parse_ident(state_out, line)?,
        parse_ident(data_out, line)?,
        parse_ident(sender_out, line)?,
    ))
}

fn parse_expect(rest: &str, line: usize) -> Result<Action, String> {
    if let Some((var, rhs)) = try_split_keyword(rest, " is at least ") {
        return Ok(Action::Expect {
            var: parse_ident(var, line)?,
            check: ExpectCheck::AtLeast(parse_i64(rhs, line)?),
        });
    }
    if let Some((var, rhs)) = try_split_keyword(rest, " is less than ") {
        return Ok(Action::Expect {
            var: parse_ident(var, line)?,
            check: ExpectCheck::LessThan(parse_i64(rhs, line)?),
        });
    }
    if let Some((var, rhs)) = try_split_keyword(rest, " starts with ") {
        let (prefix, tail) = parse_quoted_prefix(rhs.trim(), line)?;
        ensure_empty(tail, line)?;
        return Ok(Action::Expect {
            var: parse_ident(var, line)?,
            check: ExpectCheck::StartsWith(prefix),
        });
    }
    if let Some((var, rhs)) = try_split_keyword(rest, " equals ") {
        return Ok(Action::Expect {
            var: parse_ident(var, line)?,
            check: ExpectCheck::EqVar(parse_ident(rhs, line)?),
        });
    }
    if let Some((var, rhs)) = try_split_keyword(rest, " is ") {
        let rhs = rhs.trim();
        if rhs.starts_with('"') {
            let (expected, tail) = parse_quoted_prefix(rhs, line)?;
            ensure_empty(tail, line)?;
            return Ok(Action::Expect {
                var: parse_ident(var, line)?,
                check: ExpectCheck::EqText(expected),
            });
        }
        return Ok(Action::Expect {
            var: parse_ident(var, line)?,
            check: ExpectCheck::EqInt(parse_i64(rhs, line)?),
        });
    }
    Err(format!(
        "line {line}: invalid expect assertion '{rest}' (use 'is', 'equals', 'is at least', 'is less than', or 'starts with')"
    ))
}

fn parse_payload(text: &str, line: usize) -> Result<Payload, String> {
    if text == "empty" {
        return Ok(Payload::Empty);
    }
    if let Some(rest) = text.strip_prefix("text ") {
        let (s, tail) = parse_quoted_prefix(rest.trim(), line)?;
        ensure_empty(tail, line)?;
        return Ok(Payload::Text(s));
    }
    if let Some(rest) = text.strip_prefix("bytes ") {
        let (hex, tail) = parse_quoted_prefix(rest.trim(), line)?;
        ensure_empty(tail, line)?;
        return Ok(Payload::Bytes(decode_hex(&hex, line)?));
    }
    Err(format!(
        "line {line}: expected payload 'text \"...\"', 'bytes \"<hex>\"', or 'empty'"
    ))
}

fn parse_temp_path_spec(text: &str, line: usize) -> Result<PathSpec, String> {
    if let Some(rest) = text.strip_prefix("temp bytes ") {
        let (hex, tail) = parse_quoted_prefix(rest.trim(), line)?;
        ensure_empty(tail, line)?;
        return Ok(PathSpec::TempBytes(decode_hex(&hex, line)?));
    }
    if let Some(rest) = text.strip_prefix("bytes ") {
        let (hex, tail) = parse_quoted_prefix(rest.trim(), line)?;
        ensure_empty(tail, line)?;
        return Ok(PathSpec::TempBytes(decode_hex(&hex, line)?));
    }
    let inner = text.strip_prefix("temp ").unwrap_or(text).trim();
    let (name, tail) = parse_quoted_prefix(inner, line)?;
    ensure_empty(tail, line)?;
    Ok(PathSpec::TempText(name))
}

fn parse_quoted_prefix(text: &str, line: usize) -> Result<(String, &str), String> {
    let Some(rest) = text.strip_prefix('"') else {
        return Err(format!("line {line}: expected quoted string near '{text}'"));
    };
    let mut out = String::new();
    let mut chars = rest.char_indices();
    while let Some((idx, ch)) = chars.next() {
        match ch {
            '"' => return Ok((out, &rest[idx + 1..])),
            '\\' => {
                let Some((_, esc)) = chars.next() else {
                    return Err(format!("line {line}: unterminated escape sequence"));
                };
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    other => return Err(format!("line {line}: unsupported escape '\\{other}'")),
                }
            }
            other => out.push(other),
        }
    }
    Err(format!("line {line}: unterminated string literal"))
}

pub(crate) fn decode_hex(hex: &str, line: usize) -> Result<Vec<u8>, String> {
    let cleaned: String = hex.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    if cleaned.len() % 2 != 0 {
        return Err(format!(
            "line {line}: hex byte string must have even length"
        ));
    }
    if cleaned.len() / 2 > MAX_HEX_BYTES {
        return Err(format!(
            "line {line}: hex payload size {} exceeds limit of {MAX_HEX_BYTES} bytes",
            cleaned.len() / 2
        ));
    }
    let mut out = Vec::with_capacity(cleaned.len() / 2);
    for pair in cleaned.as_bytes().chunks(2) {
        let s = std::str::from_utf8(pair).map_err(|_| format!("line {line}: invalid hex"))?;
        let byte = u8::from_str_radix(s, 16)
            .map_err(|_| format!("line {line}: invalid hex byte '{s}'"))?;
        out.push(byte);
    }
    Ok(out)
}

fn try_split_keyword<'a>(text: &'a str, kw: &str) -> Option<(&'a str, &'a str)> {
    text.split_once(kw)
}

fn split_keyword<'a>(text: &'a str, kw: &str, line: usize) -> Result<(&'a str, &'a str), String> {
    text.split_once(kw)
        .ok_or_else(|| format!("line {line}: expected '{}' in '{text}'", kw.trim()))
}

fn split_first_word(text: &str, line: usize) -> Result<(&str, &str), String> {
    let trimmed = text.trim();
    match trimmed.find(char::is_whitespace) {
        Some(pos) => Ok((&trimmed[..pos], trimmed[pos..].trim())),
        None => Err(format!(
            "line {line}: incomplete statement near '{trimmed}'"
        )),
    }
}

fn parse_ident(text: &str, line: usize) -> Result<String, String> {
    let name = text.trim();
    let valid = !name.is_empty()
        && name.chars().enumerate().all(|(i, c)| {
            c == '_'
                || if i == 0 {
                    c.is_ascii_alphabetic()
                } else {
                    c.is_ascii_alphanumeric()
                }
        });
    if !valid {
        return Err(format!("line {line}: invalid identifier '{name}'"));
    }
    Ok(name.to_string())
}

fn parse_usize(text: &str, line: usize) -> Result<usize, String> {
    text.trim().parse::<usize>().map_err(|_| {
        format!(
            "line {line}: expected non-negative integer, got '{}'",
            text.trim()
        )
    })
}

fn parse_u64(text: &str, line: usize) -> Result<u64, String> {
    text.trim().parse::<u64>().map_err(|_| {
        format!(
            "line {line}: expected non-negative integer, got '{}'",
            text.trim()
        )
    })
}

fn parse_i64(text: &str, line: usize) -> Result<i64, String> {
    text.trim()
        .parse::<i64>()
        .map_err(|_| format!("line {line}: expected integer, got '{}'", text.trim()))
}

fn ensure_empty(tail: &str, line: usize) -> Result<(), String> {
    if tail.trim().is_empty() {
        Ok(())
    } else {
        Err(format!(
            "line {line}: unexpected trailing text '{}'",
            tail.trim()
        ))
    }
}
