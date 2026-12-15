use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::thread;
use std::time::{Duration, Instant};

use super::files::{format_bytes, payload_bytes};
use super::parse::Payload;

const IO_TIMEOUT: Duration = Duration::from_secs(2);
const MAX_NET_READ_BYTES: usize = 1024 * 1024;
const MAX_UDP_DATAGRAM_BYTES: usize = 65_507;
pub(crate) const MAX_NET_SEND_REPEAT: usize = 8 * 1024 * 1024;

pub(crate) struct TcpListenerHandle {
    listener: Option<TcpListener>,
    local_addr: SocketAddr,
}

impl TcpListenerHandle {
    pub(crate) fn bind_loopback() -> Result<Self, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("failed to bind loopback TCP listener: {e}"))?;
        let local_addr = listener
            .local_addr()
            .map_err(|e| format!("failed to inspect TCP listener address: {e}"))?;
        Ok(Self {
            listener: Some(listener),
            local_addr,
        })
    }

    pub(crate) fn addr(&self, name: &str) -> Result<SocketAddr, String> {
        if self.listener.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(self.local_addr)
    }

    pub(crate) fn accept(&mut self, name: &str) -> Result<TcpStreamHandle, String> {
        let listener = self
            .listener
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("cannot configure accept timeout on '{name}': {e}"))?;
        let deadline = Instant::now() + IO_TIMEOUT;
        let stream = loop {
            match listener.accept() {
                Ok((stream, _)) => break stream,
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    if Instant::now() >= deadline {
                        let _ = listener.set_nonblocking(false);
                        return Err(format!(
                            "accept on '{name}' timed out after {:?}",
                            IO_TIMEOUT
                        ));
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    let _ = listener.set_nonblocking(false);
                    return Err(format!("accept on '{name}' failed: {e}"));
                }
            }
        };
        let _ = listener.set_nonblocking(false);
        let _ = stream.set_nonblocking(false);
        let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
        let _ = stream.set_write_timeout(Some(IO_TIMEOUT));
        Ok(TcpStreamHandle {
            stream: Some(stream),
            nonblocking: false,
        })
    }

    pub(crate) fn close(&mut self, name: &str) -> Result<(), String> {
        if self.listener.take().is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(())
    }
}

pub(crate) struct TcpStreamHandle {
    stream: Option<TcpStream>,
    nonblocking: bool,
}

impl TcpStreamHandle {
    pub(crate) fn connect_loopback(addr: SocketAddr) -> Result<Self, String> {
        if !addr.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback TCP target '{addr}': external endpoints are forbidden"
            ));
        }
        let stream = TcpStream::connect_timeout(&addr, IO_TIMEOUT)
            .map_err(|e| format!("TCP connect to {addr} failed: {e}"))?;
        let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
        let _ = stream.set_write_timeout(Some(IO_TIMEOUT));
        Ok(Self {
            stream: Some(stream),
            nonblocking: false,
        })
    }

    pub(crate) fn local_addr(&self, name: &str) -> Result<SocketAddr, String> {
        let stream = self
            .stream
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        stream
            .local_addr()
            .map_err(|e| format!("failed to inspect TCP socket address for '{name}': {e}"))
    }

    pub(crate) fn set_nonblocking(&mut self, name: &str) -> Result<(), String> {
        let stream = self
            .stream
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        stream
            .set_nonblocking(true)
            .map_err(|e| format!("set_nonblocking on '{name}' failed: {e}"))?;
        self.nonblocking = true;
        Ok(())
    }

    pub(crate) fn send_payload(&mut self, name: &str, payload: &Payload) -> Result<i64, String> {
        self.send_bytes(name, payload_bytes(payload))
    }

    pub(crate) fn send_bytes(&mut self, name: &str, bytes: &[u8]) -> Result<i64, String> {
        let stream = self
            .stream
            .as_mut()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        match stream.write(bytes) {
            Ok(n) => i64::try_from(n).map_err(|_| "written byte count exceeds i64".to_string()),
            Err(e) if e.kind() == ErrorKind::WouldBlock => Ok(0),
            Err(e) => Err(format!("TCP send on '{name}' failed: {e}")),
        }
    }

    pub(crate) fn poll_recv(
        &mut self,
        name: &str,
        count: usize,
    ) -> Result<(String, String), String> {
        if count > MAX_NET_READ_BYTES {
            return Err(format!(
                "TCP receive size {count} exceeds limit of {MAX_NET_READ_BYTES} bytes"
            ));
        }
        let stream = self
            .stream
            .as_mut()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        let restore_blocking = !self.nonblocking;
        if restore_blocking {
            stream
                .set_nonblocking(true)
                .map_err(|e| format!("cannot poll '{name}': {e}"))?;
        }
        let mut buf = vec![0u8; count];
        let res = stream.read(&mut buf);
        if restore_blocking {
            let _ = stream.set_nonblocking(false);
        }
        match res {
            Ok(0) => Ok(("eof".to_string(), String::new())),
            Ok(n) => Ok(("data".to_string(), format_bytes(&buf[..n]))),
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                Ok(("pending".to_string(), String::new()))
            }
            Err(e) => Err(format!("TCP poll receive on '{name}' failed: {e}")),
        }
    }

    pub(crate) fn recv(&mut self, name: &str, count: usize) -> Result<(String, String), String> {
        if count > MAX_NET_READ_BYTES {
            return Err(format!(
                "TCP receive size {count} exceeds limit of {MAX_NET_READ_BYTES} bytes"
            ));
        }
        let stream = self
            .stream
            .as_mut()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        let restore_nonblocking = self.nonblocking;
        if restore_nonblocking {
            let _ = stream.set_nonblocking(false);
            let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
        }
        let mut buf = vec![0u8; count];
        let res = stream.read(&mut buf);
        if restore_nonblocking {
            let _ = stream.set_nonblocking(true);
        }
        match res {
            Ok(0) => Ok(("eof".to_string(), String::new())),
            Ok(n) => Ok(("data".to_string(), format_bytes(&buf[..n]))),
            Err(e) => Err(format!("TCP receive on '{name}' failed: {e}")),
        }
    }

    pub(crate) fn shutdown_write(&mut self, name: &str) -> Result<(), String> {
        let stream = self
            .stream
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        stream
            .shutdown(Shutdown::Write)
            .map_err(|e| format!("shutdown write on '{name}' failed: {e}"))
    }

    pub(crate) fn close(&mut self, name: &str) -> Result<(), String> {
        if self.stream.take().is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(())
    }
}

pub(crate) struct UdpHandle {
    socket: Option<UdpSocket>,
    local_addr: SocketAddr,
}

impl UdpHandle {
    pub(crate) fn bind_loopback() -> Result<Self, String> {
        let socket = UdpSocket::bind("127.0.0.1:0")
            .map_err(|e| format!("failed to bind loopback UDP socket: {e}"))?;
        let _ = socket.set_read_timeout(Some(IO_TIMEOUT));
        let _ = socket.set_write_timeout(Some(IO_TIMEOUT));
        let local_addr = socket
            .local_addr()
            .map_err(|e| format!("failed to inspect UDP socket address: {e}"))?;
        Ok(Self {
            socket: Some(socket),
            local_addr,
        })
    }

    pub(crate) fn addr(&self, name: &str) -> Result<SocketAddr, String> {
        if self.socket.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(self.local_addr)
    }

    pub(crate) fn send_to(
        &mut self,
        name: &str,
        target: SocketAddr,
        payload: &Payload,
    ) -> Result<(), String> {
        if !target.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback UDP target '{target}': external endpoints are forbidden"
            ));
        }
        let socket = self
            .socket
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        let bytes = payload_bytes(payload);
        if bytes.len() > MAX_UDP_DATAGRAM_BYTES {
            return Err(format!(
                "UDP payload size {} exceeds limit of {MAX_UDP_DATAGRAM_BYTES} bytes",
                bytes.len()
            ));
        }
        let sent = socket
            .send_to(bytes, target)
            .map_err(|e| format!("UDP send on '{name}' failed: {e}"))?;
        if sent != bytes.len() {
            return Err(format!(
                "UDP send on '{name}' truncated datagram ({sent} of {} bytes)",
                bytes.len()
            ));
        }
        Ok(())
    }

    pub(crate) fn poll_recv(
        &mut self,
        name: &str,
        count: usize,
    ) -> Result<(String, String, String), String> {
        if count > MAX_NET_READ_BYTES {
            return Err(format!(
                "UDP receive size {count} exceeds limit of {MAX_NET_READ_BYTES} bytes"
            ));
        }
        let socket = self
            .socket
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        socket
            .set_nonblocking(true)
            .map_err(|e| format!("cannot poll UDP '{name}': {e}"))?;
        let mut buf = vec![0u8; count.max(1)];
        let res = socket.recv_from(&mut buf);
        let _ = socket.set_nonblocking(false);
        let _ = socket.set_read_timeout(Some(IO_TIMEOUT));
        match res {
            Ok((n, sender)) => {
                let slice_len = n.min(count);
                Ok((
                    "received".to_string(),
                    format_bytes(&buf[..slice_len]),
                    sender.to_string(),
                ))
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                Ok(("pending".to_string(), String::new(), String::new()))
            }
            Err(e) => Err(format!("UDP poll receive on '{name}' failed: {e}")),
        }
    }

    pub(crate) fn recv(
        &mut self,
        name: &str,
        count: usize,
    ) -> Result<(String, String, String), String> {
        if count > MAX_NET_READ_BYTES {
            return Err(format!(
                "UDP receive size {count} exceeds limit of {MAX_NET_READ_BYTES} bytes"
            ));
        }
        let socket = self
            .socket
            .as_ref()
            .ok_or_else(|| format!("handle '{name}' is already closed"))?;
        let mut buf = vec![0u8; count.max(1)];
        let (n, sender) = socket
            .recv_from(&mut buf)
            .map_err(|e| format!("UDP receive on '{name}' failed: {e}"))?;
        let slice_len = n.min(count);
        Ok((
            "received".to_string(),
            format_bytes(&buf[..slice_len]),
            sender.to_string(),
        ))
    }

    pub(crate) fn close(&mut self, name: &str) -> Result<(), String> {
        if self.socket.take().is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(())
    }
}
