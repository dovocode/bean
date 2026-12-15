use std::collections::HashSet;
use std::ffi::OsString;
use std::fs::{self, DirBuilder, File, OpenOptions};
#[cfg(not(unix))]
use std::io::SeekFrom;
use std::io::{ErrorKind, Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use super::parse::{PathSpec, Payload};

const MAX_FILE_READ_BYTES: usize = 1024 * 1024;
const MAX_FILE_WRITE_BYTES: usize = 1024 * 1024;
const MAX_LINE_BYTES: usize = 64 * 1024;
const MAX_SANDBOX_ATTEMPTS: usize = 64;

static NEXT_SANDBOX: AtomicUsize = AtomicUsize::new(0);

pub(crate) struct TempSandbox {
    dir: PathBuf,
    created: HashSet<PathBuf>,
}

impl TempSandbox {
    pub(crate) fn new() -> Result<Self, String> {
        let base = std::env::temp_dir();
        let pid = std::process::id();
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);

        for _ in 0..MAX_SANDBOX_ATTEMPTS {
            let seq = NEXT_SANDBOX.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("bean-effects-{pid}-{nanos}-{seq}"));
            let mut builder = DirBuilder::new();
            builder.recursive(false);
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => {
                    return Ok(Self {
                        dir,
                        created: HashSet::new(),
                    });
                }
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!("failed to create effects temp sandbox: {e}"));
                }
            }
        }
        Err("failed to create an exclusive effects temp sandbox after repeated collisions".into())
    }

    pub(crate) fn register_created(&mut self, path: PathBuf) {
        self.created.insert(path);
    }

    pub(crate) fn is_script_created(&self, path: &Path) -> bool {
        self.created.contains(path)
    }

    pub(crate) fn resolve_temp_name(&self, name: &str) -> Result<PathBuf, String> {
        if name.is_empty()
            || name == "."
            || name == ".."
            || name.contains('/')
            || name.contains('\\')
            || name.contains(':')
            || name.contains('\0')
        {
            return Err(format!(
                "unsafe temp filename '{name}': must be a single relative filename without separators, ':', or '..'"
            ));
        }
        Ok(self.dir.join(name))
    }

    pub(crate) fn resolve_temp_bytes(&self, raw: &[u8]) -> Result<PathBuf, String> {
        if raw.is_empty()
            || raw == b"."
            || raw == b".."
            || raw
                .iter()
                .any(|&b| b == 0 || b == b'/' || b == b'\\' || b == b':')
        {
            return Err(
                "unsafe raw byte filename: must be non-empty and cannot contain NUL, '/', '\\', ':', or '..'"
                    .to_string(),
            );
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            let os = OsString::from_vec(raw.to_vec());
            Ok(self.dir.join(os))
        }
        #[cfg(not(unix))]
        {
            let text = std::str::from_utf8(raw)
                .map_err(|_| "non-UTF-8 byte filenames are only supported on Unix".to_string())?;
            Ok(self.dir.join(text))
        }
    }
}

impl Drop for TempSandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

pub(crate) struct FileHandle {
    file: Option<File>,
    readable: bool,
    writable: bool,
}

impl FileHandle {
    pub(crate) fn create_temp(sandbox: &mut TempSandbox, spec: &PathSpec) -> Result<Self, String> {
        let path = resolve_temp_only(sandbox, spec)?;
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|e| format!("cannot create temp file (non-destructive create_new): {e}"))?;
        sandbox.register_created(path);
        Ok(Self {
            file: Some(file),
            readable: true,
            writable: true,
        })
    }

    pub(crate) fn open_read(sandbox: &TempSandbox, spec: &PathSpec) -> Result<Self, String> {
        let path = resolve_temp_only(sandbox, spec)?;
        if !sandbox.is_script_created(&path) {
            return Err("cannot read a file not created by this script".to_string());
        }
        let file = File::open(&path).map_err(|e| format!("cannot open file for reading: {e}"))?;
        Ok(Self {
            file: Some(file),
            readable: true,
            writable: false,
        })
    }

    pub(crate) fn open_append(sandbox: &TempSandbox, spec: &PathSpec) -> Result<Self, String> {
        let path = resolve_temp_only(sandbox, spec)?;
        if !sandbox.is_script_created(&path) {
            return Err("cannot append to a file not created by this script".to_string());
        }
        let file = OpenOptions::new()
            .append(true)
            .open(&path)
            .map_err(|e| format!("cannot open temp file for appending: {e}"))?;
        Ok(Self {
            file: Some(file),
            readable: false,
            writable: true,
        })
    }

    fn open_file(&mut self, name: &str) -> Result<&mut File, String> {
        self.file
            .as_mut()
            .ok_or_else(|| format!("handle '{name}' is already closed"))
    }

    pub(crate) fn write_payload(&mut self, name: &str, payload: &Payload) -> Result<(), String> {
        if self.file.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        if !self.writable {
            return Err(format!("handle '{name}' is open read-only"));
        }
        let bytes = payload_bytes(payload);
        if bytes.len() > MAX_FILE_WRITE_BYTES {
            return Err(format!(
                "write size {} exceeds limit of {MAX_FILE_WRITE_BYTES} bytes",
                bytes.len()
            ));
        }
        let file = self.open_file(name)?;
        file.write_all(bytes)
            .map_err(|e| format!("write to '{name}' failed: {e}"))
    }

    pub(crate) fn flush(&mut self, name: &str) -> Result<(), String> {
        let file = self.open_file(name)?;
        file.flush()
            .map_err(|e| format!("flush on '{name}' failed: {e}"))
    }

    pub(crate) fn size(&mut self, name: &str) -> Result<i64, String> {
        let file = self.open_file(name)?;
        let len = file
            .metadata()
            .map_err(|e| format!("size of '{name}' failed: {e}"))?
            .len();
        i64::try_from(len).map_err(|_| format!("file size of '{name}' exceeds i64"))
    }

    pub(crate) fn position(&mut self, name: &str) -> Result<i64, String> {
        let file = self.open_file(name)?;
        let pos = file
            .stream_position()
            .map_err(|e| format!("position of '{name}' failed: {e}"))?;
        i64::try_from(pos).map_err(|_| format!("stream position of '{name}' exceeds i64"))
    }

    pub(crate) fn read_bytes(&mut self, name: &str, count: usize) -> Result<String, String> {
        if count > MAX_FILE_READ_BYTES {
            return Err(format!(
                "read size {count} exceeds limit of {MAX_FILE_READ_BYTES} bytes"
            ));
        }
        if self.file.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        if !self.readable {
            return Err(format!("handle '{name}' is not open for reading"));
        }
        let file = self.open_file(name)?;
        let mut buf = vec![0u8; count];
        let mut total = 0;
        while total < count {
            let n = file
                .read(&mut buf[total..])
                .map_err(|e| format!("read from '{name}' failed: {e}"))?;
            if n == 0 {
                break;
            }
            total += n;
        }
        Ok(format_bytes(&buf[..total]))
    }

    pub(crate) fn read_bytes_at(
        &mut self,
        name: &str,
        count: usize,
        offset: u64,
    ) -> Result<String, String> {
        if count > MAX_FILE_READ_BYTES {
            return Err(format!(
                "offset read size {count} exceeds limit of {MAX_FILE_READ_BYTES} bytes"
            ));
        }
        if offset.checked_add(count as u64).is_none() {
            return Err(format!("offset {offset} + count {count} overflows u64"));
        }
        if self.file.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        if !self.readable {
            return Err(format!("handle '{name}' is not open for reading"));
        }
        let file = self.open_file(name)?;
        let mut buf = vec![0u8; count];
        let mut total = 0;
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;
            while total < count {
                let n = file
                    .read_at(&mut buf[total..], offset + total as u64)
                    .map_err(|e| format!("offset read from '{name}' failed: {e}"))?;
                if n == 0 {
                    break;
                }
                total += n;
            }
        }
        #[cfg(not(unix))]
        {
            let saved = file
                .stream_position()
                .map_err(|e| format!("cannot read position of '{name}': {e}"))?;
            file.seek(SeekFrom::Start(offset))
                .map_err(|e| format!("cannot seek '{name}' to offset {offset}: {e}"))?;
            let read_res = (|| -> std::io::Result<usize> {
                while total < count {
                    let n = file.read(&mut buf[total..])?;
                    if n == 0 {
                        break;
                    }
                    total += n;
                }
                Ok(total)
            })();
            let _ = file.seek(SeekFrom::Start(saved));
            read_res.map_err(|e| format!("offset read from '{name}' failed: {e}"))?;
        }
        Ok(format_bytes(&buf[..total]))
    }

    pub(crate) fn read_line(&mut self, name: &str) -> Result<String, String> {
        if self.file.is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        if !self.readable {
            return Err(format!("handle '{name}' is not open for reading"));
        }
        let file = self.open_file(name)?;
        let mut line = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            let n = file
                .read(&mut byte)
                .map_err(|e| format!("read line from '{name}' failed: {e}"))?;
            if n == 0 {
                break;
            }
            if byte[0] == b'\n' {
                if line.last() == Some(&b'\r') {
                    line.pop();
                }
                break;
            }
            if line.len() >= MAX_LINE_BYTES {
                return Err(format!(
                    "line read from '{name}' exceeded limit of {MAX_LINE_BYTES} bytes"
                ));
            }
            line.push(byte[0]);
        }
        Ok(format_bytes(&line))
    }

    pub(crate) fn close(&mut self, name: &str) -> Result<(), String> {
        if self.file.take().is_none() {
            return Err(format!("handle '{name}' is already closed"));
        }
        Ok(())
    }
}

fn resolve_temp_only(sandbox: &TempSandbox, spec: &PathSpec) -> Result<PathBuf, String> {
    match spec {
        PathSpec::TempText(name) => sandbox.resolve_temp_name(name),
        PathSpec::TempBytes(bytes) => sandbox.resolve_temp_bytes(bytes),
    }
}

pub(crate) fn payload_bytes(payload: &Payload) -> &[u8] {
    match payload {
        Payload::Text(s) => s.as_bytes(),
        Payload::Bytes(b) => b.as_slice(),
        Payload::Empty => &[],
    }
}

pub(crate) fn format_bytes(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(s) => s.to_string(),
        Err(_) => {
            let mut out = String::from("hex:");
            for b in bytes {
                use std::fmt::Write as _;
                let _ = write!(&mut out, "{b:02x}");
            }
            out
        }
    }
}
