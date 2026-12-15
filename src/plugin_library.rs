//! Only the worker loads native helpers. The parent checks every proposed
//! proof step. The worker runs with the same permissions as the parent.

// Only the trusted command line selects the calling convention. The
// callback passed to a plugin always uses the host C convention.
#[cfg(any(unix, windows))]
macro_rules! call_symbol {
    ($convention:expr, $address:expr, ($($ty:ty),*) -> $ret:ty, $($arg:expr),*) => {{
        macro_rules! call {
            ($abi:literal) => {
                std::mem::transmute::<crate::library::Handle, unsafe extern $abi fn($($ty),*) -> $ret>($address)($($arg),*)
            };
        }
        match $convention {
            Convention::Native => call!("C"),
            #[cfg(target_arch = "x86_64")]
            Convention::SysV64 => call!("sysv64"),
            #[cfg(target_arch = "x86_64")]
            Convention::Win64 => call!("win64"),
        }
    }};
}

mod numeric;
use numeric::Signature;
use std::path::Path;
use std::process::Command;

const WORKER: &str = "--library-worker";

pub fn recognizes(file: &Path) -> bool {
    let Some(name) = file.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    // Registration resolves symlinks, so libhelper.so may now be libhelper.so.1.2.
    let mut parts = name.rsplit('.');
    let extension = parts.find(|part| !part.bytes().all(|b| b.is_ascii_digit()));
    parts.next().is_some()
        && extension.is_some_and(|ext| {
            ["so", "dylib", "dll"]
                .iter()
                .any(|kind| ext.eq_ignore_ascii_case(kind))
        })
}

#[derive(Clone)]
pub struct Entry {
    spec: String,
    symbol: String,
    convention: Convention,
    interface: Interface,
}

#[derive(Clone, Copy)]
enum Convention {
    Native,
    #[cfg(target_arch = "x86_64")]
    SysV64,
    #[cfg(target_arch = "x86_64")]
    Win64,
}

#[derive(Clone)]
enum Interface {
    Bean,
    Text,
    Callback,
    Numeric(Signature),
}

impl Entry {
    pub fn parse(spec: &str) -> Result<Self, String> {
        let invalid = "--plugin-entry needs NAME=SYMBOL:TYPE or NAME=SYMBOL(TYPES):TYPE";
        let (convention, signature) = match spec.split_once('/') {
            None => (Convention::Native, spec),
            #[cfg(target_arch = "x86_64")]
            Some(("sysv64", signature)) => (Convention::SysV64, signature),
            #[cfg(target_arch = "x86_64")]
            Some(("win64", signature)) => (Convention::Win64, signature),
            Some((other, _)) => {
                return Err(format!(
                    "unsupported calling convention '{other}' on this CPU"
                ))
            }
        };
        let (function, kind) = signature.rsplit_once(':').ok_or(invalid)?;
        let (symbol, args) = match function.split_once('(') {
            Some((symbol, args)) => (symbol, Some(args.strip_suffix(')').ok_or(invalid)?)),
            None => (function, None),
        };
        if symbol.is_empty()
            || !symbol
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(invalid.into());
        }
        let interface = match (args, kind) {
            (None, "bean") => Interface::Bean,
            (None, "text") => Interface::Text,
            (None, "callback") => Interface::Callback,
            _ => Interface::Numeric(Signature::parse(args.unwrap_or(kind), kind)?),
        };
        Ok(Self {
            spec: spec.into(),
            symbol: symbol.into(),
            convention,
            interface,
        })
    }

    pub fn numeric_arity(&self) -> Option<usize> {
        match &self.interface {
            Interface::Numeric(sig) => Some(sig.arity()),
            _ => None,
        }
    }
}

pub fn command(
    file: &Path,
    entry: Option<&Entry>,
    worker: Option<Command>,
) -> Result<Command, String> {
    let mut child = match worker {
        Some(command) => command,
        None => Command::new(std::env::current_exe().map_err(|e| e.to_string())?),
    };
    child.arg(WORKER).arg(file);
    if let Some(entry) = entry {
        child.arg(&entry.spec);
    }
    Ok(child)
}

pub fn worker(args: &[String]) -> Option<Result<(), String>> {
    let [flag, file, rest @ ..] = args else {
        return None;
    };
    if flag != WORKER || rest.len() > 1 {
        return None;
    }
    let spec = rest.first().map_or("bean_prove_v1:bean", String::as_str);
    Some(
        Entry::parse(spec)
            .and_then(|entry| run(Path::new(file), entry))
            .map_err(|e| format!("native helper '{file}': {e}")),
    )
}

#[cfg(any(unix, windows))]
fn run(file: &Path, entry: Entry) -> Result<(), String> {
    use crate::certify::MAX_PLUGIN_REPLY;
    use crate::library::{Handle, Library};
    use std::ffi::{c_char, CString};
    use std::io::{self, Read, Write};

    let mut goal = Vec::new();
    io::stdin()
        .read_to_end(&mut goal)
        .map_err(|e| e.to_string())?;
    let library = Library::open_plugin(file)?;
    let name = entry.symbol.as_str();
    let symbol = CString::new(name).map_err(|e| e.to_string())?;
    // SAFETY: the name is NUL terminated and the library stays loaded until
    // we have copied the reply. The user must supply the exact C signature.
    let address = unsafe { library.symbol(symbol.as_ptr()) };
    if address.is_null() {
        return Err(format!(
            "missing {}. Check --plugin-entry or use --plugin-host",
            name
        ));
    }

    let reply = match entry.interface {
        Interface::Bean => {
            let mut reply = vec![0u8; MAX_PLUGIN_REPLY];
            // SAFETY: both buffers remain live for the call in include/bean_plugin.h.
            let length = unsafe {
                call_symbol!(entry.convention, address, (*const u8, usize, *mut u8, usize) -> isize,
                    goal.as_ptr(), goal.len(), reply.as_mut_ptr(), reply.len())
            };
            let length =
                usize::try_from(length).map_err(|_| format!("{} returned error {length}", name))?;
            if length > reply.len() {
                return Err("plugin output exceeded 1 MiB".into());
            }
            reply.truncate(length);
            reply
        }
        Interface::Text => {
            let input = CString::new(goal).map_err(|e| e.to_string())?;
            let mut reply = Vec::new();
            // SAFETY: the function returns NULL or a borrowed C string valid
            // until the next call. Stop at the first NUL or the output limit.
            unsafe {
                let output = call_symbol!(entry.convention, address, (*const c_char) -> *const c_char, input.as_ptr());
                if !output.is_null() {
                    loop {
                        let byte = *output.add(reply.len()) as u8;
                        if byte == 0 {
                            break;
                        }
                        if reply.len() == MAX_PLUGIN_REPLY {
                            return Err("plugin output exceeded 1 MiB".into());
                        }
                        reply.push(byte);
                    }
                }
            }
            reply
        }
        Interface::Callback => {
            type WriteChunk = unsafe extern "C" fn(Handle, *const u8, usize) -> i32;
            let mut reply = CallbackReply::default();
            let context = std::ptr::from_mut(&mut reply).cast();
            // SAFETY: the plugin must use the context only during this call
            // and finish all calls to write_chunk before returning.
            let status = unsafe {
                call_symbol!(entry.convention, address, (*const u8, usize, WriteChunk, Handle) -> i32,
                    goal.as_ptr(), goal.len(), write_chunk, context)
            };
            if let Some(error) = reply.error {
                return Err(error.into());
            }
            if status != 0 {
                return Err(format!("{name} returned error {status}"));
            }
            reply.bytes
        }
        Interface::Numeric(signature) => {
            // SAFETY: the trusted CLI signature must match the loaded symbol.
            let candidate = unsafe { signature.call(address, entry.convention, &goal)? };
            format!("choose {candidate}\nby definition").into_bytes()
        }
    };
    io::stdout().write_all(&reply).map_err(|e| e.to_string())
}

#[cfg(not(any(unix, windows)))]
fn run(_: &Path, _: Entry) -> Result<(), String> {
    Err("native libraries require a Unix or Windows host".into())
}

#[cfg(any(unix, windows))]
#[derive(Default)]
struct CallbackReply {
    bytes: Vec<u8>,
    error: Option<&'static str>,
}

#[cfg(any(unix, windows))]
unsafe extern "C" fn write_chunk(
    context: crate::library::Handle,
    data: *const u8,
    len: usize,
) -> i32 {
    // SAFETY: include/bean_plugin.h requires serial calls with the original
    // context and a readable slice for the duration of each callback.
    let Some(reply) = (unsafe { context.cast::<CallbackReply>().as_mut() }) else {
        return -1;
    };
    if reply.error.is_some() {
        return -1;
    }
    if len == 0 {
        return 0;
    }
    if data.is_null() {
        reply.error = Some("null plugin output");
    } else if len > crate::certify::MAX_PLUGIN_REPLY - reply.bytes.len() {
        reply.error = Some("plugin output exceeded 1 MiB");
    } else {
        reply
            .bytes
            .extend_from_slice(unsafe { std::slice::from_raw_parts(data, len) });
        return 0;
    }
    -1
}
