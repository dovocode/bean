//! Numeric libraries suggest one witness. No pointer, layout or type
//! information is taken from the theory or inferred from the symbol.
use super::Convention;
#[cfg(any(unix, windows))]
use crate::library::Handle;

#[derive(Clone, Copy, PartialEq)]
enum Scalar {
    U8,
    I8,
    U16,
    I16,
    U32,
    I32,
    U64,
    I64,
    F32,
    F64,
}

use Scalar::*;

impl Scalar {
    fn parse(name: &str) -> Result<Self, String> {
        Ok(match name.trim() {
            "u8" => U8,
            "i8" => I8,
            "u16" => U16,
            "i16" => I16,
            "u32" => U32,
            "i32" => I32,
            "u64" => U64,
            "i64" => I64,
            "f32" => F32,
            "f64" => F64,
            _ => return Err(format!("expected a C function type, got '{name}'")),
        })
    }

    fn encode(self, n: u64) -> Result<u64, String> {
        let fits = match self {
            U8 => u8::try_from(n).is_ok(),
            I8 => i8::try_from(n).is_ok(),
            U16 => u16::try_from(n).is_ok(),
            I16 => i16::try_from(n).is_ok(),
            U32 => u32::try_from(n).is_ok(),
            I32 => i32::try_from(n).is_ok(),
            U64 => true,
            I64 => i64::try_from(n).is_ok(),
            F32 if n as f32 as u128 == n as u128 => return Ok((n as f32).to_bits() as u64),
            F64 if n as f64 as u128 == n as u128 => return Ok((n as f64).to_bits()),
            F32 => return Err("input cannot be represented exactly as f32".into()),
            F64 => return Err("input cannot be represented exactly as f64".into()),
        };
        fits.then_some(n)
            .ok_or_else(|| format!("input {n} is outside the declared integer range"))
    }

    fn decode(self, bits: u64) -> Result<u64, String> {
        let invalid = "inconclusive: plugin did not return a natural number in range";
        let n = match self {
            U8 => return Ok(bits as u8 as u64),
            U16 => return Ok(bits as u16 as u64),
            U32 => return Ok(bits as u32 as u64),
            U64 => return Ok(bits),
            I8 => return u64::try_from(bits as i8).map_err(|_| invalid.into()),
            I16 => return u64::try_from(bits as i16).map_err(|_| invalid.into()),
            I32 => return u64::try_from(bits as i32).map_err(|_| invalid.into()),
            I64 => return u64::try_from(bits as i64).map_err(|_| invalid.into()),
            F32 => f32::from_bits(bits as u32) as f64,
            F64 => f64::from_bits(bits),
        };
        if !n.is_finite() || n < 0.0 || n.fract() != 0.0 || n >= (u64::MAX as f64) {
            return Err(invalid.into());
        }
        Ok(n as u64)
    }
}

#[derive(Clone)]
pub(super) struct Signature {
    inputs: Vec<Scalar>,
    output: Scalar,
}

impl Signature {
    pub(super) fn parse(args: &str, result: &str) -> Result<Self, String> {
        let inputs = args
            .split(',')
            .map(Scalar::parse)
            .collect::<Result<_, _>>()?;
        Ok(Self {
            inputs,
            output: Scalar::parse(result)?,
        })
    }

    pub(super) fn arity(&self) -> usize {
        self.inputs.len()
    }

    #[cfg(any(unix, windows))]
    pub(super) unsafe fn call(
        &self,
        address: Handle,
        convention: Convention,
        request: &[u8],
    ) -> Result<u64, String> {
        let numbers = std::str::from_utf8(request)
            .map_err(|e| e.to_string())?
            .split_ascii_whitespace()
            .map(|s| s.parse::<u64>().map_err(|_| "expected a natural number"))
            .collect::<Result<Vec<_>, _>>()?;
        if numbers.len() != self.inputs.len() {
            return Err("wrong number of numeric inputs".into());
        }
        let mut words = self
            .inputs
            .iter()
            .zip(numbers)
            .map(|(ty, n)| ty.encode(n))
            .collect::<Result<Vec<_>, _>>()?;
        // Use typed calls for common math functions, including on hosts without libffi.
        let bits = unsafe {
            match (self.inputs.as_slice(), self.output) {
                ([U64], U64) => call_symbol!(convention, address, (u64) -> u64, words[0]),
                ([U64, U64], U64) => {
                    call_symbol!(convention, address, (u64, u64) -> u64, words[0], words[1])
                }
                ([F64, F64], F64) => {
                    let x = f64::from_bits(words[0]);
                    let y = f64::from_bits(words[1]);
                    call_symbol!(convention, address, (f64, f64) -> f64, x, y).to_bits()
                }
                ([F64], F64) => {
                    let input = f64::from_bits(words[0]);
                    call_symbol!(convention, address, (f64) -> f64, input).to_bits()
                }
                _ => invoke(address, convention, self, &mut words)?,
            }
        };
        self.output.decode(bits)
    }
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64"),
    target_endian = "little",
    target_pointer_width = "64"
))]
unsafe fn invoke(
    address: Handle,
    convention: Convention,
    signature: &Signature,
    words: &mut [u64],
) -> Result<u64, String> {
    use crate::library::Library;
    use std::ffi::CStr;
    use std::mem::{transmute, MaybeUninit};

    // libffi.so.8, ffi.h and ffitarget.h for little-endian Linux, LP64.
    #[cfg(target_arch = "x86_64")]
    const FFI_UNIX64: u32 = 2;
    #[cfg(target_arch = "x86_64")]
    const FFI_WIN64: u32 = 3;
    #[cfg(target_arch = "x86_64")]
    let abi = match convention {
        Convention::Native | Convention::SysV64 => FFI_UNIX64,
        Convention::Win64 => FFI_WIN64,
    };
    #[cfg(target_arch = "aarch64")]
    let abi = match convention {
        Convention::Native => 1, // FFI_SYSV
    };
    #[repr(C)]
    struct Cif {
        abi: u32,
        nargs: u32,
        args: *mut Handle,
        result: Handle,
        bytes: u32,
        flags: u32,
    }
    type Prepare = unsafe extern "C" fn(*mut Cif, u32, u32, Handle, *mut Handle) -> u32;
    type Call = unsafe extern "C" fn(*mut Cif, unsafe extern "C" fn(), Handle, *mut Handle);
    let lib = Library::open(c"libffi.so.8")
        .map_err(|_| "extended numeric signatures need libffi.so.8")?;
    let symbol = |name: &'static CStr| {
        let ptr = unsafe { lib.symbol(name.as_ptr()) };
        if ptr.is_null() {
            Err(format!("libffi is missing {}", name.to_string_lossy()))
        } else {
            Ok(ptr)
        }
    };
    let descriptor = |ty: &Scalar| {
        symbol(match ty {
            U8 => c"ffi_type_uint8",
            I8 => c"ffi_type_sint8",
            U16 => c"ffi_type_uint16",
            I16 => c"ffi_type_sint16",
            U32 => c"ffi_type_uint32",
            I32 => c"ffi_type_sint32",
            U64 => c"ffi_type_uint64",
            I64 => c"ffi_type_sint64",
            F32 => c"ffi_type_float",
            F64 => c"ffi_type_double",
        })
    };
    let mut args = signature
        .inputs
        .iter()
        .map(descriptor)
        .collect::<Result<Vec<_>, _>>()?;
    let result = descriptor(&signature.output)?;
    let mut cif = MaybeUninit::<Cif>::uninit();
    let mut out = 0u64;
    let count = u32::try_from(args.len()).map_err(|_| "too many function arguments")?;
    // Each aligned word holds a little-endian scalar in its low bytes.
    // The result slot is at least sizeof(ffi_arg), including narrow returns.
    let mut pointers: Vec<Handle> = words
        .iter_mut()
        .map(|n| std::ptr::from_mut(n).cast())
        .collect();
    // SAFETY: lib, descriptors and backing words live through ffi_call. Use
    // only a successfully prepared CIF for the trusted function signature.
    unsafe {
        let prepare = transmute::<Handle, Prepare>(symbol(c"ffi_prep_cif")?);
        let call = transmute::<Handle, Call>(symbol(c"ffi_call")?);
        if prepare(cif.as_mut_ptr(), abi, count, result, args.as_mut_ptr()) != 0 {
            return Err("libffi rejected the C signature".into());
        }
        let function = transmute::<Handle, unsafe extern "C" fn()>(address);
        call(
            cif.as_mut_ptr(),
            function,
            std::ptr::from_mut(&mut out).cast(),
            pointers.as_mut_ptr(),
        );
    }
    Ok(out)
}

#[cfg(all(
    any(unix, windows),
    not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64"),
        target_endian = "little",
        target_pointer_width = "64"
    ))
))]
unsafe fn invoke(_: Handle, _: Convention, _: &Signature, _: &mut [u64]) -> Result<u64, String> {
    Err("extended numeric signatures require x86-64 or ARM64 Linux with libffi.so.8 or --plugin-host".into())
}
