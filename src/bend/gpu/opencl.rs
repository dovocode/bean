//! OpenCL 1.2 compute using the platform loader. No SDK or compiler at build time.
use super::{
    library::{load, Handle, Library},
    Mode,
};
use std::ffi::{c_char, c_void, CStr, CString};
use std::ptr::{null, null_mut};

#[cfg(target_os = "macos")]
const LOADER: &CStr = c"/System/Library/Frameworks/OpenCL.framework/OpenCL";
#[cfg(windows)]
const LOADER: &CStr = c"OpenCL.dll";
#[cfg(all(unix, not(target_os = "macos")))]
const LOADER: &CStr = c"libOpenCL.so.1";

type Status = i32;
const CL_DEVICE_TYPE_DEFAULT: u64 = 1;
const CL_DEVICE_TYPE_GPU: u64 = 1 << 2;
const CL_DEVICE_NAME: u32 = 0x102B;
const CL_PROGRAM_BUILD_LOG: u32 = 0x1183;
const CL_MEM_READ_WRITE: u64 = 1;
const CL_MEM_COPY_HOST_PTR: u64 = 1 << 5;
const CL_DEVICE_NOT_FOUND: Status = -1;
const CL_PLATFORM_NOT_FOUND_KHR: Status = -1001;

type Release = unsafe extern "system" fn(Handle) -> Status;
type Notify = unsafe extern "system" fn(*const c_char, *const c_void, usize, Handle);
type Built = unsafe extern "system" fn(Handle, Handle);

struct Object(Handle, Release);
impl Drop for Object {
    fn drop(&mut self) {
        // Only non-null objects with their corresponding release function
        // enter this wrapper. The loader outlives every object.
        unsafe {
            (self.1)(self.0);
        }
    }
}

fn check(code: Status, step: &str) -> Result<(), String> {
    if code == 0 {
        Ok(())
    } else {
        Err(format!("OpenCL {step} failed (status {code})"))
    }
}

fn object(handle: Handle, code: Status, release: Release, step: &str) -> Result<Object, String> {
    check(code, step)?;
    if handle.is_null() {
        return Err(format!("OpenCL {step} returned no object"));
    }
    Ok(Object(handle, release))
}

fn text(buf: &[u8]) -> String {
    let n = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[..n]).trim().to_string()
}

pub(super) fn dispatch(shader: &str, mode: Mode, input: &[i32]) -> Result<Vec<i32>, String> {
    if input.is_empty() || input.len() > u32::MAX as usize {
        return Err("input outside OpenCL dispatch limits".into());
    }
    let source = CString::new(shader).map_err(|_| "invalid kernel source")?;
    let lib = Library::open(LOADER)?;
    // SAFETY: signatures match the OpenCL C API (stdcall on Windows).
    // Host input is copied at creation. The queue is in order, and the final
    // blocking read completes before any buffer, context or library is freed.
    unsafe {
        let symbol = |s| lib.symbol(s);
        let platforms = load!(
            symbol,
            clGetPlatformIDs,
            unsafe extern "system" fn(u32, *mut Handle, *mut u32) -> Status
        );
        let devices = load!(
            symbol,
            clGetDeviceIDs,
            unsafe extern "system" fn(Handle, u64, u32, *mut Handle, *mut u32) -> Status
        );
        let info = load!(
            symbol,
            clGetDeviceInfo,
            unsafe extern "system" fn(Handle, u32, usize, Handle, *mut usize) -> Status
        );
        let mut count = 0;
        let status = platforms(0, null_mut(), &mut count);
        if status == CL_PLATFORM_NOT_FOUND_KHR || (status == 0 && count == 0) {
            return Err("no OpenCL platform found. Check the system OpenCL driver".into());
        }
        check(status, "platform discovery")?;
        let mut ids = vec![null_mut(); count as usize];
        check(
            platforms(count, ids.as_mut_ptr(), null_mut()),
            "platform list",
        )?;
        let mut device = null_mut();
        // Prefer a GPU on any platform before trying the default device.
        'select: for kind in [CL_DEVICE_TYPE_GPU, CL_DEVICE_TYPE_DEFAULT] {
            for &platform in &ids {
                let status = devices(platform, kind, 1, &mut device, null_mut());
                if status == 0 {
                    break 'select;
                }
                if status != CL_DEVICE_NOT_FOUND {
                    check(status, "device discovery")?
                }
                device = null_mut();
            }
        }
        if device.is_null() {
            return Err("no OpenCL device available".into());
        }
        let mut renderer = [0u8; 1024];
        check(
            info(
                device,
                CL_DEVICE_NAME,
                renderer.len(),
                renderer.as_mut_ptr().cast(),
                null_mut(),
            ),
            "device name",
        )?;
        eprintln!("OpenCL: {}", text(&renderer));

        let context = load!(
            symbol,
            clCreateContext,
            unsafe extern "system" fn(
                *const isize,
                u32,
                *const Handle,
                Option<Notify>,
                Handle,
                *mut Status,
            ) -> Handle
        );
        let queue = load!(
            symbol,
            clCreateCommandQueue,
            unsafe extern "system" fn(Handle, Handle, u64, *mut Status) -> Handle
        );
        let program = load!(
            symbol,
            clCreateProgramWithSource,
            unsafe extern "system" fn(
                Handle,
                u32,
                *const *const c_char,
                *const usize,
                *mut Status,
            ) -> Handle
        );
        let build = load!(
            symbol,
            clBuildProgram,
            unsafe extern "system" fn(
                Handle,
                u32,
                *const Handle,
                *const c_char,
                Option<Built>,
                Handle,
            ) -> Status
        );
        let log = load!(
            symbol,
            clGetProgramBuildInfo,
            unsafe extern "system" fn(Handle, Handle, u32, usize, Handle, *mut usize) -> Status
        );
        let kernel = load!(
            symbol,
            clCreateKernel,
            unsafe extern "system" fn(Handle, *const c_char, *mut Status) -> Handle
        );
        let buffer = load!(
            symbol,
            clCreateBuffer,
            unsafe extern "system" fn(Handle, u64, usize, Handle, *mut Status) -> Handle
        );
        let argument = load!(
            symbol,
            clSetKernelArg,
            unsafe extern "system" fn(Handle, u32, usize, *const c_void) -> Status
        );
        let run = load!(
            symbol,
            clEnqueueNDRangeKernel,
            unsafe extern "system" fn(
                Handle,
                Handle,
                u32,
                *const usize,
                *const usize,
                *const usize,
                u32,
                *const Handle,
                *mut Handle,
            ) -> Status
        );
        let read = load!(
            symbol,
            clEnqueueReadBuffer,
            unsafe extern "system" fn(
                Handle,
                Handle,
                u32,
                usize,
                usize,
                Handle,
                u32,
                *const Handle,
                *mut Handle,
            ) -> Status
        );

        let release_context = load!(symbol, clReleaseContext, Release);
        let release_queue = load!(symbol, clReleaseCommandQueue, Release);
        let release_program = load!(symbol, clReleaseProgram, Release);
        let release_kernel = load!(symbol, clReleaseKernel, Release);
        let release_buffer = load!(symbol, clReleaseMemObject, Release);
        let mut code = 0;
        let ctx = object(
            context(null(), 1, &device, None, null_mut(), &mut code),
            code,
            release_context,
            "context",
        )?;
        let queue = object(
            queue(ctx.0, device, 0, &mut code),
            code,
            release_queue,
            "command queue",
        )?;
        let program = object(
            program(ctx.0, 1, &source.as_ptr(), null(), &mut code),
            code,
            release_program,
            "program",
        )?;
        let status = build(program.0, 1, &device, null(), None, null_mut());
        if status != 0 {
            let mut size = 0;
            check(
                log(
                    program.0,
                    device,
                    CL_PROGRAM_BUILD_LOG,
                    0,
                    null_mut(),
                    &mut size,
                ),
                "compiler log length",
            )?;
            let mut msg = vec![0u8; size];
            check(
                log(
                    program.0,
                    device,
                    CL_PROGRAM_BUILD_LOG,
                    size,
                    msg.as_mut_ptr().cast(),
                    null_mut(),
                ),
                "compiler log",
            )?;
            return Err(format!(
                "OpenCL compilation failed ({status}): {}",
                text(&msg)
            ));
        }
        let kernel = object(
            kernel(program.0, c"bean_batch".as_ptr(), &mut code),
            code,
            release_kernel,
            "kernel",
        )?;
        let bytes = std::mem::size_of_val(input);
        let mut src = object(
            buffer(
                ctx.0,
                CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR,
                bytes,
                input.as_ptr().cast_mut().cast(),
                &mut code,
            ),
            code,
            release_buffer,
            "input buffer",
        )?;
        let mut dst = object(
            buffer(ctx.0, CL_MEM_READ_WRITE, bytes, null_mut(), &mut code),
            code,
            release_buffer,
            "output buffer",
        )?;
        let mut n = input.len() as u32;
        loop {
            for (slot, handle) in [(0, &src.0), (1, &dst.0)] {
                check(
                    argument(
                        kernel.0,
                        slot,
                        size_of::<Handle>(),
                        std::ptr::from_ref(handle).cast(),
                    ),
                    "buffer argument",
                )?;
            }
            check(
                argument(kernel.0, 2, size_of::<u32>(), std::ptr::from_ref(&n).cast()),
                "length argument",
            )?;
            if matches!(mode, Mode::Reduce) {
                n = n.div_ceil(2)
            }
            let size = n as usize;
            check(
                run(
                    queue.0,
                    kernel.0,
                    1,
                    null(),
                    &size,
                    null(),
                    0,
                    null(),
                    null_mut(),
                ),
                "dispatch",
            )?;
            if n == 1 || matches!(mode, Mode::Map) {
                break;
            }
            std::mem::swap(&mut src, &mut dst);
        }
        let mut result = vec![0i32; n as usize];
        check(
            read(
                queue.0,
                dst.0,
                1,
                0,
                std::mem::size_of_val(result.as_slice()),
                result.as_mut_ptr().cast(),
                0,
                null(),
                null_mut(),
            ),
            "readback",
        )?;
        Ok(result)
    }
}
