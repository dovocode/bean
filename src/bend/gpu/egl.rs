//! Linux headless OpenGL ES 3.1 compute. Load EGL only for the gpu command,
//! so machines without a graphics stack can still build and run Bean.
use super::Mode;
use std::ffi::{c_char, c_void, CStr, CString};
use std::ptr::{null, null_mut};

use super::library::{load, Handle, Library};

struct Context {
    display: Handle,
    context: Handle,
    unbind: unsafe extern "C" fn(Handle, Handle, Handle, Handle) -> u32,
    destroy: unsafe extern "C" fn(Handle, Handle) -> u32,
    terminate: unsafe extern "C" fn(Handle) -> u32,
}
impl Drop for Context {
    fn drop(&mut self) {
        unsafe {
            if !self.context.is_null() {
                (self.unbind)(self.display, null_mut(), null_mut(), null_mut());
                (self.destroy)(self.display, self.context);
            }
            (self.terminate)(self.display);
        }
    }
}

pub(super) fn dispatch(shader: &str, mode: Mode, input: &[i32]) -> Result<Vec<i32>, String> {
    let source = CString::new(shader).map_err(|_| "invalid compute shader")?;
    // ES 3.1 guarantees at least 65535 work groups per dimension.
    if input.is_empty() || input.len() > 65535 * 64 {
        return Err("input outside native compute dispatch limits".into());
    }
    // SAFETY: resolve only the fixed ABI below. Lengths are bounded above
    // and both buffers hold the complete input. No driver pointer escapes.
    unsafe {
        let lib = Library::open(c"libEGL.so.1")?;
        let symbol = |s| lib.symbol(s);
        let platform = load!(
            symbol,
            eglGetPlatformDisplay,
            unsafe extern "C" fn(u32, Handle, *const isize) -> Handle
        );
        let initialize = load!(
            symbol,
            eglInitialize,
            unsafe extern "C" fn(Handle, *mut i32, *mut i32) -> u32
        );
        let choose = load!(
            symbol,
            eglChooseConfig,
            unsafe extern "C" fn(Handle, *const i32, *mut Handle, i32, *mut i32) -> u32
        );
        let create = load!(
            symbol,
            eglCreateContext,
            unsafe extern "C" fn(Handle, Handle, Handle, *const i32) -> Handle
        );
        let gl = load!(
            symbol,
            eglGetProcAddress,
            unsafe extern "C" fn(*const c_char) -> Handle
        );
        let mut ctx = Context {
            display: platform(0x31DD, null_mut(), null()), // EGL_PLATFORM_SURFACELESS_MESA
            context: null_mut(),
            unbind: load!(
                symbol,
                eglMakeCurrent,
                unsafe extern "C" fn(Handle, Handle, Handle, Handle) -> u32
            ),
            destroy: load!(
                symbol,
                eglDestroyContext,
                unsafe extern "C" fn(Handle, Handle) -> u32
            ),
            terminate: load!(symbol, eglTerminate, unsafe extern "C" fn(Handle) -> u32),
        };
        let d = ctx.display;
        if d.is_null() || initialize(d, null_mut(), null_mut()) == 0 {
            return Err("no headless EGL adapter available".into());
        }
        // Pbuffer-capable ES3 configuration, no window or display server.
        let config_attrs = [0x3033, 1, 0x3040, 0x40, 0x3038];
        let mut config = null_mut();
        let mut found = 0;
        if choose(d, config_attrs.as_ptr(), &mut config, 1, &mut found) == 0 || found != 1 {
            return Err("no ES3 compute configuration".into());
        }
        ctx.context = create(
            d,
            config,
            null_mut(),
            [0x3098, 3, 0x30FB, 1, 0x3038].as_ptr(),
        );
        if ctx.context.is_null() || (ctx.unbind)(d, null_mut(), null_mut(), ctx.context) == 0 {
            return Err("cannot open a headless OpenGL ES 3.1 context".into());
        }
        let string = load!(gl, glGetString, unsafe extern "C" fn(u32) -> *const c_char);
        let renderer = string(0x1F01);
        if renderer.is_null() {
            return Err("no renderer".into());
        }
        eprintln!("OpenGL ES: {}", CStr::from_ptr(renderer).to_string_lossy());

        let make_shader = load!(gl, glCreateShader, unsafe extern "C" fn(u32) -> u32);
        let set_source = load!(
            gl,
            glShaderSource,
            unsafe extern "C" fn(u32, i32, *const *const c_char, *const i32)
        );
        let compile = load!(gl, glCompileShader, unsafe extern "C" fn(u32));
        let shader_status = load!(gl, glGetShaderiv, unsafe extern "C" fn(u32, u32, *mut i32));
        let shader_log = load!(
            gl,
            glGetShaderInfoLog,
            unsafe extern "C" fn(u32, i32, *mut i32, *mut c_char)
        );
        let make_program = load!(gl, glCreateProgram, unsafe extern "C" fn() -> u32);
        let attach = load!(gl, glAttachShader, unsafe extern "C" fn(u32, u32));
        let link = load!(gl, glLinkProgram, unsafe extern "C" fn(u32));
        let program_status = load!(gl, glGetProgramiv, unsafe extern "C" fn(u32, u32, *mut i32));
        let program_log = load!(
            gl,
            glGetProgramInfoLog,
            unsafe extern "C" fn(u32, i32, *mut i32, *mut c_char)
        );
        let use_program = load!(gl, glUseProgram, unsafe extern "C" fn(u32));
        let compute = make_shader(0x91B9);
        set_source(compute, 1, &source.as_ptr(), null());
        compile(compute);
        let program = make_program();
        attach(program, compute);
        link(program);
        for (object, property, status, log) in [
            (compute, 0x8B81, shader_status, shader_log),
            (program, 0x8B82, program_status, program_log),
        ] {
            let mut ok = 0;
            status(object, property, &mut ok);
            if ok == 0 {
                let mut buf = [0u8; 4096];
                let mut len = 0;
                log(object, buf.len() as i32, &mut len, buf.as_mut_ptr().cast());
                return Err(format!(
                    "compute shader rejected: {}",
                    String::from_utf8_lossy(&buf[..len as usize])
                ));
            }
        }
        use_program(program);

        let error = load!(gl, glGetError, unsafe extern "C" fn() -> u32);
        let gen = load!(gl, glGenBuffers, unsafe extern "C" fn(i32, *mut u32));
        let bind = load!(gl, glBindBuffer, unsafe extern "C" fn(u32, u32));
        let store = load!(
            gl,
            glBufferData,
            unsafe extern "C" fn(u32, isize, *const c_void, u32)
        );
        let base = load!(gl, glBindBufferBase, unsafe extern "C" fn(u32, u32, u32));
        let count = load!(gl, glUniform1ui, unsafe extern "C" fn(i32, u32));
        let run = load!(gl, glDispatchCompute, unsafe extern "C" fn(u32, u32, u32));
        let barrier = load!(gl, glMemoryBarrier, unsafe extern "C" fn(u32));
        let map = load!(
            gl,
            glMapBufferRange,
            unsafe extern "C" fn(u32, isize, isize, u32) -> Handle
        );
        let unmap = load!(gl, glUnmapBuffer, unsafe extern "C" fn(u32) -> u8);
        const STORAGE: u32 = 0x90D2;
        let mut buffers = [0; 2];
        gen(2, buffers.as_mut_ptr());
        let bytes = std::mem::size_of_val(input) as isize;
        for (id, data) in [(buffers[0], input.as_ptr().cast()), (buffers[1], null())] {
            bind(STORAGE, id);
            store(STORAGE, bytes, data, 0x88E8);
        }
        if error() != 0 {
            return Err("could not allocate compute buffers".into());
        }
        let mut n = input.len();
        loop {
            base(STORAGE, 0, buffers[0]);
            base(STORAGE, 1, buffers[1]);
            count(0, n as u32);
            if matches!(mode, Mode::Reduce) {
                n = n.div_ceil(2)
            }
            run(n.div_ceil(64) as u32, 1, 1);
            barrier(0x2000 | 0x0200); // storage reads and CPU buffer mapping
            if error() != 0 {
                return Err("compute dispatch failed".into());
            }
            if n == 1 || matches!(mode, Mode::Map) {
                break;
            }
            buffers.swap(0, 1);
        }
        bind(STORAGE, buffers[1]);
        let ptr = map(STORAGE, 0, (n * 4) as isize, 1);
        if ptr.is_null() {
            return Err("compute readback failed".into());
        }
        let result = std::slice::from_raw_parts(ptr.cast::<i32>(), n).to_vec();
        if unmap(STORAGE) == 0 {
            return Err("compute buffer lost".into());
        }
        Ok(result)
    }
}
