//! Platform loader shared by graphics backends and the native plugin worker.
use std::ffi::{c_char, c_void, CStr};

pub(super) type Handle = *mut c_void;
pub(super) struct Library(Handle);

#[cfg(unix)]
#[cfg_attr(target_os = "linux", link(name = "dl"))]
extern "C" {
    fn dlopen(name: *const c_char, flags: i32) -> Handle;
    fn dlsym(lib: Handle, name: *const c_char) -> Handle;
    fn dlerror() -> *const c_char;
    fn dlclose(lib: Handle) -> i32;
}
#[cfg(windows)]
#[link(name = "kernel32")]
extern "system" {
    fn LoadLibraryExA(name: *const c_char, file: Handle, flags: u32) -> Handle;
    fn LoadLibraryExW(name: *const u16, file: Handle, flags: u32) -> Handle;
    fn GetProcAddress(lib: Handle, name: *const c_char) -> Handle;
    fn FreeLibrary(lib: Handle) -> i32;
}

impl Library {
    pub(super) fn open(name: &'static CStr) -> Result<Self, String> {
        // Only fixed system library names are passed by the backends.
        #[cfg(unix)]
        let lib = unsafe { dlopen(name.as_ptr(), 2) };
        #[cfg(windows)]
        let lib = unsafe { LoadLibraryExA(name.as_ptr(), std::ptr::null_mut(), 0x800) }; // SYSTEM32
        if lib.is_null() {
            return Err(format!(
                "cannot load {}. Check the system graphics driver",
                name.to_string_lossy()
            ));
        }
        Ok(Self(lib))
    }

    // Loading a native library can run its initializers. Only the worker
    // calls this, and only for a trusted path supplied on the command line.
    pub(super) fn open_plugin(path: &std::path::Path) -> Result<Self, String> {
        if !path.is_absolute() {
            return Err("expected an absolute plugin path".into());
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let name =
                std::ffi::CString::new(path.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
            // SAFETY: name is NUL terminated. Copy the loader diagnostic
            // before another call can invalidate it.
            unsafe {
                let lib = dlopen(name.as_ptr(), 2); // RTLD_NOW
                if lib.is_null() {
                    let error = dlerror();
                    if error.is_null() {
                        return Err("cannot load shared library".into());
                    }
                    return Err(CStr::from_ptr(error).to_string_lossy().into_owned());
                }
                Ok(Self(lib))
            }
        }
        #[cfg(windows)]
        {
            use std::os::windows::ffi::OsStrExt;
            let name: Vec<_> = path.as_os_str().encode_wide().chain([0]).collect();
            // SAFETY: an absolute, NUL-terminated UTF-16 path. Look up dependencies
            // in the plugin directory and System32 only.
            let lib = unsafe { LoadLibraryExW(name.as_ptr(), std::ptr::null_mut(), 0x100 | 0x800) };
            if lib.is_null() {
                return Err(std::io::Error::last_os_error().to_string());
            }
            Ok(Self(lib))
        }
    }

    pub(super) unsafe fn symbol(&self, name: *const c_char) -> Handle {
        #[cfg(unix)]
        {
            dlsym(self.0, name)
        }
        #[cfg(windows)]
        {
            GetProcAddress(self.0, name)
        }
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        unsafe {
            #[cfg(unix)]
            dlclose(self.0);
            #[cfg(windows)]
            FreeLibrary(self.0);
        }
    }
}
