pub(super) use crate::library::{Handle, Library};

// Callers must supply the matching ABI and keep the library open for the
// lifetime of the returned function pointer.
macro_rules! load {
    ($resolve:expr,$symbol:ident,$ty:ty) => {{
        let ptr = $resolve(concat!(stringify!($symbol), "\0").as_ptr().cast());
        if ptr.is_null() {
            return Err(format!("graphics driver lacks {}", stringify!($symbol)));
        }
        std::mem::transmute::<Handle, $ty>(ptr)
    }};
}
pub(super) use load;
