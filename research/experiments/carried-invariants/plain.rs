//! Matched control. Leave the executable's system allocator untouched.
pub const ENABLED: bool = false;

pub fn measure<T>(run: impl FnOnce() -> T) -> (T, (usize, usize)) {
    (run(), (0, 0))
}
