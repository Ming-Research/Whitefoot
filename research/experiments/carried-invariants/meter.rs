//! Standalone instrument for an isolated test executable. Count successful
//! allocation requests on the calling thread. A resize costs its new size.
//! The compiler crate itself retains its unsafe-code prohibition.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

pub const ENABLED: bool = true;

thread_local! {
    static COUNTS: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
}

pub fn measure<T>(run: impl FnOnce() -> T) -> (T, (usize, usize)) {
    COUNTS.with(|cell| {
        assert!(cell.replace(Some((0, 0))).is_none());
        let result = run();
        (result, cell.take().unwrap())
    })
}

fn counted(p: *mut u8, bytes: usize) -> *mut u8 {
    if !p.is_null() {
        let _ = COUNTS.try_with(|cell| {
            if let Some((calls, total)) = cell.get() {
                cell.set(Some((calls.saturating_add(1), total.saturating_add(bytes))));
            }
        });
    }
    p
}

#[global_allocator]
static ALLOCATOR: Meter = Meter;
struct Meter;

// SAFETY: forward every call, pointer, size and layout unmodified to System.
// Counting never reads the allocation, allocates or unwinds.
unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        counted(unsafe { System.alloc(layout) }, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        counted(unsafe { System.alloc_zeroed(layout) }, layout.size())
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        counted(unsafe { System.realloc(p, layout, size) }, size)
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe { System.dealloc(p, layout) }
    }
}
