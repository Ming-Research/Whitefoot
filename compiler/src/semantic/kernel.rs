//! The blocks of the checker the redesigned specification describes
//! (`spec/next/`), built beside the active checker, which stays the
//! acceptance path until one merge makes the new specification active.
//!
//! Until the new checker reads them, the compiler's own tests are the only
//! consumer of much of these blocks.
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the new checker's blocks have no consumer outside the compiler's tests until the checker that reads them is built"
    )
)]

pub(crate) mod property;
pub(crate) mod relation;
