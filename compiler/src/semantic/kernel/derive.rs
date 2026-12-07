//! C3, the one derivation [DER-1]: whether an obligation follows from the
//! facts of the state (C2) at its point, by four fixed steps that always run
//! to completion: instances, definitions, the theory, and the decision.
//!
//! - [`search`] decides a finite problem: saturation, probing of a join's
//!   choice while it is near, splits on every other open item, backjumping.
//! - [`theory`] is step 3: equalities solved over the integers, read
//!   congruence, and Fourier-Motzkin over the inequalities, each tightened
//!   as it is written.
//! - [`number`] holds the exact integers every step computes with, so no
//!   problem stops on the size of a number.
//!
//! A problem's two structural ceilings [DER-2] are the only bounds; nothing
//! counts the derivation's work to select an outcome.

pub(crate) mod literal;
pub(crate) mod number;
pub(crate) mod search;
pub(crate) mod theory;

#[cfg(test)]
mod tests;
