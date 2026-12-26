//! A value of a formed relation held once however many places name it.
//!
//! A `define` used twice gives two places the one application or subscript
//! offset it forms, and a chain of such `define`s written out as a tree
//! doubles with each link. Each of those values is held once, so copying a
//! read copies a pointer, hashing one reads a stored hash, and comparing two
//! reads compares each pair of values once
//! (decision `checking-work-never-grows-exponentially`). A walk below a
//! relation's reads remembers by [`Shared::address`] what it has done.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::collections::hash_map::DefaultHasher;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::Arc;

#[cfg(test)]
use super::super::tallies::{self, Tally};

/// A shared value, equal and ordered as the value itself is.
pub(crate) struct Shared<T>(Arc<Held<T>>);

struct Held<T> {
    /// The value's hash, computed once from the stored hashes of the shared
    /// values it holds.
    hash: u64,
    value: T,
}

impl<T: Hash> Shared<T> {
    pub(crate) fn new(value: T) -> Self {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        Self(Arc::new(Held {
            hash: hasher.finish(),
            value,
        }))
    }
}

impl<T> Shared<T> {
    /// The identity of the value held, for a walk to remember while it
    /// borrows the relation that holds it.
    pub(crate) fn address(&self) -> usize {
        Arc::as_ptr(&self.0).cast::<()>() as usize
    }
}

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0.value
    }
}

impl<T> Hash for Shared<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

/// The pairs of addresses the comparison in progress has found equal, kept
/// only until the outermost comparison returns, while both values of each
/// pair are borrowed.
#[derive(Default)]
struct Compared {
    depth: usize,
    equal: HashSet<(usize, usize)>,
}

thread_local! {
    static COMPARED: RefCell<Compared> = RefCell::default();
}

/// One comparison in progress; dropping the outermost forgets the pairs.
struct Comparing;

impl Comparing {
    fn begin() -> Self {
        COMPARED.with(|compared| compared.borrow_mut().depth += 1);
        Self
    }
}

impl Drop for Comparing {
    fn drop(&mut self) {
        COMPARED.with(|compared| {
            let mut compared = compared.borrow_mut();
            compared.depth -= 1;
            if compared.depth == 0 && !compared.equal.is_empty() {
                compared.equal = HashSet::new();
            }
        });
    }
}

impl<T: Ord> Ord for Shared<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            return Ordering::Equal;
        }
        let pair = (self.address(), other.address());
        let _comparing = Comparing::begin();
        if COMPARED.with(|compared| compared.borrow().equal.contains(&pair)) {
            return Ordering::Equal;
        }
        #[cfg(test)]
        tallies::add(Tally::Comparison);
        let ordering = self.0.value.cmp(&other.0.value);
        if ordering == Ordering::Equal {
            COMPARED.with(|compared| compared.borrow_mut().equal.insert(pair));
        }
        ordering
    }
}

impl<T: Ord> PartialOrd for Shared<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord> PartialEq for Shared<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.hash == other.0.hash && self.cmp(other) == Ordering::Equal
    }
}

impl<T: Ord> Eq for Shared<T> {}

/// How many shared values inside one another a debug form writes out, since
/// a chain of them written whole doubles with each link.
const WRITTEN_DEPTH: usize = 6;

thread_local! {
    static WRITING: Cell<usize> = const { Cell::new(0) };
}

impl<T: fmt::Debug> fmt::Debug for Shared<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let depth = WRITING.get();
        if depth == WRITTEN_DEPTH {
            return formatter.write_str("..");
        }
        WRITING.set(depth + 1);
        let written = self.0.value.fmt(formatter);
        WRITING.set(depth);
        written
    }
}
