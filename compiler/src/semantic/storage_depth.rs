//! [REF-2] how far below its root the storage a path selects lies, in half
//! levels: the one rule by which both checkers tell a proper prefix from the
//! place itself, whatever steps the two are spelled by.
//!
//! A run is a part of its base's elements, so the step after it selects one
//! of those elements: `x[a..b][i]` lies at the level of `x[k]` although it is
//! one step longer, and a run a path ends at lies between its base and the
//! base's elements [REF-4]. A page of a `Paged` is such a run, and so are the
//! entries a key set selects of a map's: `m^[ks]^[i]` lies at the level of
//! `m^[k]` [SHARE-2]. Counting steps would let a write through a run miss a
//! reference to the element it replaces.
//!
//! `s.all` runs over the elements of every segment, and an element of a
//! segment lies two levels below `s`, as `s[i][j]` spells it. So the element
//! taken of `s.all`, or of a range of it, lies two levels down too.

/// What a step selects of its base, or what the steps of a path so far do.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Selected {
    /// One place: a root, a field, an element, a segment.
    Place,
    /// A run of the base's elements.
    Run,
    /// Elements of every segment of a `Segments`.
    SegmentsRun,
}

impl Selected {
    /// The half levels `step` adds to a path that selects `self`, without what
    /// [`Self::at_end`] adds where the path ends at it, and what the longer
    /// path selects.
    pub(crate) const fn then(self, step: Self) -> (i32, Self) {
        match (self, step) {
            (Self::SegmentsRun, Self::Place) => (4, Self::Place),
            (_, Self::Place) => (2, Self::Place),
            (Self::SegmentsRun, Self::Run) | (_, Self::SegmentsRun) => (0, Self::SegmentsRun),
            (_, Self::Run) => (0, Self::Run),
        }
    }

    /// The half level of a run a path ends at.
    pub(crate) const fn at_end(self) -> i32 {
        match self {
            Self::Place => 0,
            Self::Run | Self::SegmentsRun => 1,
        }
    }
}
