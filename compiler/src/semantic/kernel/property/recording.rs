//! A recorder of each type property the active checker decides, beside what
//! the type property table gives for the same type, for the compiler test
//! that compares the two over the conformance corpus.
//!
//! Recording is off unless a test starts it on its thread; the checker then
//! answers each property a second time from the table and changes no
//! verdict. A worker that [`crate::in_parallel`] starts records into the
//! recording of the thread that started it. It is deleted with the active
//! checker when the new checker becomes active.

use std::cell::RefCell;
use std::sync::{Arc, LazyLock, Mutex, PoisonError};

use super::{Form, Place, Placement, TABLE, Table};

/// A property the active checker decides by a type, with the rules that read
/// it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Question {
    /// The copy capability [OWN-1].
    Copy,
    /// The drop capability [OWN-1, PROV-6].
    Drop,
    /// Whether the release does work [FN-10, PROV-6].
    ReleaseDoesWork,
    /// Whether the type is an equality type [OP-16].
    Equality,
    /// Whether a const item may have the type [CONST-2].
    ConstItem,
    /// Whether a container's own storage is on the heap [STOR-8].
    HeapStorage,
    /// Whether a value of the type takes one place [TYPE-9].
    Placement,
    /// Whether the type may be frozen content [SHARE-1].
    FrozenContent,
    /// Whether a guard may reach the type [SHARE-2].
    Guard,
    /// Whether a linear state's parts hold its own handle [SHARE-1].
    OwnHandle,
    /// Whether a callable boundary reaches a one-word cell [SHARE-3].
    OneWordCell,
}

impl Question {
    /// The rules whose rejection this property decides.
    pub(crate) fn rules(self) -> &'static [&'static str] {
        match self {
            Self::Copy | Self::Drop => &["OWN-1", "PROV-6"],
            Self::ReleaseDoesWork => &["FN-10", "PROV-6", "STOR-3"],
            Self::Equality => &["OP-1", "OP-16"],
            Self::ConstItem => &["CONST-2"],
            Self::HeapStorage => &["STOR-8"],
            Self::Placement => &["TYPE-9"],
            Self::FrozenContent | Self::OwnHandle => &["SHARE-1"],
            Self::Guard => &["SHARE-2"],
            Self::OneWordCell => &["SHARE-3", "PAR-1"],
        }
    }
}

/// One property of one type, as the active checker and the table answer it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Record {
    pub(crate) question: Question,
    /// The type as the active checker names it.
    pub(crate) ty: String,
    /// The node and position the property was decided at, for a property
    /// the active checker decides where a type is written.
    pub(crate) site: Option<String>,
    /// The part the active checker refused at a site, and the place it
    /// refused it at.
    pub(crate) refused: Option<(String, Place)>,
    pub(crate) old: bool,
    /// The table's answer; `None` where it cannot read the type.
    pub(crate) new: Option<bool>,
    /// The answer each entry of [`EXPECTED`] predicts, in its order: the
    /// table's answer under that entry's table of [`expected_tables`], or,
    /// for a [`Change::Active`] entry, the answer its deviation gives.
    pub(crate) under: Vec<Option<bool>>,
}

/// One difference between the active rules and the table that the
/// comparison expects, bound to what changed.
pub(crate) struct Expected {
    pub(crate) name: &'static str,
    /// The draft rule and the decision that changed it.
    pub(crate) ground: &'static str,
    pub(crate) change: Change,
}

pub(crate) enum Change {
    /// One cell or one row membership set to what the active rules give: a
    /// disagreement is this entry's when the table so changed gives the
    /// active checker's answer.
    Table(fn(&mut Table)),
    /// A property whose active value is no value of its column: the
    /// disagreement is this entry's when its question matches and the part
    /// the active checker refused is of a type `type_prefix` begins, at a
    /// place outside `admitted`.
    Site {
        question: Question,
        type_prefix: &'static str,
        admitted: &'static [Place],
    },
    /// An answer of the active checker that differs from the active rules
    /// as well as from the table: the disagreement is this entry's when the
    /// deviation, applied to the table's answer, gives the active answer.
    Active(Deviation),
}

/// An answer the active checker gives against the active rules, kept by a
/// decision until the new checker replaces it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Deviation {
    /// The copy walk answers no copy for a runtime-capacity `Array<T>`,
    /// which OWN-1 gives its element's capabilities: the active checker
    /// judges no TYPE-9 home at a binding, and that answer keeps a copy of a
    /// cell's content out of one (decision
    /// `active-copy-walk-keeps-runtime-arrays-out-of-bindings`). It predicts
    /// no copy only where the table gives the type its element's Copy
    /// answer, so a wrong cell or resolution still disagrees.
    RuntimeArrayCopy,
}

/// The differences between the active rules and the table, each with its
/// ground (`research/investigations/type-property-table/DESIGN.md`,
/// sections 4 and 7).
pub(crate) static EXPECTED: &[Expected] = &[
    Expected {
        name: "an enum's Placement",
        ground: "CONST-2 reads the enum row's Placement `any`; the active rules exclude a const item of an enum type (DESIGN.md section 7 row 1, the owner's decision)",
        change: Change::Table(|table| {
            if let Some(row) = table.row_mut(Form::Enum) {
                row.cells.placement = vec![Placement::AnyButConstItem];
            }
        }),
    },
    Expected {
        name: "a map's places",
        ground: "TYPE-9 reads `ConcurrentHashMap<V>`'s Placement `any but const item`; the active rules admit a map only as a shared object's state, a reference's referent and an exchange (DESIGN.md section 7 row 3, item 111)",
        change: Change::Site {
            question: Question::Placement,
            type_prefix: "ConcurrentHashMap<",
            admitted: &[Place::SharedState, Place::Reference, Place::Exchange],
        },
    },
    Expected {
        name: "a runtime-capacity Array's copy",
        ground: "OWN-1 and the draft's `Array<T>` row give a runtime-capacity Array its element's copy; the active copy walk answers no copy, which keeps a copy of a cell's content out of a binding, where the active checker judges no TYPE-9 home (DESIGN.md section 15, the owner's decision)",
        change: Change::Active(Deviation::RuntimeArrayCopy),
    },
];

/// The table changed by each entry of [`EXPECTED`], in order; an entry of
/// [`Change::Site`] or [`Change::Active`] reads the table unchanged.
pub(crate) fn expected_tables() -> &'static [Table] {
    static TABLES: LazyLock<Vec<Table>> = LazyLock::new(|| {
        EXPECTED
            .iter()
            .map(|expected| {
                let mut table = TABLE.clone();
                if let Change::Table(change) = expected.change {
                    change(&mut table);
                }
                table
            })
            .collect()
    });
    &TABLES
}

pub(crate) fn reuse_answer() -> bool {
    static REUSE: LazyLock<bool> = LazyLock::new(|| {
        match std::env::var("WF_PROPERTY_ARM").as_deref() {
            Ok("base") => false,
            Ok("table" | "both") => true,
            _ => panic!("unknown property comparison"),
        }
    });
    *REUSE
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Vec<Record>>>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Sink);

impl Recording {
    pub(crate) fn start() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Vec::new())));
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn finish(self) -> Vec<Record> {
        let mut records = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::take(&mut *records)
    }
}

impl std::ops::Drop for Recording {
    fn drop(&mut self) {
        join(None);
    }
}

/// The recording of this thread, for a worker it starts.
pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

/// Records on this thread into `sink` from now on: a worker joins the
/// recording of the thread that started it.
pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

/// Whether a test records on this thread.
#[cfg(test)]
pub(crate) fn active() -> bool {
    SINK.with(|sink| sink.borrow().is_some())
}

/// Never outside the compiler's own tests.
#[cfg(not(test))]
pub(crate) const fn active() -> bool {
    false
}

pub(crate) fn record(record: Record) {
    if let Some(Sink(records)) = current() {
        records
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(record);
    }
}
