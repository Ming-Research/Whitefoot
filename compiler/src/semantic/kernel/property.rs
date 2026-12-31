//! C11, the type property table [TYPE-12]: every type takes one row, and a
//! rule reads a property of a type only through a cell of that row.
//!
//! The table is not written here. The build script reads it from the
//! redesigned specification's chapter 6 and appendix B (`property/source.rs`)
//! and the block includes the result as `generated`. What is written here is the
//! meaning of each value the table of values gives, and the one place a type
//! is matched to a row, [`Resolver::form`].
//!
//! The block reads types through [`Types`], so it does not depend on how a
//! checker represents them. Every query takes the [`Table`] it reads, so a
//! test can read a type under a table with one cell or one row membership
//! changed.

#[cfg(test)]
#[path = "property/source.rs"]
pub(crate) mod source;
#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::fmt::Debug;
use std::hash::Hash;
use std::sync::LazyLock;

mod generated {
    use super::{
        Capability, Cells, Changes, Droppable, Equality, Form, HostCells, Layout, Measure,
        Modifiers, Parts, Placement, ReferenceOrigin, Release, Row, Settles, SharedAccess, Storage,
        Subscript, Table,
    };

    include!(concat!(env!("OUT_DIR"), "/type_properties.rs"));
}

/// The table the redesigned specification states.
pub(crate) static TABLE: LazyLock<Table> = LazyLock::new(generated::generated);

/// One row's form, as its Type form cell names it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Form {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
    Unit,
    Struct,
    Enum,
    FieldedOpaque,
    FieldlessOpaque,
    ArrayConstant,
    Array,
    SlotsConstant,
    Slots,
    RingConstant,
    Ring,
    Segments,
    Paged,
    Box,
    Shared,
    SharedRead,
    Frozen,
    ConcurrentHashMap,
    KeySet,
    Entries,
    DecisionCell,
    SliceRun,
    PagedRun,
    TypeParameter,
    /// Appendix B's row of the host modules' fieldless opaque structs.
    HostHandle,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Parts {
    None,
    FieldsOwned,
    PayloadFieldsOwned,
    ElementsOwned,
    ContentOwned,
    EntriesOwned,
    StateReached,
    ValueReached,
    EntriesReached,
    ElementsReached,
    ByArgument,
}

/// A Copy cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Capability {
    Yes,
    No,
    ByParts,
    ByBound,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Droppable {
    Yes,
    ByParts,
    AsState,
    ByBound,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Equality {
    Yes,
    No,
    ByParts,
    ByBound,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Placement {
    Any,
    AnyButConstItem,
    CellContent,
    ByArgument,
    None,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Storage {
    Inline,
    Cell,
    InACell,
    InACellWithPages,
    StaticAtCapacityZero,
    Runtime,
    ByArgument,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Subscript {
    None,
    Offset,
    EntryOffset,
    Key,
    SegmentOffset,
    Page,
    Injective,
    Contiguous,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Measure {
    None,
    LenConstant,
    LenExact,
    LenBounded,
    CapConstant,
    CapExact,
    HeadBounded,
    BytesBounded,
    RunLen,
    PageCount,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Release {
    No,
    Parts,
    PartsThenCell,
    PartsThenPages,
    PartsThenStorage,
    Storage,
    Handle,
    ByBound,
    NotApplicable,
}

/// A Changes by itself cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Changes {
    Yes,
    No,
    ByHostTable,
    ByArgument,
    NotApplicable,
}

/// A Settles once cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Settles {
    Yes,
    No,
    ByHostTable,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SharedAccess {
    None,
    SharedHandle,
    OneWordCell,
    HostHandle,
    ByArgument,
    NotApplicable,
}

/// A Layout ceiling cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Layout {
    Pair(u64, u64),
    FieldsInSequence,
    TagThenPayloads,
    ElementsRepeated,
    ElementsRepeatedThenAWord,
    ElementsRepeatedThenTwoWords,
    ByArgument,
    NotApplicable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReferenceOrigin {
    None,
    Range,
    Run,
}

/// One row's cells, each the values it holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Cells {
    pub(crate) parts: Vec<Parts>,
    pub(crate) copy: Vec<Capability>,
    pub(crate) drop: Vec<Droppable>,
    pub(crate) equality: Vec<Equality>,
    pub(crate) placement: Vec<Placement>,
    pub(crate) storage: Vec<Storage>,
    pub(crate) subscript: Vec<Subscript>,
    pub(crate) measures: Vec<Measure>,
    pub(crate) release: Vec<Release>,
    pub(crate) changes: Vec<Changes>,
    pub(crate) settles: Vec<Settles>,
    pub(crate) shared_access: Vec<SharedAccess>,
    pub(crate) layout: Vec<Layout>,
    pub(crate) reference_origin: Vec<ReferenceOrigin>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Row {
    pub(crate) form: Form,
    pub(crate) cells: Cells,
}

/// The capability modifiers a declaration writes [TYPE-2].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Modifiers {
    pub(crate) nocopy: bool,
    pub(crate) nodrop: bool,
}

/// A host opaque struct's row of its module's table [PRE-2].
#[derive(Clone, Debug)]
pub(crate) struct HostCells {
    /// The module below `std`.
    pub(crate) module: String,
    pub(crate) name: String,
    pub(crate) changes: Changes,
    pub(crate) settles: Settles,
}

/// The type property table, appendix B's row and the facts of the
/// declarations its cells read.
#[derive(Clone, Debug)]
pub(crate) struct Table {
    pub(crate) rows: Vec<Row>,
    pub(crate) host_row: Row,
    /// The host structs appendix B's row names, each as its module below
    /// `std` and its name.
    pub(crate) host_row_names: Vec<(String, String)>,
    /// Each host opaque struct's row of its module's table [PRE-2].
    pub(crate) host_cells: Vec<HostCells>,
    /// The modifiers of appendix A's opaque structs, by name.
    pub(crate) prelude_modifiers: Vec<(String, Modifiers)>,
}

impl Table {
    pub(crate) fn row(&self, form: Form) -> Option<&Row> {
        if form == Form::HostHandle {
            return Some(&self.host_row);
        }
        self.rows.iter().find(|row| row.form == form)
    }

    fn prelude_modifiers(&self, name: &str) -> Modifiers {
        self.prelude_modifiers
            .iter()
            .find(|(declared, _)| declared == name)
            .map(|(_, modifiers)| *modifiers)
            .unwrap_or_default()
    }

    fn host_cells_of(&self, module: &str, name: &str) -> Option<&HostCells> {
        self.host_cells
            .iter()
            .find(|cells| cells.module == module && cells.name == name)
    }

    /// Whether a host module's table says a value of its struct `name` changes
    /// by itself [PRE-2].
    pub(crate) fn changes_by_itself(&self, module: &str, name: &str) -> bool {
        self.host_cells_of(module, name)
            .is_some_and(|cells| cells.changes == Changes::Yes)
    }

    fn names_host_struct(&self, module: &str, name: &str) -> bool {
        self.host_row_names
            .iter()
            .any(|(m, n)| m == module && n == name)
    }
}

/// The prelude's opaque structs [PRE-1], each a form of the table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum PreludeStruct {
    Array,
    Slots,
    Ring,
    Segments,
    Paged,
    Box,
    Shared,
    SharedRead,
    Frozen,
    ConcurrentHashMap,
    KeySet,
    Entries,
    DecisionCell,
}

impl PreludeStruct {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Array => "Array",
            Self::Slots => "Slots",
            Self::Ring => "Ring",
            Self::Segments => "Segments",
            Self::Paged => "Paged",
            Self::Box => "Box",
            Self::Shared => "Shared",
            Self::SharedRead => "SharedRead",
            Self::Frozen => "Frozen",
            Self::ConcurrentHashMap => "ConcurrentHashMap",
            Self::KeySet => "KeySet",
            Self::Entries => "Entries",
            Self::DecisionCell => "DecisionCell",
        }
    }
}

/// Whether a form is written with its const argument `N`, and its value where
/// it is known [TYPE-12].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Capacity {
    Constant(Option<u64>),
    Runtime,
}

/// A declared struct or enum as the cells read it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Declared {
    pub(crate) opaque: bool,
    pub(crate) modifiers: Modifiers,
    /// The module below `std` and the name, for a struct a host module
    /// declares [PRE-2].
    pub(crate) host: Option<(String, String)>,
}

/// What a type is, as far as choosing its row and reading its cells needs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Kind<T> {
    Integer {
        bits: u8,
        signed: bool,
    },
    Float {
        bits: u8,
    },
    Unit,
    Struct {
        declared: Declared,
        fields: Vec<T>,
    },
    /// An enum, with its number of variants and every variant's payload
    /// fields in order.
    Enum {
        declared: Declared,
        variants: usize,
        payloads: Vec<T>,
    },
    /// A prelude opaque struct with its type arguments. `entry` is the
    /// `Option<V>` a map's or entries' index step selects.
    Prelude {
        form: PreludeStruct,
        arguments: Vec<T>,
        capacity: Capacity,
        entry: Option<T>,
    },
    /// A type parameter standing for itself, with what its bound grants.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "only the table's tests ask of a type parameter standing for itself"
        )
    )]
    Parameter {
        copy: bool,
        drop: bool,
        equality: bool,
    },
}

/// How a checker's types are read.
pub(crate) trait Types {
    type Ty: Copy + Eq + Hash + Debug;
    /// What `ty` is; `None` for a type this view cannot describe.
    fn kind(&self, ty: Self::Ty) -> Option<Kind<Self::Ty>>;
}

/// Each query reads one table over one view of types.
pub(crate) struct Resolver<'a, V: Types> {
    pub(crate) table: &'a Table,
    pub(crate) types: &'a V,
}

impl<V: Types> Resolver<'_, V> {
    /// The one place a type is matched to a row [TYPE-12]: a type a row
    /// names takes that row, and any other its class's.
    pub(crate) fn form(&self, kind: &Kind<V::Ty>) -> Form {
        match kind {
            Kind::Integer { bits, signed } => match (bits, signed) {
                (8, true) => Form::I8,
                (8, false) => Form::U8,
                (16, true) => Form::I16,
                (16, false) => Form::U16,
                (32, true) => Form::I32,
                (32, false) => Form::U32,
                (_, true) => Form::I64,
                (_, false) => Form::U64,
            },
            Kind::Float { bits: 32 } => Form::F32,
            Kind::Float { .. } => Form::F64,
            Kind::Unit => Form::Unit,
            Kind::Struct { declared, fields } => match (declared.opaque, fields.is_empty()) {
                (false, _) => Form::Struct,
                (true, false) => Form::FieldedOpaque,
                (true, true) => match &declared.host {
                    Some((module, name)) if self.table.names_host_struct(module, name) => {
                        Form::HostHandle
                    }
                    _ => Form::FieldlessOpaque,
                },
            },
            Kind::Enum { .. } => Form::Enum,
            Kind::Prelude { form, capacity, .. } => {
                let constant = matches!(capacity, Capacity::Constant(_));
                match (form, constant) {
                    (PreludeStruct::Array, true) => Form::ArrayConstant,
                    (PreludeStruct::Array, false) => Form::Array,
                    (PreludeStruct::Slots, true) => Form::SlotsConstant,
                    (PreludeStruct::Slots, false) => Form::Slots,
                    (PreludeStruct::Ring, true) => Form::RingConstant,
                    (PreludeStruct::Ring, false) => Form::Ring,
                    (PreludeStruct::Segments, _) => Form::Segments,
                    (PreludeStruct::Paged, _) => Form::Paged,
                    (PreludeStruct::Box, _) => Form::Box,
                    (PreludeStruct::Shared, _) => Form::Shared,
                    (PreludeStruct::SharedRead, _) => Form::SharedRead,
                    (PreludeStruct::Frozen, _) => Form::Frozen,
                    (PreludeStruct::ConcurrentHashMap, _) => Form::ConcurrentHashMap,
                    (PreludeStruct::KeySet, _) => Form::KeySet,
                    (PreludeStruct::Entries, _) => Form::Entries,
                    (PreludeStruct::DecisionCell, _) => Form::DecisionCell,
                }
            }
            Kind::Parameter { .. } => Form::TypeParameter,
        }
    }

    fn described(&self, ty: V::Ty) -> Option<(Kind<V::Ty>, &Row)> {
        let kind = self.types.kind(ty)?;
        let row = self.table.row(self.form(&kind))?;
        Some((kind, row))
    }

    fn modifiers(&self, kind: &Kind<V::Ty>) -> Modifiers {
        match kind {
            Kind::Struct { declared, .. } | Kind::Enum { declared, .. } => declared.modifiers,
            Kind::Prelude { form, .. } => self.table.prelude_modifiers(form.name()),
            _ => Modifiers::default(),
        }
    }

    /// The proper owned parts' types, as the Parts cell selects them [OWN-15].
    pub(crate) fn proper_parts(&self, kind: &Kind<V::Ty>, row: &Row) -> Vec<V::Ty> {
        let mut parts = Vec::new();
        for value in &row.cells.parts {
            match (value, kind) {
                (Parts::FieldsOwned, Kind::Struct { fields, .. }) => parts.extend(fields),
                (Parts::PayloadFieldsOwned, Kind::Enum { payloads, .. }) => {
                    parts.extend(payloads);
                }
                (Parts::ElementsOwned | Parts::ContentOwned, Kind::Prelude { arguments, .. }) => {
                    parts.extend(arguments.first());
                }
                (Parts::EntriesOwned, Kind::Prelude { entry, .. }) => parts.extend(entry),
                _ => {}
            }
        }
        parts
    }

    /// The parts a step below a place of the type selects, owned or reached:
    /// the proper owned parts, and the state, value, entries or elements a
    /// handle or a reference names [TYPE-12].
    pub(crate) fn reached_parts(&self, kind: &Kind<V::Ty>, row: &Row) -> Vec<V::Ty> {
        let mut parts = self.proper_parts(kind, row);
        for value in &row.cells.parts {
            match (value, kind) {
                (
                    Parts::StateReached | Parts::ValueReached | Parts::ElementsReached,
                    Kind::Prelude { arguments, .. },
                ) => parts.extend(arguments.first()),
                (Parts::EntriesReached, Kind::Prelude { entry, .. }) => parts.extend(entry),
                _ => {}
            }
        }
        parts
    }

    /// Every type a walk of reached parts meets from `ty`, `ty` among them;
    /// `None` where one of them is a type the view cannot describe.
    pub(crate) fn all_reached(&self, ty: V::Ty) -> Option<Vec<V::Ty>> {
        let mut pending = vec![ty];
        let mut seen = HashSet::new();
        let mut reached = Vec::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            reached.push(current);
            let (kind, row) = self.described(current)?;
            pending.extend(self.reached_parts(&kind, row));
        }
        Some(reached)
    }

    /// The owned parts of a type, the type itself among them [OWN-15], each
    /// once.
    pub(crate) fn owned_parts(&self, ty: V::Ty) -> Option<Vec<V::Ty>> {
        let mut pending = vec![ty];
        let mut seen = HashSet::new();
        let mut parts = Vec::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            parts.push(current);
            let (kind, row) = self.described(current)?;
            pending.extend(self.proper_parts(&kind, row));
        }
        Some(parts)
    }

    /// A capability read `by parts`: true where every type the walk meets
    /// grants it, a type met again adding nothing [OWN-1].
    fn by_parts(
        &self,
        ty: V::Ty,
        own: impl Fn(&Self, &Kind<V::Ty>, &Row) -> Option<Verdict>,
    ) -> Option<bool> {
        let mut pending = vec![ty];
        let mut seen = HashSet::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            let (kind, row) = self.described(current)?;
            match own(self, &kind, row)? {
                Verdict::Holds => {}
                Verdict::Fails => return Some(false),
                Verdict::ByParts => pending.extend(self.proper_parts(&kind, row)),
            }
        }
        Some(true)
    }

    /// Whether the type is an equality type [OP-16].
    pub(crate) fn equality(&self, ty: V::Ty) -> Option<bool> {
        self.by_parts(ty, |this, kind, row| {
            Some(match row.cells.equality.first()? {
                Equality::Yes => Verdict::Holds,
                Equality::No => Verdict::Fails,
                Equality::NotApplicable => return None,
                Equality::ByBound => match kind {
                    Kind::Parameter { equality, .. } => Verdict::from(*equality),
                    _ => return None,
                },
                Equality::ByParts => {
                    let modifiers = this.modifiers(kind);
                    if modifiers.nocopy || modifiers.nodrop {
                        Verdict::Fails
                    } else {
                        Verdict::ByParts
                    }
                }
            })
        })
    }

    /// Whether a const item may have the type [CONST-2]: no owned part, the
    /// type itself among them, has a Placement cell that excludes a const
    /// item.
    pub(crate) fn const_item(&self, ty: V::Ty) -> Option<bool> {
        for part in self.owned_parts(ty)? {
            let (_, row) = self.described(part)?;
            if row
                .cells
                .placement
                .iter()
                .any(|placement| *placement != Placement::Any)
            {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Whether a range step forms a reference over a place of the type
    /// [REF-4]: its Reference origin cell gives a range kind.
    pub(crate) fn has_range_kind(&self, ty: V::Ty) -> Option<bool> {
        let (_, row) = self.described(ty)?;
        Some(
            row.cells
                .reference_origin
                .iter()
                .any(|origin| *origin != ReferenceOrigin::None),
        )
    }

    /// The first type of a path below a place of the type, the type itself
    /// among them, whose Shared access cell is `shared handle`: a write or a
    /// consumption of the place may end that handle [PAR-1].
    pub(crate) fn first_shared_handle(&self, ty: V::Ty) -> Option<Option<V::Ty>> {
        for part in self.paths_below(ty)? {
            let (_, row) = self.described(part)?;
            if row
                .cells
                .shared_access
                .contains(&SharedAccess::SharedHandle)
            {
                return Some(Some(part));
            }
        }
        Some(None)
    }

    /// The types of the paths below a place of the type, the type itself
    /// among them: its owned parts, and the entries or elements a referent's
    /// index step selects, which are paths of the same root. A shared
    /// object's state and a frozen object's value are roots of their own and
    /// are not below it [OWN-15].
    pub(crate) fn paths_below(&self, ty: V::Ty) -> Option<Vec<V::Ty>> {
        let mut pending = vec![ty];
        let mut seen = HashSet::new();
        let mut below = Vec::new();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            below.push(current);
            let (kind, row) = self.described(current)?;
            pending.extend(self.proper_parts(&kind, row));
            for value in &row.cells.parts {
                match (value, &kind) {
                    (Parts::ElementsReached, Kind::Prelude { arguments, .. }) => {
                        pending.extend(arguments.first());
                    }
                    (Parts::EntriesReached, Kind::Prelude { entry, .. }) => pending.extend(entry),
                    _ => {}
                }
            }
        }
        Some(below)
    }

    /// The type's Settles once cell, `by host table` read from its host
    /// module's table.
    pub(crate) fn settles_once(&self, ty: V::Ty) -> Option<bool> {
        let (kind, row) = self.described(ty)?;
        Some(row.cells.settles.iter().any(|settles| {
            match settles {
                Settles::Yes => true,
                Settles::ByHostTable => self
                    .host_cells_of(&kind)
                    .is_some_and(|cells| cells.settles == Settles::Yes),
                _ => false,
            }
        }))
    }

    /// The row a host module's table gives the type, for one it declares.
    fn host_cells_of(&self, kind: &Kind<V::Ty>) -> Option<&HostCells> {
        let Kind::Struct { declared, .. } = kind else {
            return None;
        };
        let (module, name) = declared.host.as_ref()?;
        self.table.host_cells_of(module, name)
    }

    /// Whether a part the type reaches, owned or reached through a handle or
    /// a reference, the type itself among them, has the Shared access cell
    /// `one-word cell` [PAR-1].
    pub(crate) fn reaches_one_word_cell(&self, ty: V::Ty) -> Option<bool> {
        for part in self.all_reached(ty)? {
            let (_, row) = self.described(part)?;
            if row.cells.shared_access.contains(&SharedAccess::OneWordCell) {
                return Some(true);
            }
        }
        Some(false)
    }

    /// The type's layout ceiling, `(size, alignment)` in bytes [OP-9]; `None`
    /// where the column does not apply or a size leaves `u64`.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the layout column [OP-9] is read only by the table's tests until the checker reads it"
        )
    )]
    pub(crate) fn layout_ceiling(&self, ty: V::Ty) -> Option<(u64, u64)> {
        self.layout(ty, &mut Vec::new())
    }

    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the layout column [OP-9] is read only by the table's tests until the checker reads it"
        )
    )]
    fn layout(&self, ty: V::Ty, visiting: &mut Vec<V::Ty>) -> Option<(u64, u64)> {
        if visiting.contains(&ty) {
            return None;
        }
        let (kind, row) = self.described(ty)?;
        let value = *row.cells.layout.first()?;
        visiting.push(ty);
        let pair = match (value, &kind) {
            (Layout::Pair(size, align), _) => Some((size, align)),
            (Layout::FieldsInSequence, Kind::Struct { fields, .. }) => fields
                .iter()
                .map(|field| self.layout(*field, visiting))
                .collect::<Option<Vec<_>>>()
                .and_then(|pairs| sequence(&pairs)),
            (
                Layout::TagThenPayloads,
                Kind::Enum {
                    payloads, variants, ..
                },
            ) => {
                if payloads.is_empty() {
                    Some(if *variants <= 2 { (1, 1) } else { (4, 4) })
                } else {
                    let mut pairs = vec![(4, 4)];
                    for payload in payloads {
                        pairs.push(self.layout(*payload, visiting)?);
                    }
                    sequence(&pairs)
                }
            }
            (
                Layout::ElementsRepeated
                | Layout::ElementsRepeatedThenAWord
                | Layout::ElementsRepeatedThenTwoWords,
                Kind::Prelude {
                    arguments,
                    capacity: Capacity::Constant(Some(count)),
                    ..
                },
            ) => {
                let element = self.layout(*arguments.first()?, visiting)?;
                let block = repeated(element, *count)?;
                let words = match value {
                    Layout::ElementsRepeatedThenAWord => 1,
                    Layout::ElementsRepeatedThenTwoWords => 2,
                    _ => 0,
                };
                let mut pairs = vec![block];
                pairs.extend(std::iter::repeat_n((8, 8), words));
                if words == 0 {
                    Some(block)
                } else {
                    sequence(&pairs)
                }
            }
            _ => None,
        };
        visiting.pop();
        pair
    }
}

/// A capability walk's verdict on one type.
enum Verdict {
    Holds,
    Fails,
    /// As every proper owned part.
    ByParts,
}

impl From<bool> for Verdict {
    fn from(holds: bool) -> Self {
        if holds { Self::Holds } else { Self::Fails }
    }
}

/// `round_up(x, a) = ceil(x / a) * a` [OP-9].
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the layout column [OP-9] is read only by the table's tests until the checker reads it"
    )
)]
fn round_up(value: u64, align: u64) -> Option<u64> {
    value.div_ceil(align).checked_mul(align)
}

/// OP-9's sequence rule over `(size, alignment)` pairs.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the layout column [OP-9] is read only by the table's tests until the checker reads it"
    )
)]
pub(crate) fn sequence(pairs: &[(u64, u64)]) -> Option<(u64, u64)> {
    let mut offset = 0_u64;
    let mut align = 1_u64;
    for (size, field_align) in pairs {
        offset = round_up(offset, *field_align)?.checked_add(*size)?;
        align = align.max(*field_align);
    }
    Some((round_up(offset, align)?, align))
}

/// An element's pair repeated once for each of `count` slots, the sequence
/// rule over that many copies.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the layout column [OP-9] is read only by the table's tests until the checker reads it"
    )
)]
fn repeated(element: (u64, u64), count: u64) -> Option<(u64, u64)> {
    if count == 0 {
        return Some((0, 1));
    }
    let (size, align) = element;
    Some((round_up(size, align)?.checked_mul(count)?, align))
}
