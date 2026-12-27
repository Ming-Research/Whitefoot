use super::source::generate;
use super::{
    Capacity, Changes, Declared, Form, Kind, Layout, Measure, Modifiers, Place, PreludeStruct,
    ReferenceOrigin, Resolver, Settles, Subscript, TABLE, Types,
};

const CORE: &str = include_str!("../../../../../spec/kernel-spec.md");
const APPENDIX: &str = include_str!("../../../../../spec/kernel-appendix.md");

/// The faults `generate` reports for the specification with one text replaced.
fn faults_with(core: (&str, &str), appendix: (&str, &str)) -> Vec<String> {
    assert!(
        CORE.contains(core.0) && APPENDIX.contains(appendix.0),
        "the replaced text is in the specification"
    );
    generate(&CORE.replacen(core.0, core.1, 1), &APPENDIX.replacen(appendix.0, appendix.1, 1))
        .expect_err("the changed specification is refused")
}

/// [TYPE-12] the build reads the property table whole, and refuses a cell
/// holding a value whose meaning the block does not implement, a value the
/// table of values does not give its column, a row the block does not
/// resolve, a form left without a row, and a known value the table of values
/// drops, each named.
#[test]
fn the_build_reads_the_table_and_names_each_fault() {
    generate(CORE, APPENDIX).expect("the draft's table reads");
    let row = "| `KeySet` | none | by parts | by parts | by parts | any but const item | runtime | none | len bounded; bytes bounded | storage |";
    let faults = faults_with(
        (row, &row.replace("| storage |", "| storage, twice |")),
        ("", ""),
    );
    assert!(
        faults.iter().any(|fault| fault.contains("`KeySet`") && fault.contains("storage, twice")),
        "{faults:?}"
    );
    let faults = faults_with(
        (row, &row.replace("| runtime |", "| inline; parts |")),
        ("", ""),
    );
    assert!(
        faults.iter().any(|fault| fault.contains("Storage") && fault.contains("`parts`")),
        "{faults:?}"
    );
    let faults = faults_with(("| `KeySet` |", "| `KeySets` |"), ("", ""));
    assert!(
        faults.iter().any(|fault| fault.contains("`KeySets`"))
            && faults.iter().any(|fault| fault.contains("no row for `KeySet`")),
        "{faults:?}"
    );
    let value = "| Release does work | `handle` |";
    let faults = faults_with((value, "| Release does work | `handled` |"), ("", ""));
    assert!(
        faults.iter().any(|fault| fault.contains("`handled`"))
            && faults.iter().any(|fault| fault.contains("`handle` of column Release does work")),
        "{faults:?}"
    );
    for row in ["| `Clock` | sometimes | no |", "| `Clock` | yes | sometimes |", "| `Clock` | yes |"] {
        let faults = faults_with(("", ""), ("| `Clock` | yes | no |", row));
        assert!(
            faults.iter().any(|fault| fault.contains("Clock")),
            "{row}: {faults:?}"
        );
    }
}

/// A Windows checkout ends the draft's lines with CRLF, since `.gitattributes`
/// leaves Markdown to git's text conversion; the build reads the same table
/// from it.
#[test]
fn a_specification_with_crlf_line_ends_builds_the_same_table() {
    assert_eq!(
        generate(&CORE.replace('\n', "\r\n"), &APPENDIX.replace('\n', "\r\n")),
        generate(CORE, APPENDIX)
    );
}

/// The built table is the draft's: every form has its row, appendix B's row
/// lists the 23 host structs, and its module tables give the four
/// self-changing ones.
#[test]
fn the_built_table_is_the_drafts() {
    assert_eq!(TABLE.rows.len(), 34);
    assert_eq!(TABLE.host_row_names.len(), 23);
    let changing = TABLE
        .host_cells
        .iter()
        .filter(|cells| cells.changes == Changes::Yes)
        .map(|cells| format!("{}::{}", cells.module, cells.name))
        .collect::<Vec<_>>();
    let settling = TABLE
        .host_cells
        .iter()
        .filter(|cells| cells.settles == Settles::Yes)
        .map(|cells| format!("{}::{}", cells.module, cells.name))
        .collect::<Vec<_>>();
    assert_eq!(settling, ["time::CancelState"]);
    assert_eq!(
        changing,
        ["time::Clock", "time::WallClock", "io::HandleFactory", "process::MemoryMeter"]
    );
    let entries = TABLE.row(Form::Entries).expect("a row");
    assert_eq!(entries.cells.layout, [Layout::Pair(24, 8)]);
    assert_eq!(entries.cells.measures, [Measure::LenExact]);
    let run = TABLE.row(Form::SliceRun).expect("a row");
    assert_eq!(run.cells.measures, [Measure::RunLen]);
    let array = TABLE.row(Form::ArrayConstant).expect("a row");
    assert_eq!(
        array.cells.subscript,
        [Subscript::Offset, Subscript::Injective, Subscript::Contiguous]
    );
    assert_eq!(array.cells.reference_origin, [ReferenceOrigin::Range]);
    let paged = TABLE.row(Form::Paged).expect("a row");
    assert_eq!(paged.cells.reference_origin, [ReferenceOrigin::Run]);
    assert_eq!(
        TABLE.prelude_modifiers.iter().find(|(name, _)| name == "Slots").map(|(_, m)| *m),
        Some(Modifiers {
            nocopy: true,
            nodrop: false
        })
    );
}

/// Types as a list of kinds, each named by its index.
struct Toy(Vec<Kind<usize>>);

impl Types for Toy {
    type Ty = usize;
    fn kind(&self, ty: usize) -> Option<Kind<usize>> {
        self.0.get(ty).cloned()
    }
}

const U8: usize = 0;
const I32: usize = 1;

fn toy(mut kinds: Vec<Kind<usize>>) -> Toy {
    let mut all = vec![
        Kind::Integer {
            bits: 8,
            signed: false,
        },
        Kind::Integer {
            bits: 32,
            signed: true,
        },
    ];
    all.append(&mut kinds);
    Toy(all)
}

fn declared(nocopy: bool, nodrop: bool) -> Declared {
    Declared {
        opaque: false,
        modifiers: Modifiers { nocopy, nodrop },
        host: None,
    }
}

fn prelude(form: PreludeStruct, arguments: Vec<usize>, capacity: Capacity) -> Kind<usize> {
    Kind::Prelude {
        form,
        arguments,
        capacity,
        entry: None,
    }
}

fn host(module: &str, name: &str) -> Kind<usize> {
    Kind::Struct {
        declared: Declared {
            opaque: true,
            modifiers: Modifiers {
                nocopy: true,
                nodrop: false,
            },
            host: Some((module.to_owned(), name.to_owned())),
        },
        fields: Vec::new(),
    }
}

/// [OWN-1, OP-16, EXEC-6] the capabilities, equality and release, read by
/// parts from the cells and the declarations' modifiers.
#[test]
fn capabilities_and_release_follow_the_cells() {
    let types = toy(vec![
        // 2: a struct of two copy fields; 3: the same declared nocopy.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![U8, I32],
        },
        Kind::Struct {
            declared: declared(true, false),
            fields: vec![U8],
        },
        // 4: a nodrop struct; 5: Array<4, 0>; 6: Slots<4, 0>.
        Kind::Struct {
            declared: declared(false, true),
            fields: Vec::new(),
        },
        prelude(PreludeStruct::Array, vec![4], Capacity::Constant(Some(0))),
        prelude(PreludeStruct::Slots, vec![2], Capacity::Constant(Some(3))),
        // 7: Shared<4>; 8: KeySet; 9: Entries over Option<u8>, 10.
        prelude(PreludeStruct::Shared, vec![4], Capacity::Runtime),
        prelude(PreludeStruct::KeySet, Vec::new(), Capacity::Runtime),
        Kind::Prelude {
            form: PreludeStruct::Entries,
            arguments: Vec::new(),
            capacity: Capacity::Runtime,
            entry: Some(10),
        },
        Kind::Enum {
            declared: declared(false, false),
            variants: 2,
            payloads: vec![U8],
        },
        // 11: Array<2, 3> of the copy struct; 12: a parameter bound
        // `drop`.
        prelude(PreludeStruct::Array, vec![2], Capacity::Constant(Some(3))),
        Kind::Parameter {
            copy: false,
            drop: true,
            equality: false,
        },
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.copy(2), Some(true));
    assert_eq!(resolver.equality(2), Some(true));
    assert_eq!(resolver.copy(3), Some(false));
    assert_eq!(resolver.equality(3), Some(false));
    assert_eq!(resolver.droppable(3), Some(true));
    assert_eq!(resolver.droppable(4), Some(false));
    assert_eq!(resolver.copy(11), Some(true));
    // A form of constant capacity zero lacks drop with its element, and
    // holds no element whose release works.
    assert_eq!(resolver.droppable(5), Some(false));
    assert_eq!(resolver.release_does_work(5), Some(false));
    // A Slots is declared nocopy, whatever its elements.
    assert_eq!(resolver.copy(6), Some(false));
    assert_eq!(resolver.release_does_work(6), Some(false));
    // A handle to a state that lacks drop lacks drop; it releases a handle.
    assert_eq!(resolver.droppable(7), Some(false));
    assert_eq!(resolver.release_does_work(7), Some(true));
    assert_eq!(resolver.release_does_work(8), Some(true));
    assert_eq!(resolver.release_does_work(9), Some(false));
    assert_eq!(resolver.droppable(9), Some(true));
    // A parameter's cells are read by its bound.
    assert_eq!(resolver.copy(12), Some(false));
    assert_eq!(resolver.droppable(12), Some(true));
    assert_eq!(resolver.equality(12), Some(false));
    assert_eq!(resolver.release_does_work(12), Some(true));
}

/// [OWN-1, SHARE-1] a handle's drop is its state's, and a state that holds a
/// handle to itself is met again by the walk and adds nothing: the walk ends
/// with the capability the other parts give.
#[test]
fn a_state_holding_its_own_handle_has_the_drop_its_other_parts_give() {
    let types = toy(vec![
        // 2: struct { next: 3; value: u8 }; 3: Shared<2>.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![3, U8],
        },
        prelude(PreludeStruct::Shared, vec![2], Capacity::Runtime),
        // 4: the same state with a nodrop struct, 6, beside its handle 5.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![5, 6],
        },
        prelude(PreludeStruct::Shared, vec![4], Capacity::Runtime),
        Kind::Struct {
            declared: declared(false, true),
            fields: Vec::new(),
        },
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.droppable(3), Some(true));
    assert_eq!(resolver.droppable(2), Some(true));
    assert_eq!(resolver.droppable(5), Some(false));
    assert_eq!(resolver.droppable(4), Some(false));
}

/// [TYPE-12] a type that contains itself has each property its other parts
/// give: a list through a cell has drop unless an element lacks it, and a
/// struct with an array of itself has copy and equality with its other field.
#[test]
fn a_type_met_again_among_its_parts_adds_no_condition() {
    let types = toy(vec![
        // 2: enum { Cons(value: u8, next: 3), Nil }; 3: Box<2>.
        Kind::Enum {
            declared: declared(false, false),
            variants: 2,
            payloads: vec![U8, 3],
        },
        prelude(PreludeStruct::Box, vec![2], Capacity::Runtime),
        // 4: the same list over a nodrop struct, 6, through its cell 5.
        Kind::Enum {
            declared: declared(false, false),
            variants: 2,
            payloads: vec![6, 5],
        },
        prelude(PreludeStruct::Box, vec![4], Capacity::Runtime),
        Kind::Struct {
            declared: declared(false, true),
            fields: Vec::new(),
        },
        // 7: struct { value: u8; inner: 8 }; 8: Array<7, 0>.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![U8, 8],
        },
        prelude(PreludeStruct::Array, vec![7], Capacity::Constant(Some(0))),
        // 9: the same struct beside a list's cell, 3; 10: Array<9, 0>.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![3, 10],
        },
        prelude(PreludeStruct::Array, vec![9], Capacity::Constant(Some(0))),
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.droppable(2), Some(true));
    assert_eq!(resolver.droppable(4), Some(false));
    assert_eq!(resolver.copy(7), Some(true));
    assert_eq!(resolver.equality(7), Some(true));
    assert_eq!(resolver.copy(9), Some(false));
    assert_eq!(resolver.equality(9), Some(false));
}

/// [CONST-2, TYPE-9] a const item over owned parts, and the places a
/// cell's content takes.
#[test]
fn placements_follow_the_cells() {
    let types = toy(vec![
        // 2: an enum with a u8 payload; 3: Box<u8>; 4: an enum with a Box
        // payload; 5: Array<u8> of runtime capacity; 6: Box<5>.
        Kind::Enum {
            declared: declared(false, false),
            variants: 2,
            payloads: vec![U8],
        },
        prelude(PreludeStruct::Box, vec![U8], Capacity::Runtime),
        Kind::Enum {
            declared: declared(false, false),
            variants: 1,
            payloads: vec![3],
        },
        prelude(PreludeStruct::Array, vec![U8], Capacity::Runtime),
        prelude(PreludeStruct::Box, vec![5], Capacity::Runtime),
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.const_item(2), Some(true));
    assert_eq!(resolver.const_item(4), Some(false));
    assert_eq!(resolver.refused_placement(6, Place::Value), Some(None));
    assert_eq!(
        resolver.refused_placement(5, Place::Value),
        Some(Some((5, Place::Value)))
    );
    assert_eq!(resolver.heap_storage(6), Some(true));
    assert_eq!(resolver.heap_storage(5), Some(true));
    assert_eq!(resolver.heap_storage(U8), Some(false));
}

/// [PRE-2, SHARE-2, OP-9] a host struct takes appendix B's row only when the
/// row names it; the guard walk reads its module's table.
#[test]
fn host_structs_take_appendix_b_by_name() {
    let types = toy(vec![
        host("time", "Clock"),
        host("snapshot", "Reserve"),
        host("process", "ExitStatus"),
        host("time", "CancelState"),
        host("snapshot", "CancelState"),
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    let form = |ty: usize| resolver.form(&types.kind(ty).expect("a kind"));
    assert_eq!(form(2), Form::HostHandle);
    assert_eq!(form(3), Form::FieldlessOpaque);
    assert_eq!(form(4), Form::HostHandle);
    assert_eq!(resolver.changes_by_itself(2), Some(true));
    assert_eq!(resolver.changes_by_itself(4), Some(false));
    assert_eq!(resolver.settles_once(2), Some(false));
    assert_eq!(resolver.settles_once(5), Some(true));
    assert_eq!(resolver.settles_once(6), Some(false));
    assert_eq!(resolver.settles_once(U8), Some(false));
    assert_eq!(resolver.layout_ceiling(2), Some((32, 16)));
    assert_eq!(resolver.first_filled_shared_access(2), Some(Some(2)));
    assert_eq!(resolver.first_filled_shared_access(3), Some(None));
}

/// [SHARE-2, OWN-15] a guard that reaches a place reaches the entries a
/// referent's index step selects, which are paths of the same root, and not
/// the state of a shared object, which is a root of its own.
#[test]
fn a_guard_reaches_entries_below_a_place_and_no_object_state() {
    let types = toy(vec![
        // 2: Clock; 3: struct { wall: 2 }; 4: Option-like enum over 3;
        // 5: Entries over 4; 6: Shared<3>.
        host("time", "Clock"),
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![2],
        },
        Kind::Enum {
            declared: declared(false, false),
            variants: 2,
            payloads: vec![3],
        },
        Kind::Prelude {
            form: PreludeStruct::Entries,
            arguments: Vec::new(),
            capacity: Capacity::Runtime,
            entry: Some(4),
        },
        prelude(PreludeStruct::Shared, vec![3], Capacity::Runtime),
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.first_changing_part(3), Some(Some(2)));
    assert_eq!(resolver.first_changing_part(5), Some(Some(2)));
    assert_eq!(resolver.first_changing_part(6), Some(None));
    // The entries are reached, not owned.
    assert_eq!(resolver.owned_parts(5), Some(vec![5]));
}

/// [OP-9] the sequence rule over fields and enum payloads, and repeated
/// elements followed by a window's words.
#[test]
fn layout_ceilings_follow_the_sequence_rule() {
    let types = toy(vec![
        // 2: struct { u8, i32 }; 3: Slots<2, 3>; 4: Ring<u8, 0>; 5: a
        // payloadless enum of three variants; 6: enum { A(u8) }.
        Kind::Struct {
            declared: declared(false, false),
            fields: vec![U8, I32],
        },
        prelude(PreludeStruct::Slots, vec![2], Capacity::Constant(Some(3))),
        prelude(PreludeStruct::Ring, vec![U8], Capacity::Constant(Some(0))),
        Kind::Enum {
            declared: declared(false, false),
            variants: 3,
            payloads: Vec::new(),
        },
        Kind::Enum {
            declared: declared(false, false),
            variants: 1,
            payloads: vec![U8],
        },
    ]);
    let resolver = Resolver {
        table: &TABLE,
        types: &types,
    };
    assert_eq!(resolver.layout_ceiling(2), Some((8, 4)));
    assert_eq!(resolver.layout_ceiling(3), Some((32, 8)));
    assert_eq!(resolver.layout_ceiling(4), Some((16, 8)));
    assert_eq!(resolver.layout_ceiling(5), Some((4, 4)));
    assert_eq!(resolver.layout_ceiling(6), Some((8, 4)));
}
