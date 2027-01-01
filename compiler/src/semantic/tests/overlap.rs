//! [PAR-1, PAR-2] the table lowering reads, formed from what a checker permits and handed in here
//! directly: how a loop splits by the writes that two iterations may make to one cell, which
//! storage two statements of a run keep in order, and the statement forms and loops the checker
//! itself never permits.

use super::super::model::{CheckedFunction, CheckedStatement};
use super::super::overlap::recognize::{call_projection, nested_bodies, statement_value};
use super::super::overlap::storage::{
    CallStorageEffects, CalleeBoundary, EndKind, EndsApart, PairSide, StoragePlace,
    statement_storage, storage_pairs,
};
use super::super::overlap::{
    IndexedFamilyKind, LoopActualization, Permitted, PermittedLoop, ProgramOverlap, SharedWrite,
    Site, Split,
};
use super::super::places::PlaceMap;
use super::with_semantics;
use crate::{CheckedProgram, NodePath, SemanticOutcome};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

fn with_program<R>(items: &str, read: impl FnOnce(&CheckedProgram) -> R) -> R {
    with_semantics(
        format!("{items}{MAIN}").as_bytes(),
        |outcome| match outcome {
            SemanticOutcome::Complete(program) => read(&program),
            other => panic!("the program is accepted: {other:?}\n{items}"),
        },
    )
}

fn named<'p>(program: &'p CheckedProgram, name: &str) -> &'p CheckedFunction {
    program
        .data
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| panic!("{name} is checked"))
}

/// The table where only `function` has a permission, `permitted`.
fn table(
    program: &CheckedProgram,
    function: &CheckedFunction,
    permitted: Permitted,
) -> ProgramOverlap {
    let mut each = vec![Permitted::default(); program.data.functions.len()];
    each[function.id.0 as usize] = permitted;
    ProgramOverlap::of(&program.data.functions, &program.data.boundaries, each)
}

/// Every `set`, and every reference argument of every other call, of
/// `statements`, at any depth, in source order.
fn writes(
    statements: &[CheckedStatement],
    boundaries: &[CalleeBoundary],
    found: &mut Vec<SharedWrite>,
) {
    for statement in statements {
        if let CheckedStatement::Set { node_path, .. } = statement {
            found.push(SharedWrite {
                node: node_path.clone(),
                argument: None,
            });
        } else if let Some(call) = statement_value(statement).and_then(call_projection) {
            let modes = &boundaries[call.target.0 as usize].parameter_modes;
            found.extend(
                (0..modes.len())
                    .filter(|position| modes[*position].is_reference())
                    .map(|position| SharedWrite {
                        node: call.call.clone(),
                        argument: Some(position),
                    }),
            );
        }
        for nested in nested_bodies(statement) {
            writes(nested, boundaries, found);
        }
    }
}

/// How the one counted loop of `split` splits where the writes at the places
/// `shared` of its body's are of cells two iterations may share.
fn split(items: &str, shared: &[usize], outlives: bool) -> Split {
    with_program(items, |program| {
        let function = named(program, "split");
        let body = function.body.as_deref().expect("split has a body");
        let (statement, inside) = body
            .iter()
            .find_map(|statement| match statement {
                CheckedStatement::CountedRange {
                    node_path, body, ..
                } => Some((node_path, body)),
                _ => None,
            })
            .expect("split has a counted loop");
        let mut written = Vec::new();
        writes(inside, &program.data.boundaries, &mut written);
        let permitted = Permitted {
            loops: vec![PermittedLoop {
                statement: statement.clone(),
                shared: shared.iter().map(|write| written[*write].clone()).collect(),
                outlives,
                entered: Vec::new(),
                added: Vec::new(),
            }],
            ..Permitted::default()
        };
        table(program, function, permitted).functions[function.id.0 as usize].loops[0]
            .split
            .clone()
    })
}

/// The split in one line: the scalar's operation or `map`, then each family
/// by its fields and what combines it, with how many calls update it.
fn shown(split: &Split) -> String {
    let (actualization, indexed) = match split {
        Split::Nothing => return "nothing".to_owned(),
        Split::Undescribed => return "undescribed".to_owned(),
        Split::Described {
            actualization,
            indexed,
        } => (actualization, indexed),
    };
    let mut shown = match actualization {
        LoopActualization::IndependentMap => "map".to_owned(),
        LoopActualization::Reduction { combine, .. } => combine.spelling().to_owned(),
    };
    for family in indexed {
        let kind = match &family.kind {
            IndexedFamilyKind::Reduce { op } => op.spelling().to_owned(),
            IndexedFamilyKind::Mark { .. } => "mark".to_owned(),
        };
        shown.push_str(&format!("; {:?} {kind}", family.fields));
        if !family.calls.is_empty() {
            shown.push_str(&format!(" by {} call", family.calls.len()));
        }
    }
    shown
}

/// A function `split` whose loop runs `body` with `at` below the number of the
/// elements of `cells`, where the body names it, and else below the eight of
/// `hist`.
fn looped(body: &str) -> String {
    let of_cells = body.contains("cells^");
    let body = body
        .lines()
        .map(|line| format!("      {line}\n"))
        .collect::<String>();
    let (parameter, row, bound) = if of_cells {
        (
            ", cells: &Box<Array<Cell>>",
            ", writes(cells)",
            "cells^.inner.len",
        )
    } else {
        ("", "", "8_u64")
    };
    format!(
        "struct Cell {{\n  x: u64;\n  y: u64;\n}}\n\nfn add(cells: &Array<u64, 8>, at: u64) -> result: unit writes(cells) contract {{\n  requires at < 8_u64;\n}} {{\n  set cells^[at] = cells^[at] +wrap 1_u64;\n  return unit;\n}}\n\nfn forward(counts: &Array<u64, 8>, at: u64) -> result: unit writes(counts) contract {{\n  requires at < 8_u64;\n}} {{\n  add(cells: counts, at: at);\n  return unit;\n}}\n\nfn bump(cells: &Array<u64, 8>, sum: &u64, at: u64) -> result: unit writes(cells), writes(sum) contract {{\n  requires at < 8_u64;\n}} {{\n  set cells^[at] = cells^[at] +wrap 1_u64;\n  set sum^ = sum^ +wrap 1_u64;\n  return unit;\n}}\n\nfn tally(cells: &Array<u64, 8>, run: &[u64], at: u64) -> result: unit writes(cells), writes(run) contract {{\n  requires at < 8_u64;\n}} {{\n  set cells^[at] = cells^[at] +wrap 1_u64;\n  let count = run^.len;\n  for (i in 0_u64..count) {{\n    set run^[i] = run^[i] +wrap 1_u64;\n  }}\n  return unit;\n}}\n\nfn first(counts: &Array<u64, 8>) -> result: u64 reads(counts) {{\n  return counts^[0_u64];\n}}\n\nfn split(a: &[u64]{parameter}) -> result: u64 reads(a){row} {{\n  let count = a^.len;\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n  let spare = array_filled::<u64, 8>(value: 0_u64);\n  let one = Cell(x: 0_u64, y: 0_u64);\n  let total = 0_u64;\n  let other = 0_u64;\n  for (k in 0_u64..count) {{\n    let at = a^[k];\n    if at < {bound} {{\n{body}    }}\n  }}\n  return total +wrap other;\n}}\n"
    )
}

/// Each shape a split has.
#[test]
fn a_loop_splits_by_the_cells_its_iterations_share() {
    let cases: [(&str, &[usize], &str); 12] = [
        ("set hist[at] = k;", &[], "map"),
        ("set total = total +wrap at;", &[0], "+wrap"),
        (
            "set hist[at] = hist[at] +wrap 1_u64;",
            &[0],
            "map; [] +wrap",
        ),
        ("set hist[at] = hist[at] +wrap 1_u64;", &[], "map"),
        // A private block stands for the whole array, so its other field is
        // private too, though no two iterations write one `y`.
        (
            "set cells^.inner[at].x = cells^.inner[at].x +wrap 1_u64;\nset cells^.inner[at].y = cells^.inner[at].y *wrap 3_u64;",
            &[0],
            "map; [0] +wrap; [1] *wrap",
        ),
        ("set hist[at] = 1_u64;", &[0], "map; [] mark"),
        (
            "let old = hist[at];\nset hist[at] = 1_u64 +wrap old;",
            &[0],
            "map; [] +wrap",
        ),
        (
            "let next = hist[at] +wrap 1_u64;\nset hist[at] = next;",
            &[0],
            "map; [] +wrap",
        ),
        (
            "add(cells: &hist, at: at);",
            &[0],
            "map; [] +wrap by 1 call",
        ),
        (
            "forward(counts: &hist, at: at);",
            &[0],
            "map; [] +wrap by 1 call",
        ),
        // The second argument is of a cell no other iteration writes.
        (
            "bump(cells: &hist, sum: &total, at: at);",
            &[0],
            "map; [] +wrap by 1 call",
        ),
        (
            "set total = total +wrap at;\nset hist[at] = imax(hist[at], k);",
            &[0, 1],
            "+wrap; [] imax",
        ),
    ];
    for (body, shared, expected) in cases {
        assert_eq!(
            shown(&split(&looped(body), shared, true)),
            expected,
            "{body}"
        );
    }
    let own = "let own = at;\nset own = k;";
    assert_eq!(shown(&split(&looped(own), &[], false)), "nothing");
}

/// A loop may be permitted, and hold no update a split recombines: its
/// iterations share a cell in another form, or the body uses the array of one
/// for something a private block does not hold.
#[test]
fn a_loop_with_an_update_no_split_recombines_is_undescribed() {
    let cases: [(&str, &str, &[usize]); 15] = [
        (
            "two scalars",
            "set total = total +wrap at;\nset other = other +wrap at;",
            &[0, 1],
        ),
        (
            "two operations of one scalar",
            "set total = total +wrap at;\nset total = total *wrap at;",
            &[0, 1],
        ),
        ("a scalar that is only written", "set total = k;", &[0]),
        (
            "a field of a binding",
            "set one.x = one.x +wrap 1_u64;",
            &[0],
        ),
        ("a cell that is only written", "set hist[at] = k;", &[0]),
        (
            "two operations of one cell",
            "set hist[at] = hist[at] +wrap 1_u64;\nset hist[at] = hist[at] *wrap 3_u64;",
            &[0],
        ),
        (
            "two marks",
            "set hist[at] = 1_u64;\nset hist[at] = 2_u64;",
            &[0],
        ),
        (
            "another field of the record read",
            "let beside = cells^.inner[at].y;\nset cells^.inner[at].x = cells^.inner[at].x +wrap beside;",
            &[0],
        ),
        (
            "another cell read",
            "set hist[at] = hist[at] +wrap hist[0_u64];",
            &[0],
        ),
        (
            "the array read by a call",
            "let begins = first(counts: &hist);\nset hist[at] = hist[at] +wrap 1_u64;",
            &[1],
        ),
        (
            "a copied value used twice",
            "let old = hist[at];\nset hist[at] = old +wrap 1_u64;\nset total = total +wrap old;",
            &[0, 1],
        ),
        (
            "a subscript changed after the copy",
            "let moved = at;\nlet old = hist[moved];\nset moved = 0_u64;\nset hist[moved] = old +wrap 1_u64;",
            &[1],
        ),
        (
            "a scalar updated through one argument of a call beside an array",
            "bump(cells: &hist, sum: &total, at: at);",
            &[0, 1],
        ),
        (
            "a run updated through one argument of a call beside an array",
            "tally(cells: &hist, run: &spare[0_u64..4_u64], at: at);",
            &[0, 1],
        ),
        (
            "a write the body does not hold beside one it does",
            "set hist[at] = hist[at] +wrap 1_u64;\nlet begins = first(counts: &hist);",
            &[0, 1],
        ),
    ];
    for (why, body, shared) in cases {
        assert_eq!(
            shown(&split(&looped(body), shared, true)),
            "undescribed",
            "{why}"
        );
    }
}

/// [PAR-1, PAR-4] a certificate may keep two iterations apart by their
/// branches alone, so that no write is shared and yet one iteration uses a
/// scalar from before the loop in a form a split does not keep: the private
/// value of a reduction is not the scalar's in order, and a leaf's copy of a
/// binding ends with it.
#[test]
fn a_scalar_one_iteration_uses_in_another_form_is_undescribed() {
    let cases = [
        (
            "its value is stored after the update",
            "if at == 3_u64 {\n  set total = total +wrap 1_u64;\n  set hist[at] = total;\n}",
        ),
        (
            "its value is stored before the update",
            "if at == 3_u64 {\n  set hist[at] = total;\n  set total = total +wrap 1_u64;\n}",
        ),
        (
            "its value is tested",
            "if at == 3_u64 {\n  set total = total +wrap 1_u64;\n  if total < 9_u64 {\n    set hist[at] = k;\n  }\n}",
        ),
        (
            "its value is read through a reference",
            "if at == 3_u64 {\n  let seen = &total;\n  set hist[at] = seen^;\n  set total = total +wrap 1_u64;\n}",
        ),
        (
            "it is written through a reference too",
            "if at == 3_u64 {\n  set total = total +wrap 1_u64;\n  let seen = &total;\n  set seen^ = k;\n}",
        ),
        (
            "a field of a binding is written",
            "if at == 3_u64 {\n  set one.x = k;\n}",
        ),
    ];
    let found = cases.map(|(why, body)| (why, shown(&split(&looped(body), &[], true))));
    assert_eq!(found, cases.map(|(why, _)| (why, "undescribed".to_owned())));
    let named =
        looped("if at == 3_u64 {\n  set total = total +wrap 1_u64;\n  set hist[at] = seen^;\n}");
    let before = "  for (k in 0_u64..count) {";
    assert_eq!(named.matches(before).count(), 1);
    let named = named.replace(before, &format!("  let seen = &total;\n{before}"));
    assert_eq!(
        shown(&split(&named, &[], true)),
        "undescribed",
        "its value is read through a reference from before the loop"
    );
}

/// One answer for every two ends.
struct Always(bool);

impl EndsApart for Always {
    fn apart(&self, _: PairSide, _: &StoragePlace, _: &StoragePlace) -> bool {
        self.0
    }
}

fn storage(
    function: &CheckedFunction,
    boundaries: &[CalleeBoundary],
    statement: &CheckedStatement,
) -> CallStorageEffects {
    statement_storage(&PlaceMap::for_function(function), boundaries, statement)
}

/// The table where the statements of the body of `name` from `first` on, but
/// its last, are one run, any two known ends of which are apart or not, as
/// `apart` says.
pub(crate) fn as_one_run(
    program: &CheckedProgram,
    name: &str,
    first: usize,
    apart: bool,
) -> ProgramOverlap {
    let function = named(program, name);
    let body = function.body.as_deref().expect("the function has a body");
    let members = &body[first..body.len() - 1];
    let boundaries = &program.data.boundaries;
    let sites = members
        .iter()
        .map(|member| Site::of(member, boundaries))
        .collect::<Vec<_>>();
    let effects = members
        .iter()
        .map(|member| storage(function, boundaries, member))
        .collect::<Vec<_>>();
    let permitted = Permitted {
        runs: vec![
            members
                .iter()
                .map(|member| member.statement_path().clone())
                .collect(),
        ],
        storage: storage_pairs(&sites, |first, second| {
            effects[first].conflict(&Always(apart), &effects[second])
        }),
        ..Permitted::default()
    };
    table(program, function, permitted)
}

const OWNERS: &str = "struct Pair {\n  first: Box<u64>;\n  second: Box<u64>;\n}\n\nfn ignore(value: &u64) -> result: unit pure {\n  return unit;\n}\n\nfn consume(value: Box<u64>) -> result: unit pure {\n  return unit;\n}\n\nfn finish(seed: u64) -> result: u64 pure {\n  return seed;\n}\n";

/// [WIN-3, STOR-3] each kind of end a statement has, by what it borrows and
/// what it releases.
#[test]
fn a_statement_gives_each_kind_of_storage_end() {
    use EndKind::{Argument, Displaced, EnteredMap, Formation, MovedOwner, OwnerSlot, Unknown};
    let mapped = "fn put(slot: &Option<u8>) -> result: unit writes(slot) {\n  set slot^ = Some<u8>(value: 1_u8);\n  return unit;\n}\n\nfn entered(m: &ConcurrentHashMap<u8>, name: &Array<u8, 2>) -> result: unit reads(name), writes(m) {\n  put(slot: &m^[&name^[0_u64..1_u64]]);\n  return unit;\n}\n";
    let one = |parameters: &str, row: &str, statement: &str| {
        format!(
            "{OWNERS}\nfn one({parameters}) -> result: unit {row} {{\n  {statement}\n  return unit;\n}}\n"
        )
    };
    let cases: [(String, &str, &[EndKind], &[EndKind]); 6] = [
        (
            one(
                "value: &Pair",
                "pure",
                "ignore(value: &value^.first.inner);",
            ),
            "one",
            &[Argument(0), Formation, OwnerSlot(0)],
            &[],
        ),
        (
            one("pair: Pair", "pure", "consume(value: move pair.first);"),
            "one",
            &[],
            &[Argument(0), MovedOwner],
        ),
        (
            one(
                "value: &Pair, fresh: Box<u64>",
                "writes(value)",
                "set value^.first = move fresh;",
            ),
            "one",
            &[],
            &[Displaced],
        ),
        (
            one("seed: u64", "pure", "let kept = seed;"),
            "one",
            &[],
            &[],
        ),
        (
            one(
                "pair: Pair",
                "pure",
                "let Pair(first: kept, ..) = move pair;",
            ),
            "one",
            &[Unknown],
            &[Unknown],
        ),
        (
            mapped.to_owned(),
            "entered",
            &[Argument(0), Formation, Formation],
            &[EnteredMap],
        ),
    ];
    for (source, name, borrowed, released) in cases {
        with_program(&source, |program| {
            let function = named(program, name);
            let effects = storage(
                function,
                &program.data.boundaries,
                &function.body.as_deref().expect("a body")[0],
            );
            let kinds = |places: &[StoragePlace]| {
                places
                    .iter()
                    .map(|place| place.end.kind)
                    .collect::<Vec<_>>()
            };
            assert_eq!(kinds(&effects.borrowed), borrowed, "borrowed by\n{source}");
            assert_eq!(kinds(&effects.released), released, "released by\n{source}");
        });
    }
}

/// `pair` with `between` as the statement between its two calls, the first of
/// which is passed a reference into `owner` that its row does not read.
fn between(statement: &str) -> String {
    format!(
        "{OWNERS}\nfn pair(owner: Pair, seed: u64) -> result: u64 pure {{\n  let count = 0_u64;\n  ignore(value: &owner.first.inner);\n  {statement}\n  let last = finish(seed: seed);\n  return last;\n}}\n"
    )
}

/// A destructuring `let` that takes the owner apart: the checker itself never has it in a run.
pub(crate) const TAKEN_BETWEEN: &str = "let Pair(first: kept, ..) = move owner;";

/// The source of [`between`] with a `main`.
pub(crate) fn pair_with(statement: &str) -> String {
    format!("{}{MAIN}", between(statement))
}

/// [PAR-1] a run may hold a statement form whose ends nothing describes. It
/// keeps every call before it in order, whatever else is known to be apart,
/// as it may release what the call borrows without an access of it.
#[test]
fn a_statement_form_with_no_described_ends_conflicts_with_every_call_before_it() {
    for (form, described) in [
        ("let beside = seed;", true),
        (TAKEN_BETWEEN, false),
        ("for (i in 0_u64..4_u64) {\n    set count = i;\n  }", false),
        ("loop {\n    break;\n  }", false),
        (
            "if seed < 4_u64 {\n    set count = 1_u64;\n  } else {\n    set count = 2_u64;\n  }",
            false,
        ),
    ] {
        with_program(&between(form), |program| {
            let id = named(program, "pair").id;
            for apart in [true, false] {
                let table = as_one_run(program, "pair", 1, apart);
                let function = table.function(id).expect("the table has the function");
                assert_eq!(function.runs.len(), 1, "{form}");
                assert_eq!(
                    function.runs[0].len(),
                    3,
                    "each statement has a site: {form}"
                );
                let [with_form, with_call] = function.storage.as_slice() else {
                    panic!(
                        "the first call has a boundary with each later statement: {:?}",
                        function.storage
                    );
                };
                assert_eq!(with_form.conflict.is_none(), described, "{form}");
                assert_eq!(
                    with_call.conflict, None,
                    "`finish` borrows and releases nothing: {form}"
                );
            }
        });
    }
}

/// [PAR-1] a member that names no statement of the body ends its run there:
/// passed over, the statements beside it would be handed out together with
/// nothing said of it.
#[test]
fn a_run_ends_at_a_member_that_names_no_statement() {
    with_program(&between("let beside = seed;"), |program| {
        let function = named(program, "pair");
        let body = function.body.as_deref().expect("a body");
        let node = |statement: usize| body[statement].statement_path().clone();
        let missing = NodePath {
            components: vec![u32::MAX],
        };
        for (run, expected) in [
            (
                vec![node(0), node(1), missing.clone(), node(2), node(3)],
                vec![2, 2],
            ),
            (
                vec![node(0), node(1), node(2), missing.clone(), node(3)],
                vec![3],
            ),
            (vec![node(1), missing.clone(), node(3)], vec![]),
        ] {
            let table = table(
                program,
                function,
                Permitted {
                    runs: vec![run],
                    ..Permitted::default()
                },
            );
            let runs = &table.function(function.id).expect("the function").runs;
            assert_eq!(runs.iter().map(Vec::len).collect::<Vec<_>>(), expected);
        }
    });
}
