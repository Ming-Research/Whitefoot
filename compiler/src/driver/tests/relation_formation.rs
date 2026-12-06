//! [REL-1] the relation formation of `semantic::kernel::relation`, through
//! the active checker's environment at each of the five sites, and against
//! the active checker's own formation over the conformance corpus.
//!
//! The active checker stays the acceptance path: these tests read only what
//! a recording of each site saw, and never the verdict.

use std::path::{Path, PathBuf};

use super::{CompilerLimits, check};
use crate::SourceInput;
use crate::semantic::kernel::relation::recording::{FormationRecord, OldOutcome, Recording, Site};
use crate::semantic::kernel::relation::{
    Atom, CompareOp, DomainSide, FormationFailure, Formed, Read, Refusal, Relation, Root, Step,
    Version,
};

/// Every relation the active checker reached in `source`, as both
/// formations formed it.
fn records(source: &str) -> Vec<FormationRecord> {
    let recording = Recording::start();
    let _ = check(
        &[SourceInput::new("relations.wf", source.as_bytes())],
        CompilerLimits::default(),
    );
    recording.finish()
}

/// The new formation of the relation whose source spelling is `spelling`.
fn formed<'a>(
    records: &'a [FormationRecord],
    spelling: &str,
) -> &'a Result<Formed<Read>, FormationFailure> {
    &records
        .iter()
        .find(|record| record.spelling.contains(spelling))
        .unwrap_or_else(|| {
            panic!(
                "no relation `{spelling}` was reached; reached: {:?}",
                records
                    .iter()
                    .map(|record| &record.spelling)
                    .collect::<Vec<_>>()
            )
        })
        .new
}

fn plain(formed: &Result<Formed<Read>, FormationFailure>) -> &Relation<Read> {
    match formed {
        Ok(Formed::Plain(relation)) => relation,
        other => panic!("not a plain relation: {other:?}"),
    }
}

fn conclusions(formed: &Result<Formed<Read>, FormationFailure>) -> &[Relation<Read>] {
    match formed {
        Ok(Formed::Forall(clause)) => &clause.conclusions,
        other => panic!("not a range clause: {other:?}"),
    }
}

fn refusal(formed: &Result<Formed<Read>, FormationFailure>) -> Refusal {
    match formed {
        Err(FormationFailure::Refused { reason, .. }) => *reason,
        other => panic!("not refused: {other:?}"),
    }
}

/// The reads of a relation, in order.
fn reads(relation: &Relation<Read>) -> Vec<&Read> {
    match relation {
        Relation::Atom(Atom::Compare(atom)) => atom.terms().iter().map(|(read, _)| read).collect(),
        Relation::Atom(Atom::Domain(atom)) => atom
            .operands
            .iter()
            .flat_map(|operand| operand.terms.iter().map(|(read, _)| read))
            .collect(),
        Relation::Not(inner) => reads(inner),
        Relation::And(parts) | Relation::Or(parts) => parts.iter().flat_map(reads).collect(),
        Relation::True | Relation::False => Vec::new(),
    }
}

/// `relation` with every read at one version and one domain side, so two
/// sites' formations compare by shape.
fn at_one_version(relation: &Relation<Read>) -> Relation<Read> {
    relation
        .map_keys(&mut |read: &Read| crate::semantic::kernel::relation::Linear {
            terms: vec![(
                Read {
                    version: Version::AtPoint,
                    domain: DomainSide::ProvedBefore,
                    ..read.clone()
                },
                1,
            )],
            constant: 0,
        })
        .expect("fits")
}

const SITES: &str = r#"
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

struct Span {
  a: u64;
  b: u64;
  c: u64;
  invariant ordered(s): s.a + s.b <= s.c;
}

fn total(s: Span) -> r: u64 pure contract {
  requires s.a + s.b <= s.c;
  ensures s.a + s.b <= s.c;
} {
  invariant still: s.a + s.b <= s.c;
  for (
    at in 0_u64..1_u64,
    invariant held: s.a + s.b <= s.c
  ) {
  }
  return s.c;
}

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
"#;

/// [REL-1] one relation written at each of the five sites forms one
/// relation: the sites differ only in the version each read takes, and a
/// type invariant's binder is the one parameter of the requirement it is
/// judged as.
#[test]
fn one_relation_forms_alike_at_every_site() {
    let records = records(SITES);
    let first = records
        .iter()
        .find(|record| record.spelling.contains("s.a + s.b <= s.c"))
        .expect("the relation is reached");
    let mut seen = Vec::new();
    for record in &records {
        if !record.spelling.contains("s.a + s.b <= s.c") {
            continue;
        }
        seen.push(record.site);
        let relation = plain(&record.new);
        let Relation::Atom(Atom::Compare(atom)) = relation else {
            panic!("{:?}: not one comparison: {relation:?}", record.site);
        };
        assert_eq!(atom.op(), CompareOp::Le);
        assert_eq!(atom.terms().len(), 3);
        assert!(
            atom.terms()
                .iter()
                .all(|(read, _)| read.root == Root::Parameter(0)),
            "{:?}: every read is of the one parameter: {atom:?}",
            record.site
        );
        assert_eq!(
            at_one_version(relation),
            at_one_version(plain(&first.new)),
            "{:?} and {:?} form one relation",
            record.site,
            first.site
        );
    }
    for site in [
        Site::TypeInvariant,
        Site::Requires,
        Site::Ensures,
        Site::HeaderInvariant,
        Site::LocalInvariant,
    ] {
        assert!(seen.contains(&site), "the relation is formed at {site:?}: {seen:?}");
    }
    let versions = |site| {
        records
            .iter()
            .filter(|record| record.site == site && record.spelling.contains("s.a + s.b"))
            .flat_map(|record| reads(plain(&record.new)).into_iter().map(|read| read.version))
            .collect::<Vec<_>>()
    };
    assert!(versions(Site::Requires).iter().all(|version| *version == Version::Entry));
    assert!(versions(Site::HeaderInvariant).iter().all(|version| *version == Version::AtPoint));
}

/// A program declaring `items` before `main`.
fn program(items: &str) -> String {
    format!(
        "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\n{items}\nfn main() -> status: ExitStatus pure {{\n  return exit_status(code: 0_u8);\n}}\n"
    )
}

/// The new formation of the relation `spelling` in a program of `items`.
/// A program holds at most one relation the active checker refuses, since
/// its refusal ends the check.
fn formed_in(items: &str, spelling: &str) -> (OldOutcome, Result<Formed<Read>, FormationFailure>) {
    let records = records(&program(items));
    let record = records
        .iter()
        .find(|record| record.spelling.contains(spelling))
        .unwrap_or_else(|| panic!("no relation `{spelling}` was reached in:\n{items}"));
    (record.old.clone(), record.new.clone())
}

/// [REL-1] shapes the active checker refuses at one site form at every
/// site whose environment binds their names: two entry lengths on one side
/// (refused by FN-9 today), a three-term type invariant (TYPE-11), a domain
/// atom in a postcondition (FN-9).
#[test]
fn shapes_one_site_refuses_form_where_their_names_bind() {
    let (_, three) = formed_in(
        "struct Three {\n  a: u64;\n  b: u64;\n  c: u64;\n  invariant sum(t): t.a + t.b + t.c <= 10_u64;\n}\n",
        "t.a + t.b + t.c <= 10_u64",
    );
    assert_eq!(reads(plain(&three)).len(), 3);
    let (old, append) = formed_in(
        "fn append(d: &Slots<u8, 8>, s: &Slots<u8, 8>) -> r: unit writes(d), writes(s) contract {\n  ensures d^.len == entry(d)^.len + entry(s)^.len;\n} {\n  return unit;\n}\n",
        "d^.len == entry(d)^.len + entry(s)^.len",
    );
    assert!(matches!(old, OldOutcome::Refused(_)), "the active checker refuses it: {old:?}");
    let versions = reads(plain(&append))
        .into_iter()
        .map(|read| (read.root.clone(), read.version))
        .collect::<Vec<_>>();
    assert_eq!(
        versions,
        [
            (Root::Parameter(0), Version::Entry),
            (Root::Parameter(0), Version::Exit),
            (Root::Parameter(1), Version::Entry),
        ]
    );
    let (_, defined) = formed_in(
        "fn sum(x: u64, y: u64) -> r: unit pure contract {\n  ensures x +defined y;\n} {\n  return unit;\n}\n",
        "x +defined y",
    );
    let Relation::Atom(Atom::Domain(defined)) = plain(&defined) else {
        panic!("a domain query forms a domain atom in a postcondition: {defined:?}");
    };
    assert_eq!(defined.row.0, "+defined");
    assert_eq!(defined.operands.len(), 2);
}

/// [REL-1] a domain atom keeps its row, its type arguments and its operand
/// order.
#[test]
fn a_domain_atom_keeps_its_row_type_arguments_and_operand_order() {
    let records = records(&program(
        "fn narrow(a: u32, b: u64) -> r: unit pure contract {\n  requires cvt.defined::<u32, u8>(a);\n  requires cvt.defined::<u64, u8>(b);\n  requires a +defined 1_u32;\n  requires 1_u32 +defined a;\n} {\n  return unit;\n}\n",
    ));
    let domain = |spelling| match plain(formed(&records, spelling)) {
        Relation::Atom(Atom::Domain(atom)) => atom.clone(),
        other => panic!("`{spelling}` is not a domain atom: {other:?}"),
    };
    let narrow_u32 = domain("cvt.defined::<u32, u8>(a)");
    let narrow_u64 = domain("cvt.defined::<u64, u8>(b)");
    assert_eq!(narrow_u32.row, narrow_u64.row);
    assert_ne!(narrow_u32.type_args, narrow_u64.type_args);
    let forward = domain("a +defined 1_u32");
    let backward = domain("1_u32 +defined a");
    assert_eq!(forward.row, backward.row);
    assert_ne!(forward.operands, backward.operands, "operand order is kept");
}

/// [REL-1] a form whose name or version the environment does not bind is
/// refused as not in the environment, and a product of two non-constant
/// factors as not affine, each in a requirement.
#[test]
fn a_form_the_environment_lacks_or_a_product_is_refused_with_its_reason() {
    for (items, spelling, reason) in [
        (
            "fn early(d: &Slots<u8, 8>) -> r: unit reads(d) contract {\n  requires entry(d)^.len == 0_u64;\n} {\n  return unit;\n}\n",
            "entry(d)^.len == 0_u64",
            Refusal::Unbound,
        ),
        (
            "fn early(d: &Slots<u8, 8>) -> r: unit reads(d) contract {\n  requires d^[0_u64] unchanged;\n} {\n  return unit;\n}\n",
            "d^[0_u64] unchanged",
            Refusal::Unbound,
        ),
        (
            "fn square(x: u64, y: u64) -> r: unit pure contract {\n  requires x * y <= x;\n} {\n  return unit;\n}\n",
            "x * y <= x",
            Refusal::NonAffine,
        ),
    ] {
        let (_, formed) = formed_in(items, spelling);
        assert_eq!(refusal(&formed), reason, "`{spelling}`");
    }
}

const PAIRS: &str = "struct Pair {\n  x: u64;\n  y: u64;\n}\n";

const SHAPES: &str = "enum Shape {\n  Dot();\n  Line(length: u64);\n  Rect(width: u64, height: u64);\n}\n";

/// [RANGE-1] value equality in a range conclusion is one conclusion per
/// integer part and per tag pair; a payload part reads through its variant's
/// payload step, so no conclusion needs two variants of one element. Its
/// reads hold where defined. Disequality of two aggregates is no range
/// relation. At a generic function's symbolic instance a type parameter's
/// value is one integer.
#[test]
fn value_equality_forms_one_conclusion_per_part() {
    let (_, pairs) = formed_in(
        &format!("{PAIRS}\nfn keep(d: &Slots<Pair, 4>) -> r: unit writes(d) contract {{\n  ensures forall same(k in 0_u64..d^.len): d^[k] == entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall same(k in 0_u64..d^.len)",
    );
    let pairs = conclusions(&pairs);
    assert_eq!(pairs.len(), 2, "one conclusion per field: {pairs:?}");
    assert!(
        pairs
            .iter()
            .flat_map(reads)
            .all(|read| read.domain == DomainSide::HoldsWhereDefined)
    );
    let (_, shapes) = formed_in(
        &format!("{SHAPES}\nfn keep(d: &Slots<Shape, 4>) -> r: unit writes(d) contract {{\n  ensures forall kept(k in 0_u64..d^.len): d^[k] == entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall kept(k in 0_u64..d^.len)",
    );
    let shapes = conclusions(&shapes);
    // The tags, Line.length, Rect.width and Rect.height.
    assert_eq!(shapes.len(), 4, "{shapes:?}");
    for conclusion in shapes {
        let variants = reads(conclusion)
            .into_iter()
            .flat_map(|read| read.steps.iter())
            .filter_map(|step| match step {
                Step::Payload { variant, .. } => Some(*variant),
                _ => None,
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert!(variants.len() <= 1, "one variant per conclusion: {conclusion:?}");
    }
    let (_, unequal) = formed_in(
        &format!("{PAIRS}\nfn keep(d: &Slots<Pair, 4>) -> r: unit writes(d) contract {{\n  ensures forall other(k in 0_u64..d^.len): d^[k] != entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall other(k in 0_u64..d^.len)",
    );
    assert_eq!(refusal(&unequal), Refusal::NoSiteAdmits);
    let records = records(&program(
        "fn keep_any<T: copy>(d: &Slots<T, 4>, value: T) -> r: unit reads(d) contract {\n  requires forall live(k in 0_u64..d^.len): d^[k] == value;\n} {\n  return unit;\n}\n",
    ));
    let symbolic = records
        .iter()
        .filter(|record| record.spelling.contains("forall live(k in 0_u64..d^.len)"))
        .filter_map(|record| record.new.as_ref().ok())
        .collect::<Vec<_>>();
    assert!(
        symbolic.iter().any(|formed| matches!(
            formed,
            Formed::Forall(clause) if clause.conclusions.len() == 1
                && matches!(clause.conclusions[0], Relation::Atom(Atom::Compare(_)))
        )),
        "the symbolic instance compares one integer with another: {symbolic:?}"
    );
}

/// The conformance cases, each a single file or a module program's
/// directory, with any relation written in them.
fn relation_cases() -> Vec<PathBuf> {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&cases).expect("the cases directory reads") {
        let path = entry.expect("a case entry reads").path();
        if writes_a_relation(&path) {
            found.push(path);
        }
    }
    found.sort();
    found
}

/// A case none of whose records says `requires`, `ensures` or `invariant`
/// has no relation node, so leaving it out loses no record.
fn writes_a_relation(path: &Path) -> bool {
    let relation = |text: &[u8]| {
        [&b"requires"[..], b"ensures", b"invariant"]
            .iter()
            .any(|word| text.windows(word.len()).any(|window| window == *word))
    };
    if path.is_dir() {
        return std::fs::read_dir(path)
            .into_iter()
            .flatten()
            .flatten()
            .any(|entry| writes_a_relation(&entry.path()));
    }
    path.extension().is_some_and(|extension| extension == "wf" || extension == "wfm")
        && std::fs::read(path).is_ok_and(|text| relation(&text))
}

/// Every relation the active checker reaches in one case.
fn case_records(path: &Path) -> Vec<FormationRecord> {
    let limits = CompilerLimits::default();
    let recording = Recording::start();
    if path.is_dir() {
        if let Ok(graph) = crate::form_module_program_graph(&path.join("modules.wfg"), limits)
            && let Ok(sources) = crate::discover_module_sources(path, &graph)
        {
            let inputs = sources
                .iter()
                .map(|source| {
                    SourceInput::new(&source.logical_path, &source.bytes)
                        .in_module(source.module, source.role)
                })
                .collect::<Vec<_>>();
            let _ = crate::check_module_program(&graph, &inputs, limits);
            for entry in graph.entries() {
                let _ = crate::check_module_entry(
                    &graph,
                    &inputs,
                    crate::ModuleEntry::Named(entry.name()),
                    limits,
                );
            }
        }
    } else {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("case.wf");
        let bytes = std::fs::read(path).expect("a case reads");
        let _ = check(&[SourceInput::new(name, &bytes)], limits);
    }
    recording.finish()
}

/// One relation of one case, for the lists below.
fn line(case: &Path, record: &FormationRecord) -> String {
    format!(
        "{}\t{:?}{}\t{:?}\t{:?}\t{}",
        case.file_name().and_then(|name| name.to_str()).unwrap_or("?"),
        record.site,
        if record.range { " range clause" } else { "" },
        record.old,
        record.new.as_ref().err(),
        record.spelling.replace('\n', " ")
    )
}

/// [REL-1] the two expressive powers are both kept: every relation the
/// active checker forms, in any conformance case and at any instance, the
/// new formation forms too. The test prints the relations the active
/// checker refuses and the new formation forms, those both refuse, and the
/// new formation's compiler-limit stops, for the research record.
#[test]
fn every_relation_the_active_checker_forms_the_new_formation_forms() {
    let cases = relation_cases();
    assert!(cases.len() > 1000, "the corpus is read: {} cases", cases.len());
    let threads = std::thread::available_parallelism().map_or(4, usize::from);
    let chunk = cases.len().div_ceil(threads);
    let results = std::thread::scope(|scope| {
        cases
            .chunks(chunk)
            .map(|chunk| {
                // As deep as the compiler driver's own stack: each thread
                // runs the same recursive checks.
                std::thread::Builder::new()
                    .stack_size(crate::WORKER_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        chunk
                            .iter()
                            .map(|case| (case.clone(), case_records(case)))
                            .collect::<Vec<_>>()
                    })
                    .expect("the host starts a checking thread")
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|handle| handle.join().expect("a case's check does not panic"))
            .collect::<Vec<_>>()
    });
    let mut lost = Vec::new();
    let mut widened = Vec::new();
    let mut both_refuse = Vec::new();
    let mut unsupported = Vec::new();
    let mut formed = 0_usize;
    for (case, records) in &results {
        for record in records {
            match (&record.old, &record.new) {
                (OldOutcome::Formed, Ok(_)) => formed += 1,
                (OldOutcome::Formed, Err(_)) => lost.push(line(case, record)),
                (OldOutcome::Refused(_), Ok(_)) => widened.push(line(case, record)),
                (_, Err(FormationFailure::Unsupported { .. })) => {
                    unsupported.push(line(case, record));
                }
                (OldOutcome::Refused(_), Err(_)) => both_refuse.push(line(case, record)),
                _ => {}
            }
        }
    }
    for (title, list) in [
        ("old refused, new formed", &mut widened),
        ("both refused", &mut both_refuse),
        ("new unsupported", &mut unsupported),
    ] {
        list.sort();
        list.dedup();
        println!("## {title}: {}", list.len());
        for entry in list.iter() {
            println!("{entry}");
        }
    }
    lost.sort();
    lost.dedup();
    assert!(
        lost.is_empty(),
        "{} relations the active checker forms the new formation refuses ({formed} formed by both):\n{}",
        lost.len(),
        lost.join("\n")
    );
    assert!(formed > 1000, "the corpus reaches relations: {formed}");
}
