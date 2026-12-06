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
    Atom, CompareOp, DomainSide, FormationFailure, Formed, Linear, Read, Refusal, Relation, Root,
    Step, Version,
};

/// Every relation the active checker reached in a program of `items`, as
/// both formations formed it, and how the check ended.
fn records(items: &str) -> (Vec<FormationRecord>, String) {
    let source = format!(
        "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\n{items}\nfn main() -> status: ExitStatus pure {{\n  return exit_status(code: 0_u8);\n}}\n"
    );
    let recording = Recording::start();
    let outcome = match check(
        &[SourceInput::new("relations.wf", source.as_bytes())],
        CompilerLimits::default(),
    ) {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => failure.to_string(),
    };
    (recording.finish(), outcome)
}

/// The record of the relation `spelling` in a program of `items`. The
/// active checker stops at its first refusal, so each program writes the
/// relation it is asked about first.
fn record_in(items: &str, spelling: &str) -> FormationRecord {
    let (records, outcome) = records(items);
    records
        .iter()
        .find(|record| record.spelling.contains(spelling))
        .cloned()
        .unwrap_or_else(|| {
            panic!(
                "no relation `{spelling}` was reached in:\n{items}\nthe check: {outcome}\nreached: {:?}",
                records
                    .iter()
                    .map(|record| &record.spelling)
                    .collect::<Vec<_>>()
            )
        })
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

/// The formation of `record`'s relation under the environment of `site`.
fn at_site(record: &FormationRecord, site: Site) -> &Result<Formed<Read>, FormationFailure> {
    if record.site == site {
        return &record.new;
    }
    &record
        .elsewhere
        .iter()
        .find(|(other, _)| *other == site)
        .unwrap_or_else(|| panic!("no formation under {site:?}"))
        .1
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

/// `read` at one version, and so every read in its subscripts.
fn unversioned(read: &Read) -> Read {
    Read {
        steps: read
            .steps
            .iter()
            .map(|step| match step {
                Step::Index(offset) => Step::Index(Linear {
                    terms: offset
                        .terms
                        .iter()
                        .map(|(read, coefficient)| (unversioned(read), *coefficient))
                        .collect(),
                    constant: offset.constant,
                }),
                other => other.clone(),
            })
            .collect(),
        version: Version::AtPoint,
        ..read.clone()
    }
}

/// `formed` with every read at one version, so the formations of two sites
/// compare by shape.
fn at_one_version(formed: &Formed<Read>) -> Formed<Read> {
    formed
        .map_keys(&mut |read: &Read| Linear {
            terms: vec![(unversioned(read), 1)],
            constant: 0,
        })
        .expect("fits")
}

/// Whether `elsewhere`, the formation of a relation under another site's
/// environment, is the formation `here` up to versions, or a refusal for a
/// name or version that environment does not bind.
fn alike_or_unbound(
    here: &Formed<Read>,
    elsewhere: &Result<Formed<Read>, FormationFailure>,
) -> bool {
    match elsewhere {
        Ok(formed) => at_one_version(formed) == at_one_version(here),
        Err(FormationFailure::Refused { reason, .. }) => *reason == Refusal::Unbound,
        Err(_) => false,
    }
}

const SPAN: &str = "struct Trio {\n  a: u64;\n  b: u64;\n  c: u64;\n}\n";

/// [REL-1] one relation written at each of the five sites forms one
/// relation: the sites differ only in the version each read takes, and a
/// type invariant's binder is the one parameter of the requirement it is
/// judged as. At each site it also forms alike under every other site's
/// environment over the same scope.
#[test]
fn one_relation_forms_alike_at_every_site() {
    let relation = "s.a + s.b <= s.c";
    let programs = [
        (
            Site::TypeInvariant,
            "struct Trio {\n  a: u64;\n  b: u64;\n  c: u64;\n  invariant ordered(s): s.a + s.b <= s.c;\n}\n".to_owned(),
        ),
        (
            Site::Requires,
            format!("{SPAN}\nfn total(s: Trio) -> r: u64 pure contract {{\n  requires {relation};\n}} {{\n  return s.c;\n}}\n"),
        ),
        (
            Site::Ensures,
            format!("{SPAN}\nfn total(s: Trio) -> r: u64 pure contract {{\n  ensures {relation};\n}} {{\n  return s.c;\n}}\n"),
        ),
        (
            Site::LocalInvariant,
            format!("{SPAN}\nfn total(s: Trio) -> r: u64 pure {{\n  invariant still: {relation};\n  return s.c;\n}}\n"),
        ),
        (
            Site::HeaderInvariant,
            format!("{SPAN}\nfn total(s: Trio) -> r: u64 pure {{\n  for (\n    at in 0_u64..1_u64,\n    invariant kept: {relation}\n  ) {{\n  }}\n  return s.c;\n}}\n"),
        ),
    ];
    let mut formed = Vec::new();
    for (site, items) in &programs {
        let record = record_in(items, relation);
        assert_eq!(record.site, *site, "{items}");
        let here = record.new.as_ref().expect("the relation forms");
        let Relation::Atom(Atom::Compare(atom)) = plain(&record.new) else {
            panic!("{site:?}: not one comparison: {here:?}");
        };
        assert_eq!(atom.op(), CompareOp::Le);
        assert_eq!(atom.terms().len(), 3);
        assert!(
            atom.terms()
                .iter()
                .all(|(read, _)| read.root == Root::Parameter(0)),
            "{site:?}: every read is of the one parameter: {atom:?}"
        );
        for (other, elsewhere) in &record.elsewhere {
            assert!(
                alike_or_unbound(here, elsewhere),
                "{site:?} and {other:?}: {here:?} against {elsewhere:?}"
            );
        }
        let version = |site| reads(plain(at_site(&record, site)))[0].version;
        assert_eq!(version(Site::Requires), Version::Entry);
        assert_eq!(version(Site::HeaderInvariant), Version::AtPoint);
        formed.push((*site, at_one_version(here)));
    }
    for (site, relation) in &formed {
        assert_eq!(*relation, formed[0].1, "{site:?} and {:?} form one relation", formed[0].0);
    }
}

/// [REL-1] shapes the active checker refuses at one site form at every
/// site whose environment binds their names: a three-term type invariant
/// (refused by TYPE-11 today), two entry lengths on one side (FN-9), and a
/// domain atom under an invariant's environment (INV-1 admits only a
/// comparison).
#[test]
fn shapes_one_site_refuses_form_where_their_names_bind() {
    let three = record_in(
        "struct Three {\n  a: u64;\n  b: u64;\n  c: u64;\n  invariant sum(t): t.a + t.b + t.c <= 10_u64;\n}\n",
        "t.a + t.b + t.c <= 10_u64",
    );
    assert!(matches!(three.old, OldOutcome::Refused(_)), "{:?}", three.old);
    assert_eq!(reads(plain(&three.new)).len(), 3);
    let append = record_in(
        "fn join_lengths(d: &Slots<u8, 8>, s: &Slots<u8, 8>) -> r: unit writes(d.len), writes(s.len) contract {\n  ensures d^.len == entry(d)^.len + entry(s)^.len;\n} {\n  return unit;\n}\n",
        "d^.len == entry(d)^.len + entry(s)^.len",
    );
    assert!(matches!(append.old, OldOutcome::Refused(_)), "{:?}", append.old);
    let versions = reads(plain(&append.new))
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
    // A domain query, which a requirement writes and no invariant does, forms
    // one domain atom under every site's environment.
    let defined = record_in(
        "fn sum(x: u64, y: u64) -> r: unit pure contract {\n  requires x +defined y;\n} {\n  return unit;\n}\n",
        "x +defined y",
    );
    let Relation::Atom(Atom::Domain(domain)) = plain(&defined.new) else {
        panic!("a domain query forms a domain atom: {:?}", defined.new);
    };
    assert_eq!(domain.row.0, "+defined");
    assert_eq!(domain.operands.len(), 2);
    for site in [Site::HeaderInvariant, Site::LocalInvariant, Site::Ensures] {
        let formed = at_site(&defined, site).as_ref().expect("forms at every site");
        assert_eq!(
            at_one_version(formed),
            at_one_version(defined.new.as_ref().expect("forms")),
            "{site:?}"
        );
    }
}

/// [REL-1] a domain atom keeps its row, its type arguments and its operand
/// order.
#[test]
fn a_domain_atom_keeps_its_row_type_arguments_and_operand_order() {
    let domain = |items: &str, spelling: &str| match plain(&record_in(items, spelling).new) {
        Relation::Atom(Atom::Domain(atom)) => atom.clone(),
        other => panic!("`{spelling}` is not a domain atom: {other:?}"),
    };
    let requirement = |clause: &str| {
        format!("fn narrow(a: u32, b: u64) -> r: unit pure contract {{\n  requires {clause};\n}} {{\n  return unit;\n}}\n")
    };
    let narrow_u32 = domain(&requirement("cvt.defined::<u32, u8>(a)"), "cvt.defined::<u32, u8>(a)");
    let narrow_u64 = domain(&requirement("cvt.defined::<u64, u8>(b)"), "cvt.defined::<u64, u8>(b)");
    assert_eq!(narrow_u32.row, narrow_u64.row);
    assert_ne!(narrow_u32.type_args, narrow_u64.type_args);
    let forward = domain(&requirement("a +defined 1_u32"), "a +defined 1_u32");
    let backward = domain(&requirement("1_u32 +defined a"), "1_u32 +defined a");
    assert_eq!(forward.row, backward.row);
    assert_ne!(forward.operands, backward.operands, "operand order is kept");
}

/// [REL-1] a form whose name or version an environment does not bind is
/// refused there as unbound: an entry version or a result under a
/// requirement's environment, `unchanged` under a local invariant's. A
/// product of two non-constant factors is refused as not affine.
#[test]
fn a_form_the_environment_lacks_or_a_product_is_refused_with_its_reason() {
    let entry = record_in(
        "fn extend_cell(cell: &Box<Slots<u64>>) -> pushed: Bool writes(cell) contract {\n  ensures cell^.inner.len >= entry(cell)^.inner.len;\n} {\n  return False();\n}\n",
        "cell^.inner.len >= entry(cell)^.inner.len",
    );
    assert!(entry.new.is_ok(), "{:?}", entry.new);
    assert_eq!(refusal(at_site(&entry, Site::Requires)), Refusal::Unbound);
    assert_eq!(refusal(at_site(&entry, Site::LocalInvariant)), Refusal::Unbound);
    let result = record_in(
        "fn same(x: u64) -> r: u64 pure contract {\n  ensures r == x;\n} {\n  return x;\n}\n",
        "r == x",
    );
    assert!(result.new.is_ok(), "{:?}", result.new);
    assert_eq!(refusal(at_site(&result, Site::Requires)), Refusal::Unbound);
    let unchanged = record_in(
        "fn keep(cell: &Box<Slots<u64>>) -> pushed: Bool writes(cell) contract {\n  ensures forall preserved(k in 0_u64..cell^.inner.len): cell^.inner[k] unchanged;\n} {\n  return False();\n}\n",
        "cell^.inner[k] unchanged",
    );
    assert!(unchanged.new.is_ok(), "{:?}", unchanged.new);
    assert_eq!(refusal(at_site(&unchanged, Site::LocalInvariant)), Refusal::Unbound);
    let product = record_in(
        "fn square(x: u64, y: u64) -> r: unit pure contract {\n  requires x * y <= x;\n} {\n  return unit;\n}\n",
        "x * y <= x",
    );
    assert_eq!(refusal(&product.new), Refusal::NonAffine);
}

const PAIRS: &str = "struct Pair {\n  x: u64;\n  y: u64;\n}\n";

const SHAPES: &str = "enum Shape {\n  Dot();\n  Line(length: u64);\n  Rect(width: u64, height: u64);\n}\n";

/// [RANGE-1] value equality in a range conclusion is one conclusion per
/// integer part and per tag pair; a payload part reads through its variant's
/// payload step, so no conclusion needs two variants of one element. Its
/// reads hold where defined. Disequality of two aggregates is no relation.
/// At a generic function's symbolic instance a type parameter's value is
/// one integer.
#[test]
fn value_equality_forms_one_conclusion_per_part() {
    let pairs = record_in(
        &format!("{PAIRS}\nfn keep(d: &Slots<Pair, 4>) -> r: unit writes(d) contract {{\n  ensures forall same(k in 0_u64..d^.len): d^[k] == entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall same(k in 0_u64..d^.len)",
    );
    let pairs = conclusions(&pairs.new);
    assert_eq!(pairs.len(), 2, "one conclusion per field: {pairs:?}");
    assert!(
        pairs
            .iter()
            .flat_map(reads)
            .all(|read| read.domain == DomainSide::HoldsWhereDefined)
    );
    let shapes = record_in(
        &format!("{SHAPES}\nfn keep(d: &Slots<Shape, 4>) -> r: unit writes(d) contract {{\n  ensures forall kept(k in 0_u64..d^.len): d^[k] == entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall kept(k in 0_u64..d^.len)",
    );
    let shapes = conclusions(&shapes.new);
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
    let unequal = record_in(
        &format!("{PAIRS}\nfn keep(d: &Slots<Pair, 4>) -> r: unit writes(d) contract {{\n  ensures forall other(k in 0_u64..d^.len): d^[k] != entry(d)^[k];\n}} {{\n  return unit;\n}}\n"),
        "forall other(k in 0_u64..d^.len)",
    );
    assert_eq!(refusal(&unequal.new), Refusal::NoSiteAdmits);
    let (records, outcome) = records(
        "fn keep_any<T: copy>(d: &Slots<T, 4>, value: T) -> r: unit reads(d) contract {\n  requires forall live(k in 0_u64..d^.len): d^[k] == value;\n} {\n  return unit;\n}\n",
    );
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
        "the symbolic instance compares one integer with another: {symbolic:?}; the check: {outcome}"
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

/// A formation's outcome in a few words.
fn outcome(formed: &Result<Formed<Read>, FormationFailure>) -> String {
    match formed {
        Ok(_) => "formed".to_owned(),
        Err(FormationFailure::Refused { reason, .. }) => format!("{reason:?}"),
        Err(FormationFailure::Unsupported { .. }) => "unsupported".to_owned(),
        Err(FormationFailure::Malformed { .. }) => "malformed".to_owned(),
    }
}

/// One relation of one case, for the lists below.
fn line(case: &Path, record: &FormationRecord) -> String {
    format!(
        "{}\t{:?}{}\told {:?}\tnew {}\t{}",
        case.file_name().and_then(|name| name.to_str()).unwrap_or("?"),
        record.site,
        if record.range { " range clause" } else { "" },
        record.old,
        outcome(&record.new),
        record.spelling.replace('\n', " ")
    )
}

/// [REL-1] the two expressive powers are both kept: every relation the
/// active checker forms, in any conformance case and at any instance, the
/// new formation forms too. Every relation the new formation forms also
/// forms alike under each other site's environment over the same scope, or
/// is refused there for a name or version that environment does not bind.
/// The test prints the relations the active checker refuses and the new
/// formation forms, those both refuse, and the new formation's
/// compiler-limit stops, for the research record.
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
    let mut unlike = Vec::new();
    let mut formed = 0_usize;
    for (case, records) in &results {
        for record in records {
            if let Ok(here) = &record.new {
                for (site, elsewhere) in &record.elsewhere {
                    if !alike_or_unbound(here, elsewhere) {
                        unlike.push(format!(
                            "{}\tunder {site:?}: {}",
                            line(case, record),
                            outcome(elsewhere)
                        ));
                    }
                }
            }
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
    unlike.sort();
    unlike.dedup();
    lost.sort();
    lost.dedup();
    // The lost relations come last: a long failure keeps its end.
    assert!(
        lost.is_empty() && unlike.is_empty(),
        "{} relations form otherwise under another site's environment, the first 20:\n{}\n{} relations the active checker forms the new formation refuses ({formed} formed by both):\n{}",
        unlike.len(),
        unlike.iter().take(20).cloned().collect::<Vec<_>>().join("\n"),
        lost.len(),
        lost.join("\n")
    );
    assert!(formed > 1000, "the corpus reaches relations: {formed}");
}
