//! [REL-1] the relation formation of `semantic::kernel::relation`, through
//! the active checker's environment at each of the five sites, and against
//! the active checker's own formation over the conformance corpus.
//!
//! The active checker stays the acceptance path: these tests read only what
//! a recording of each site saw, and never the verdict.

use std::path::{Path, PathBuf};

use super::conformance_walk::conformance_cases;
use super::{CompilerLimits, check};
use crate::SourceInput;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::recording::{FormationRecord, OldOutcome, Recording, Site};
use crate::semantic::kernel::relation::{
    Application, Atom, CompareAtom, CompareOp, DomainSide, FormationFailure, Formed, Limit, Linear,
    Read, Refusal, Relation, Root, Shared, Step, Version,
};
use crate::semantic::model::{CheckedType, IntegerType};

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
        Relation::Xor(sides) => sides.iter().flat_map(reads).collect(),
        Relation::True | Relation::False => Vec::new(),
    }
}

/// `read` at one version, and so every read in its subscripts and in the
/// operands of an application it reads.
fn unversioned(read: &Read) -> Read {
    let linear = |sum: &Linear<Read>| Linear {
        terms: sum
            .terms
            .iter()
            .map(|(read, coefficient)| (unversioned(read), coefficient.clone()))
            .collect(),
        constant: sum.constant.clone(),
    };
    Read {
        root: match &read.root {
            Root::Apply(application) => Root::Apply(Shared::new(Application {
                row: application.row.clone(),
                operands: application.operands.iter().map(linear).collect(),
            })),
            other => other.clone(),
        },
        steps: read
            .steps
            .iter()
            .map(|step| match step {
                Step::Index(offset) => Step::Index(Shared::new(linear(offset))),
                other => other.clone(),
            })
            .collect(),
        version: Version::AtPoint,
        domain: read.domain,
    }
}

#[test]
fn unversioning_a_read_keeps_every_domain_side_and_clears_every_version() {
    use crate::semantic::kernel::relation::SelectedRow;

    let nested = Read {
        root: Root::Parameter(1),
        steps: Vec::new(),
        version: Version::Exit,
        domain: DomainSide::ProvedBefore,
    };
    let linear = |read| Linear {
        terms: vec![(read, Num::from(2_i128))],
        constant: Num::from(3_i128),
    };
    let applied = Read {
        root: Root::Apply(Shared::new(Application {
            row: SelectedRow {
                family: "example",
                types: Vec::new(),
            },
            operands: vec![linear(nested.clone())],
        })),
        steps: vec![Step::Index(Shared::new(linear(nested)))],
        version: Version::Entry,
        domain: DomainSide::HoldsWhereDefined,
    };
    let result = unversioned(&applied);
    assert_eq!(result.version, Version::AtPoint);
    assert_eq!(result.domain, DomainSide::HoldsWhereDefined);
    let Root::Apply(application) = &result.root else {
        panic!("the application root is kept");
    };
    let Step::Index(offset) = &result.steps[0] else {
        panic!("the index step is kept");
    };
    for sum in [&application.operands[0], &**offset] {
        assert_eq!((&sum.constant, &sum.terms[0].1), (&Num::from(3_i128), &Num::from(2_i128)));
        let read = &sum.terms[0].0;
        assert_eq!(read.version, Version::AtPoint, "nested version cleared");
        assert_eq!(read.domain, DomainSide::ProvedBefore, "nested domain kept");
    }
}

/// `formed` with every read at one version, so the formations of two sites
/// compare by shape.
fn at_one_version(formed: &Formed<Read>) -> Formed<Read> {
    formed
        .map_keys(&mut |read: &Read| Linear::term(unversioned(read)))
}

/// Other sites whose formation differs up to versions, or whose refusal
/// does not follow from a root, version or binder that the site lacks.
fn differing_sites<'a>(
    here: &'a Formed<Read>,
    elsewhere: &'a [(Site, Result<Formed<Read>, FormationFailure>)],
    mut normalize_original: impl FnMut(&Formed<Read>) -> Formed<Read> + 'a,
) -> impl Iterator<Item = &'a (Site, Result<Formed<Read>, FormationFailure>)> {
    let mut original = None;
    elsewhere.iter().filter(move |(_, formed)| match formed {
        Ok(formed) => {
            let normalized = at_one_version(formed);
            let original = original.get_or_insert_with(|| normalize_original(here));
            normalized != *original
        }
        Err(FormationFailure::Refused { reason, .. }) => !reason.follows_from_place(),
        Err(_) => true,
    })
}

#[test]
fn site_comparison_normalizes_the_original_only_when_needed() {
    use crate::semantic::kernel::relation::{DomainAtom, SelectedRow};

    let formed = |version, index_domain| {
        let row = SelectedRow {
            family: "example",
            types: Vec::new(),
        };
        let linear = Linear::term;
        let read = Read {
            root: Root::Parameter(0),
            steps: vec![Step::Index(Shared::new(linear(Read {
                root: Root::Parameter(1),
                steps: Vec::new(),
                version,
                domain: index_domain,
            })))],
            version,
            domain: DomainSide::ProvedBefore,
        };
        Formed::Plain(Relation::Atom(Atom::Domain(DomainAtom {
            row: row.clone(),
            operands: vec![linear(Read {
                root: Root::Apply(Shared::new(Application {
                    row,
                    operands: vec![linear(read)],
                })),
                steps: Vec::new(),
                version,
                domain: DomainSide::HoldsWhereDefined,
            })],
            positive: true,
        })))
    };
    let refused = |reason| {
        Err(FormationFailure::Refused {
            node: crate::NodePath {
                components: Vec::new(),
            },
            reason,
        })
    };
    let original = formed(Version::Entry, DomainSide::HoldsWhereDefined);
    let refusals = [
        (Site::Requires, refused(Refusal::UnboundRoot)),
        (Site::Ensures, refused(Refusal::NotAValue)),
    ];
    let mixed = [
        refusals[0].clone(),
        (
            Site::Requires,
            Ok(formed(Version::Exit, DomainSide::HoldsWhereDefined)),
        ),
        (
            Site::LocalInvariant,
            Ok(formed(Version::AtPoint, DomainSide::HoldsWhereDefined)),
        ),
        refusals[1].clone(),
        (
            Site::HeaderInvariant,
            Ok(formed(Version::Exit, DomainSide::ProvedBefore)),
        ),
    ];
    let mut conversions = 0;
    let mut normalize = |original: &Formed<Read>| {
        conversions += 1;
        at_one_version(original)
    };
    assert_eq!(
        differing_sites(&original, &refusals, &mut normalize)
            .map(|(site, _)| *site)
            .collect::<Vec<_>>(),
        [Site::Ensures],
    );
    assert_eq!(
        differing_sites(&original, &mixed, &mut normalize)
            .map(|(site, _)| *site)
            .collect::<Vec<_>>(),
        [Site::Ensures, Site::HeaderInvariant],
    );
    assert_eq!(
        conversions, 1,
        "normalize once for the record with successful alternatives"
    );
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
        if let Some((other, elsewhere)) =
            differing_sites(here, &record.elsewhere, at_one_version).next()
        {
            panic!("{site:?} and {other:?}: {here:?} against {elsewhere:?}");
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
    assert_eq!(domain.row.family, "+defined");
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

/// [MSR-3] `entry(..)` around a place and around the parameter it starts at
/// name one read. The active checker refuses a subscript inside the former
/// before it forms the relation, so the test of that spelling is the
/// formation's own, in `semantic::kernel::relation::tests`.
#[test]
fn an_entry_former_around_a_place_and_around_its_root_form_one_read() {
    let clause = |written: &str| {
        let items = format!(
            "fn grown(rows: &Slots<u8, 8>) -> r: unit writes(rows.len), writes(rows.next) contract {{\n  requires rows^.len < rows^.cap;\n  ensures {written} <= rows^.len;\n}} {{\n  place_back(window: rows, value: 0_u8);\n  return unit;\n}}\n"
        );
        record_in(&items, written).new
    };
    let (whole, root) = (clause("entry(rows^.len)"), clause("entry(rows)^.len"));
    assert_eq!(plain(&whole), plain(&root));
    assert!(reads(plain(&root)).iter().any(|read| read.version == Version::Entry));
}

/// [REL-2] a field of a subscripted element forms under a postcondition's
/// environment. The active checker admits the read in a range clause alone.
#[test]
fn a_postcondition_forms_a_read_of_an_element_s_field() {
    let record = record_in(
        "struct Node {\n  first: u64;\n  count: u64;\n}\n\nfn least(nodes: &Array<Node, 4>) -> result: u64 pure contract {\n  requires forall small(k in 0_u64..4_u64): nodes^[k].count <= 9_u64;\n} {\n  return 0_u64;\n}\n",
        "nodes^[k].count <= 9_u64",
    );
    let conclusions = conclusions(at_site(&record, Site::Ensures));
    let found = conclusions
        .iter()
        .flat_map(reads)
        .any(|read| matches!(read.steps.as_slice(), [Step::Referent, Step::Index(_), Step::Field(1)]));
    assert!(found, "{conclusions:?}");
}

/// [REL-1] a domain atom keeps its row at the types its selection fixed, and
/// its operand order.
#[test]
fn a_domain_atom_keeps_its_row_selected_types_and_operand_order() {
    let domain = |items: &str, spelling: &str| match plain(&record_in(items, spelling).new) {
        Relation::Atom(Atom::Domain(atom)) => atom.clone(),
        other => panic!("`{spelling}` is not a domain atom: {other:?}"),
    };
    let requirement = |clause: &str| {
        format!("fn narrow(a: u32, b: u64) -> r: unit pure contract {{\n  requires {clause};\n}} {{\n  return unit;\n}}\n")
    };
    let narrow_u32 = domain(&requirement("cvt.defined::<u32, u8>(a)"), "cvt.defined::<u32, u8>(a)");
    let narrow_u64 = domain(&requirement("cvt.defined::<u64, u8>(b)"), "cvt.defined::<u64, u8>(b)");
    assert_eq!(narrow_u32.row.family, narrow_u64.row.family);
    assert_ne!(narrow_u32.row.types, narrow_u64.row.types);
    let forward = domain(&requirement("a +defined 1_u32"), "a +defined 1_u32");
    let backward = domain(&requirement("1_u32 +defined a"), "1_u32 +defined a");
    assert_eq!(forward.row, backward.row);
    assert_ne!(forward.operands, backward.operands, "operand order is kept");
}

/// [REL-5] a form whose root or version an environment does not give is
/// refused there: an entry version under a requirement's or a local
/// invariant's environment, and `unchanged` under a local invariant's or
/// over a parameter whose row writes nothing, have no two versions
/// (condition 2); a result under a requirement's environment is a root the
/// place does not bind (condition 1). A product of two non-constant factors
/// is refused as a product (condition 1).
#[test]
fn a_form_the_environment_lacks_or_a_product_is_refused_with_its_reason() {
    let entry = record_in(
        "fn extend_cell(cell: &Box<Slots<u64>>) -> pushed: Bool writes(cell) contract {\n  ensures cell^.inner.len >= entry(cell)^.inner.len;\n} {\n  return False();\n}\n",
        "cell^.inner.len >= entry(cell)^.inner.len",
    );
    assert!(entry.new.is_ok(), "{:?}", entry.new);
    assert_eq!(refusal(at_site(&entry, Site::Requires)), Refusal::NoTwoVersions);
    assert_eq!(refusal(at_site(&entry, Site::LocalInvariant)), Refusal::NoTwoVersions);
    let result = record_in(
        "fn same(x: u64) -> r: u64 pure contract {\n  ensures r == x;\n} {\n  return x;\n}\n",
        "r == x",
    );
    assert!(result.new.is_ok(), "{:?}", result.new);
    assert_eq!(refusal(at_site(&result, Site::Requires)), Refusal::UnboundRoot);
    let unchanged = record_in(
        "fn keep(cell: &Box<Slots<u64>>) -> pushed: Bool writes(cell) contract {\n  ensures forall preserved(k in 0_u64..cell^.inner.len): cell^.inner[k] unchanged;\n} {\n  return False();\n}\n",
        "cell^.inner[k] unchanged",
    );
    assert!(unchanged.new.is_ok(), "{:?}", unchanged.new);
    assert_eq!(refusal(at_site(&unchanged, Site::LocalInvariant)), Refusal::NoTwoVersions);
    let readonly = record_in(
        "fn keep(cell: &Array<u64, 1>) -> result: u64 pure contract {\n  ensures forall preserved(k in 0_u64..cell^.len): cell^[k] unchanged;\n} {\n  return 0_u64;\n}\n",
        "cell^[k] unchanged",
    );
    assert_eq!(refusal(&readonly.new), Refusal::NoTwoVersions);
    let product = record_in(
        "fn square(x: u64, y: u64) -> r: unit pure contract {\n  requires x * y <= x;\n} {\n  return unit;\n}\n",
        "x * y <= x",
    );
    assert_eq!(refusal(&product.new), Refusal::Product);
}

/// A function of `parameters` whose contract writes `contract`.
fn contract(parameters: &str, contract: &str) -> String {
    format!("fn need({parameters}) -> r: unit pure contract {{\n{contract}}} {{\n  return unit;\n}}\n")
}

/// The one comparison `spelling` forms in a function of `parameters` whose
/// contract writes `contract`.
fn comparison(parameters: &str, contract_text: &str, spelling: &str) -> CompareAtom<Read> {
    match plain(&record_in(&contract(parameters, contract_text), spelling).new) {
        Relation::Atom(Atom::Compare(atom)) => atom.clone(),
        other => panic!("`{spelling}` is not one comparison: {other:?}"),
    }
}

/// The application a read reads, where its root is one.
fn applied(read: &Read) -> &Application {
    match &read.root {
        Root::Apply(application) => application,
        other => panic!("not an application: {other:?}"),
    }
}

/// [REL-1, FN-8] the result of a pure, total row is one term, named by the
/// row at the types its selection fixed and by its operands: a `define` and
/// the same call written inline form one comparison, a Bool result holds
/// where its tag is `True`'s, and one family at two selected types is two
/// terms, though the operands are the same.
#[test]
fn an_operation_result_is_one_term_keyed_by_its_selected_row() {
    let defined = comparison(
        "x: u64",
        "  define parity = iand(x, 1_u64);\n  requires parity == 0_u64;\n",
        "parity == 0_u64",
    );
    let inline = comparison("x: u64", "  requires iand(x, 1_u64) == 0_u64;\n", "iand(x, 1_u64) == 0_u64");
    assert_eq!(defined, inline, "a define reads as its expression");
    let [(term, Num::Small(1))] = defined.terms() else {
        panic!("one term: {defined:?}");
    };
    let parity = applied(term);
    assert_eq!(parity.row.family, "iand");
    assert_eq!(parity.row.types, [CheckedType::Integer(IntegerType::U64)]);
    assert_eq!(parity.operands[1], Linear::constant(1));
    assert_eq!(term.version, Version::AtPoint);

    let at_least = comparison("v: f64", "  requires fge(v, 0.0_f64);\n", "fge(v, 0.0_f64)");
    let [(tag, Num::Small(1))] = at_least.terms() else {
        panic!("one tag: {at_least:?}");
    };
    assert_eq!(tag.steps, [Step::Tag], "a Bool result holds where it is True");
    assert_eq!((at_least.op(), at_least.constant()), (CompareOp::Eq, &Num::ZERO));
    assert_eq!(applied(tag).row.family, "fge");

    let reduced = comparison(
        "x: u16",
        "  requires cvt.wrap::<u16, u8>(x) == 1_u8;\n",
        "cvt.wrap::<u16, u8>(x) == 1_u8",
    );
    let [(term, Num::Small(1))] = reduced.terms() else {
        panic!("one term: {reduced:?}");
    };
    assert_eq!(
        applied(term).row.types,
        [CheckedType::Integer(IntegerType::U16), CheckedType::Integer(IntegerType::U8)]
    );

    let narrow = comparison("x: u8", "  requires inot(0_u8) == x;\n", "inot(0_u8) == x");
    let wide = comparison("x: u64", "  requires inot(0_u64) == x;\n", "inot(0_u64) == x");
    let not_of = |atom: &CompareAtom<Read>| {
        atom.terms()
            .iter()
            .find_map(|(read, _)| match &read.root {
                Root::Apply(application) => Some((**application).clone()),
                _ => None,
            })
            .expect("an application term")
    };
    let (narrow, wide) = (not_of(&narrow), not_of(&wide));
    assert_eq!(narrow.operands, wide.operands, "both negate the constant 0");
    assert_ne!(narrow, wide, "inot at u8 and at u64 are two terms");

    // `inot` of `x` widened to u64 reads the result of the conversion, a row
    // like any other [REL-2]: the value a body has there [STATE-3].
    let (records, outcome) = records(&contract(
        "x: u8",
        "  define wide = cvt::<u8, u64>(x);\n  requires inot(wide) == 0_u64;\n  requires inot(x) == 0_u8;\n",
    ));
    let formed = |spelling: &str| {
        let record = records
            .iter()
            .find(|record| record.spelling.contains(spelling))
            .unwrap_or_else(|| panic!("`{spelling}` is reached; the check: {outcome}"));
        match plain(&record.new) {
            Relation::Atom(Atom::Compare(atom)) => not_of(atom),
            other => panic!("`{spelling}` is one comparison: {other:?}"),
        }
    };
    let (widened, narrow) = (formed("inot(wide) == 0_u64"), formed("inot(x) == 0_u8"));
    let [(converted, Num::Small(1))] = widened.operands[0].terms.as_slice() else {
        panic!("one operand: {widened:?}");
    };
    assert_eq!(applied(converted).row.family, "cvt");
    assert_eq!(applied(converted).operands, narrow.operands, "the conversion is of `x`");
    assert_ne!(widened.row, narrow.row);
}

/// [REL-2, STATE-3] a float's conversion within its type is a row wherever it
/// is written, so a subscript below its operand is the program's sum, a row
/// too, and not the relation's integer.
#[test]
fn a_float_s_conversion_within_its_type_reads_the_program_s_subscript() {
    let clause = "cvt.defined::<f64, u8>(same)";
    let record = record_in(
        &contract(
            "vs: &[f64], i: u64",
            &format!("  define at = i + 1_u64;\n  define same = cvt::<f64, f64>(vs^[at]);\n  requires {clause};\n"),
        ),
        clause,
    );
    let Relation::Atom(Atom::Domain(atom)) = plain(&record.new) else {
        panic!("`{clause}` is not a domain atom: {:?}", record.new);
    };
    let read = |linear: &Linear<Read>| match linear.terms.as_slice() {
        [(read, Num::Small(1))] => read.clone(),
        other => panic!("not one read: {other:?}"),
    };
    let converted = read(&atom.operands[0]);
    assert_eq!(applied(&converted).row.family, "cvt");
    let element = read(&applied(&converted).operands[0]);
    let [Step::Referent, Step::Index(offset)] = element.steps.as_slice() else {
        panic!("not an element: {element:?}");
    };
    assert_eq!(applied(&read(offset)).row.family, "+", "{offset:?}");
}

/// [REL-1] a domain atom's row is selected at its operands' formed types: a
/// widened operand selects the row at its destination type, and one family
/// at two types is two atoms.
#[test]
fn a_domain_row_is_selected_at_its_operands_types() {
    let domain = |parameters: &str, clause: &str| match plain(
        &record_in(&contract(parameters, &format!("  requires {clause};\n")), clause).new,
    ) {
        Relation::Atom(Atom::Domain(atom)) => atom.clone(),
        other => panic!("`{clause}` is not a domain atom: {other:?}"),
    };
    let sum = domain("a: u8, b: u64", "cvt::<u8, u64>(a) +defined b");
    assert_eq!(sum.row.family, "+defined");
    assert_eq!(sum.row.types, [CheckedType::Integer(IntegerType::U64)]);
    let small = domain("x: i8", "iabs.defined(x)");
    let large = domain("x: i64", "iabs.defined(x)");
    assert_eq!(small.row.family, large.row.family);
    assert_ne!(small, large, "iabs.defined at i8 and at i64 are two atoms");
}

/// [REL-2, REL-5] a row that is not total at its selected types, such as the
/// exact `iabs`, is no value of a relation at any site, and a product of two
/// non-constant factors through a `define` is refused as it is inline.
#[test]
fn a_partial_row_or_a_defined_product_is_refused() {
    let partial = record_in(&contract("x: i64", "  requires iabs(x) <= 5_i64;\n"), "iabs(x) <= 5_i64");
    assert_eq!(refusal(&partial.new), Refusal::NotAValue);
    for (_, elsewhere) in &partial.elsewhere {
        assert_eq!(refusal(elsewhere), Refusal::NotAValue);
    }
    let product = record_in(
        &contract("a: u64, b: u64, c: u64", "  define p = a * b;\n  requires p <= c;\n"),
        "p <= c",
    );
    assert_eq!(refusal(&product.new), Refusal::Product);
}

const PAIRS: &str = "struct Pair {\n  x: u64;\n  y: u64;\n}\n";

const SHAPES: &str = "enum Shape {\n  Dot();\n  Line(length: u64);\n  Rect(width: u64, height: u64);\n}\n";

/// [RANGE-1] value equality in a range conclusion is one conclusion per
/// integer part and per tag pair; a payload part reads through its variant's
/// payload step, so no conclusion needs two variants of one element. Its
/// reads hold where defined. Disequality of two values with no payload part
/// is one conclusion, the complement of their equality (see
/// `a_range_disequality_of_payload_values_stops_at_a_limit`). At
/// a generic function's symbolic instance a type parameter's value is one
/// integer.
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
    assert!(
        matches!(conclusions(&unequal.new), [Relation::Not(_)]),
        "the complement of the equality: {:?}",
        unequal.new
    );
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

/// [RANGE-1] an array whose elements hold no part has none, however long,
/// so the concrete instance's value equality forms no conclusion, and its
/// expansion visits one element rather than every one.
#[test]
fn an_array_of_part_free_elements_has_no_parts() {
    let (records, outcome) = records(
        "fn same<T: copy>(targets: &[T], value: T) -> result: unit pure contract {\n  requires forall same(k in 0_u64..0_u64): targets^[k] == value;\n} {\n  return unit;\n}\n\nfn forward(targets: &[Array<Array<u32, 0>, 1000000000000>], value: Array<Array<u32, 0>, 1000000000000>) -> result: unit pure {\n  same::<Array<Array<u32, 0>, 1000000000000>>(targets: targets, value: value);\n  return unit;\n}\n",
    );
    let formed = records
        .iter()
        .filter(|record| record.spelling.contains("targets^[k] == value"))
        .map(|record| &record.new)
        .collect::<Vec<_>>();
    assert!(
        formed.iter().any(|formed| matches!(
            formed,
            Ok(Formed::Forall(clause)) if clause.conclusions.is_empty()
        )),
        "the concrete instance forms no conclusion: {formed:?}; the check: {outcome}"
    );
}

/// [OP-16] a type that holds itself through a `Box`, with no part on the way
/// (`Endless`) or a part at every level (`Node`, a list), is no equality
/// type: `Box<T>`'s `==` cell is `no` [TYPE-12], and each part of an
/// equality type is one. So its value equality fails [REL-5] condition 2
/// before any expansion, where it would otherwise meet the type again
/// inside itself.
#[test]
fn a_type_that_holds_itself_through_a_box_has_no_value_equality() {
    for (items, spelling) in [
        (
            "struct Endless {\n  next: Box<Endless>;\n}\n\nfn same(a: &Endless, b: &Endless) -> r: unit pure contract {\n  requires a^ == b^;\n} {\n  return unit;\n}\n",
            "a^ == b^",
        ),
        (
            "struct Node {\n  value: u64;\n  next: Option<Box<Node>>;\n}\n\nfn same(a: &Node, b: &Node) -> r: unit pure contract {\n  requires a^ == b^;\n} {\n  return unit;\n}\n",
            "a^ == b^",
        ),
    ] {
        let record = record_in(items, spelling);
        assert!(
            matches!(
                record.new,
                Err(FormationFailure::Refused {
                    reason: Refusal::NotAnEqualityType,
                    ..
                })
            ),
            "{items}: {:?}",
            record.new
        );
    }
}

/// [REL-2, MSR-6] a const generic is a constant, so `n * x` is a product a
/// relation admits. At an instance that fixes `n` it forms scaled by that
/// value: `3 * x <= 100` is `x <= 33`. At the symbolic instance no integer
/// coefficient states `n`, so it stops at a compiler limit there, and no
/// instance refuses it.
#[test]
fn a_product_with_a_const_generic_factor_forms_or_stops_at_a_limit() {
    let (records, outcome) = records(
        "fn scaled<const n: u64>(x: u64) -> result: u64 pure contract {\n  requires n * x <= 100_u64;\n} {\n  return x;\n}\n\nfn three() -> result: u64 pure {\n  let made = scaled::<3>(x: 5_u64);\n  return made;\n}\n",
    );
    let formed = records
        .iter()
        .filter(|record| record.spelling.contains("n * x <= 100_u64"))
        .map(|record| &record.new)
        .collect::<Vec<_>>();
    let concrete = formed.iter().any(|new| {
        matches!(
            new,
            Ok(Formed::Plain(Relation::Atom(Atom::Compare(atom))))
                if *atom.constant() == Num::from(-33_i128)
                    && matches!(atom.terms(), [(read, Num::Small(1))] if read.root == Root::Parameter(0))
        )
    });
    let symbolic = formed.iter().any(|new| {
        matches!(
            new,
            Err(FormationFailure::Unsupported {
                limit: Limit::SymbolicFactor,
                ..
            })
        )
    });
    let refused = formed
        .iter()
        .any(|new| matches!(new, Err(FormationFailure::Refused { .. })));
    assert!(
        concrete && symbolic && !refused,
        "the instance at n = 3 forms x - 33 <= 0 and the symbolic instance stops at the limit: {formed:?}; the check: {outcome}"
    );
}

/// [REL-1] a generic function's relation at an instance whose const
/// argument is a symbolic operation, `m * 2` passed on by a generic caller,
/// reads that argument's value over the caller's const generic: `n <= 100`
/// at `n = m * 2` is `m <= 50`.
#[test]
fn a_derived_const_argument_forms_its_value() {
    let (records, outcome) = records(
        "fn filled<const n: u64>() -> result: unit pure contract {\n  requires n <= 100_u64;\n} {\n  return unit;\n}\n\nfn doubled<const m: u64>() -> result: unit pure {\n  let made = filled::<m * 2>();\n  return made;\n}\n",
    );
    let atoms = records
        .iter()
        .filter(|record| record.spelling.contains("n <= 100_u64"))
        .filter_map(|record| match &record.new {
            Ok(Formed::Plain(Relation::Atom(Atom::Compare(atom)))) => Some(atom.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(
        atoms.iter().any(|atom| {
            *atom.constant() == Num::from(-50_i128)
                && matches!(
                    atom.terms(),
                    [(read, Num::Small(1))] if matches!(read.root, Root::ConstGeneric(..))
                )
        }),
        "the instance at n = m * 2 forms m - 50 <= 0: {atoms:?}; the check: {outcome}"
    );
}

/// The conformance cases, each a single file or a module program's
/// directory, with any relation written in them.
fn relation_cases() -> Vec<PathBuf> {
    conformance_cases(writes_a_relation)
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

/// A formation's outcome in a few words.
fn outcome(formed: &Result<Formed<Read>, FormationFailure>) -> String {
    match formed {
        Ok(_) => "formed".to_owned(),
        Err(FormationFailure::Refused { reason, .. }) => format!("{reason:?}"),
        Err(FormationFailure::Preceded { rule, .. }) => format!("preceded by {rule}"),
        Err(FormationFailure::Unsupported { limit, .. }) => format!("unsupported {limit:?}"),
        Err(FormationFailure::Untyped { .. }) => "no row takes the operands".to_owned(),
        Err(FormationFailure::Pending(_)) => "PendingSpawnResult".to_owned(),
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

/// The relations the active checker forms that the new formation stops at
/// a compiler limit: by case, a fragment of the relation's spelling, and the
/// limit.
const EXPECTED_LIMITS: [(&str, &str, Limit); 0] = [];

/// [REL-1] the two expressive powers are both kept: every relation the
/// active checker forms, in any conformance case and at any instance, the
/// new formation forms too, except exactly the compiler limits
/// [`EXPECTED_LIMITS`] names. Every relation the new formation forms also
/// forms alike under each other site's environment over the same scope, or
/// is refused there for a name or version that environment does not bind.
/// The test prints the relations the active checker refuses and the new
/// formation forms, those both refuse, and the new formation's
/// compiler-limit stops, for the research record.
#[test]
fn every_relation_the_active_checker_forms_the_new_formation_forms() {
    let cases = relation_cases();
    assert!(cases.len() > 1000, "the corpus is read: {} cases", cases.len());
    // The one shared check of every case; a case that writes no relation
    // records none.
    let cases = super::kernel_corpus::corpus();
    let differences = crate::in_parallel(cases, |case| {
        let mut unlike = Vec::new();
        for record in &case.relations {
            if let Ok(here) = &record.new {
                for (site, elsewhere) in differing_sites(here, &record.elsewhere, at_one_version) {
                    unlike.push(format!(
                        "{}\tunder {site:?}: {}",
                        line(&case.case, record),
                        outcome(elsewhere)
                    ));
                }
            }
        }
        unlike
    });
    let mut lost = Vec::new();
    let mut widened = Vec::new();
    let mut both_refuse = Vec::new();
    let mut unsupported = Vec::new();
    let mut stopped = Vec::new();
    let mut limits_met = [false; EXPECTED_LIMITS.len()];
    let mut unlike: Vec<_> = differences.into_iter().flatten().collect();
    let mut formed = 0_usize;
    for case in cases {
        let path = &case.case;
        for record in &case.relations {
            match (&record.old, &record.new) {
                (OldOutcome::Formed, Ok(_)) => formed += 1,
                (OldOutcome::Formed, Err(FormationFailure::Unsupported { limit, .. })) => {
                    stopped.push(line(path, record));
                    let name = path.file_name().and_then(|name| name.to_str());
                    match EXPECTED_LIMITS.iter().position(|(expected, spelling, expected_limit)| {
                        name == Some(*expected)
                            && record.spelling.contains(spelling)
                            && limit == expected_limit
                    }) {
                        Some(position) => limits_met[position] = true,
                        None => lost.push(line(path, record)),
                    }
                }
                (OldOutcome::Formed, Err(_)) => lost.push(line(path, record)),
                (OldOutcome::Refused(_), Ok(_)) => widened.push(line(path, record)),
                (_, Err(FormationFailure::Unsupported { .. })) => {
                    unsupported.push(line(path, record));
                }
                (OldOutcome::Refused(_), Err(_)) => both_refuse.push(line(path, record)),
                _ => {}
            }
        }
    }
    for (title, list) in [
        ("old refused, new formed", &mut widened),
        ("both refused", &mut both_refuse),
        ("new unsupported", &mut unsupported),
        ("old formed, new unsupported", &mut stopped),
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
    for ((case, spelling, limit), met) in EXPECTED_LIMITS.iter().zip(limits_met) {
        if !met {
            lost.push(format!("{case}\t{spelling}\tno longer stops at {limit:?}"));
        }
    }
    lost.sort();
    lost.dedup();
    // The lost relations come last: a long failure keeps its end.
    assert!(
        lost.is_empty() && unlike.is_empty(),
        "{} relations form otherwise under another site's environment, the first 20:\n{}\n{} relations the active checker forms the new formation does not, beyond the expected limits ({formed} formed by both):\n{}",
        unlike.len(),
        unlike.iter().take(20).cloned().collect::<Vec<_>>().join("\n"),
        lost.len(),
        lost.join("\n")
    );
    assert!(formed > 1000, "the corpus reaches relations: {formed}");
}

/// [OP-16, FN-8] `!=` between two values of one non-integer equality type
/// is value equality's exact Boolean complement, a pure and total row, so a
/// requirement may state it as `fn8-pos-requires-enum-equality` states its
/// `==`. Where the active checker forms such a requirement the new formation
/// forms it too, and not as the equality it complements.
#[test]
fn a_non_integer_disequality_the_active_checker_forms_is_formed() {
    let programs = [
        (
            "enum ClauseEq {\n  ClauseFirst();\n  ClauseSecond();\n}\n\nfn need(left: ClauseEq, right: ClauseEq) -> r: unit pure contract {\n  define differ = left != right;\n  requires differ;\n} {\n  return unit;\n}\n".to_owned(),
            "differ",
        ),
        (contract("a: Bool, b: Bool", "  requires a != b;\n"), "a != b"),
        (format!("{PAIRS}\n{}", contract("p: Pair, q: Pair", "  requires p != q;\n")), "p != q"),
    ];
    for (items, spelling) in &programs {
        let record = record_in(items, spelling);
        assert_eq!(record.old, OldOutcome::Formed, "the active checker forms `{spelling}`");
        assert!(record.new.is_ok(), "`{spelling}` forms: {:?}", record.new);
    }
    let (records, outcome) = records(&contract("a: Bool, b: Bool", "  requires a == b;\n  requires a != b;\n"));
    let formed = |spelling: &str| {
        records
            .iter()
            .find(|record| record.spelling.contains(spelling))
            .unwrap_or_else(|| panic!("`{spelling}` is reached; the check: {outcome}"))
            .new
            .clone()
    };
    let (equal, unequal) = (formed("a == b"), formed("a != b"));
    assert!(equal.is_ok(), "{equal:?}");
    assert_ne!(equal, unequal, "`!=` is the complement of `==`");
}

/// [OP-16, PRE-1] the value equality of two `Option<u64>` values is the
/// equality of their tags and, where the left holds `Some`, the second
/// variant `Option` declares, the equality of the two payloads: a payload
/// part is guarded by the tag of the variant it reads.
#[test]
fn an_option_equality_guards_its_payload_by_the_some_tag() {
    let record = record_in(&contract("o: Option<u64>, p: Option<u64>", "  requires o == p;\n"), "o == p");
    assert_eq!(record.old, OldOutcome::Formed);
    let Relation::And(parts) = plain(&record.new) else {
        panic!("the parts hold together: {:?}", record.new);
    };
    let [tags, payload] = parts.as_slice() else {
        panic!("a tag part and a payload part: {parts:?}");
    };
    let Relation::Atom(Atom::Compare(tags)) = tags else {
        panic!("the tags compare: {tags:?}");
    };
    assert_eq!(tags.op(), CompareOp::Eq);
    assert!(tags.terms().iter().all(|(read, _)| read.steps == [Step::Tag]), "{tags:?}");
    let Relation::Or(alternatives) = payload else {
        panic!("the payload part is guarded: {payload:?}");
    };
    let [Relation::Not(guard), Relation::Atom(Atom::Compare(values))] = alternatives.as_slice() else {
        panic!("not the guard, or the payloads: {alternatives:?}");
    };
    let Relation::Atom(Atom::Compare(guard)) = &**guard else {
        panic!("the guard compares a tag: {guard:?}");
    };
    let [(tag, Num::Small(1))] = guard.terms() else {
        panic!("the guard reads one tag: {guard:?}");
    };
    assert_eq!(tag.root, Root::Parameter(0));
    assert_eq!(tag.steps, [Step::Tag]);
    assert_eq!((guard.op(), guard.constant()), (CompareOp::Eq, &Num::from(-1_i128)), "Some is variant 1: {guard:?}");
    assert!(
        values
            .terms()
            .iter()
            .all(|(read, _)| read.steps == [Step::Payload { variant: 1, field: 0 }]),
        "{values:?}"
    );
}

/// [OP-2] a relation compares mathematical integers, so a negative literal
/// denotes its negative value: `x >= -5_i64` and `x + 5_i64 >= 0_i64` are
/// one atom, and so are `x <= -1_i64` and `x < 0_i64`.
#[test]
fn a_negative_literal_denotes_its_value() {
    let (records, outcome) = records(&contract(
        "x: i64",
        "  requires x >= -5_i64;\n  requires x + 5_i64 >= 0_i64;\n  requires x <= -1_i64;\n  requires x < 0_i64;\n",
    ));
    let formed = |spelling: &str| {
        let record = records
            .iter()
            .find(|record| record.spelling.contains(spelling))
            .unwrap_or_else(|| panic!("`{spelling}` is reached; the check: {outcome}"));
        assert_eq!(record.old, OldOutcome::Formed, "`{spelling}`");
        plain(&record.new).clone()
    };
    assert_eq!(formed("x >= -5_i64"), formed("x + 5_i64 >= 0_i64"));
    assert_eq!(formed("x <= -1_i64"), formed("x < 0_i64"));
}

/// [REL-2] equal terms are merged into one exact coefficient with no bound on
/// its size: each product below is `(2^63 - 1)^2 * x`, which `i128` holds, and
/// their sum `3 * (2^63 - 1)^2 * x` is beyond it.
#[test]
fn a_merged_coefficient_beyond_i128_is_formed() {
    let term = "(x * 9223372036854775807_i64) * 9223372036854775807_i64";
    let record = record_in(
        &contract("x: i64, y: i64", &format!("  requires{term} +{term} +{term} <= y;\n")),
        "<= y",
    );
    let Ok(Formed::Plain(Relation::Atom(Atom::Compare(atom)))) = &record.new else {
        panic!("one comparison: {:?}", record.new);
    };
    assert_eq!(atom.terms().len(), 2, "{atom:?}");
}

/// [OP-16] a Bool formed as a relation, such as a `define` of a comparison,
/// equals a Bool value where both hold or neither does, which is that not
/// exactly one does, and `!=` is the complement of that.
#[test]
fn a_bool_equality_with_a_relation_is_their_equivalence() {
    let (records, outcome) = records(&contract(
        "x: u64, y: u64, flag: Bool",
        "  define lt = x < y;\n  requires lt == flag;\n  requires lt != flag;\n",
    ));
    let formed = |spelling: &str| {
        let record = records
            .iter()
            .find(|record| record.spelling.contains(spelling))
            .unwrap_or_else(|| panic!("`{spelling}` is reached; the check: {outcome}"));
        assert_eq!(record.old, OldOutcome::Formed, "`{spelling}`");
        plain(&record.new).clone()
    };
    let less = Relation::Atom(Atom::Compare(comparison("x: u64, y: u64", "  requires x < y;\n", "x < y")));
    let equal = formed("lt == flag");
    let Relation::Not(differ) = &equal else {
        panic!("not exactly one: {equal:?}");
    };
    let Relation::Xor(sides) = differ.as_ref() else {
        panic!("not exactly one: {equal:?}");
    };
    let [left, right] = sides.as_ref();
    assert_eq!(*left, less, "the define reads as its comparison");
    let Relation::Atom(Atom::Compare(flag)) = right else {
        panic!("the flag holds where its tag is True's: {right:?}");
    };
    let [(tag, Num::Small(1))] = flag.terms() else {
        panic!("one tag: {flag:?}");
    };
    assert_eq!((tag.root.clone(), tag.steps.as_slice()), (Root::Parameter(2), [Step::Tag].as_slice()));
    assert_eq!(formed("lt != flag"), Relation::Not(Box::new(equal)));
}

/// [RANGE-1, OP-2] a range binder ranges over its endpoints' integer type,
/// so a call over it selects its row at that type: `iand(k, 1_u64)` with
/// `k in 0_u64..d^.len` is the `iand` term at u64 over the binder. The
/// active checker's range path refuses a call in a range term, so this is a
/// relation the new formation forms more widely.
#[test]
fn a_range_binder_has_its_endpoints_type() {
    let record = record_in(
        "fn keep(d: &Slots<u64, 4>) -> r: unit reads(d) contract {\n  requires forall odd(k in 0_u64..d^.len): d^[k] == iand(k, 1_u64);\n} {\n  return unit;\n}\n",
        "forall odd(k in 0_u64..d^.len)",
    );
    let [Relation::Atom(Atom::Compare(conclusion))] = conclusions(&record.new) else {
        panic!("one comparison: {:?}", record.new);
    };
    let parity = conclusion
        .terms()
        .iter()
        .find_map(|(read, _)| match &read.root {
            Root::Apply(application) => Some((**application).clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("an application term: {conclusion:?}"));
    assert_eq!(parity.row.family, "iand");
    assert_eq!(parity.row.types, [CheckedType::Integer(IntegerType::U64)]);
    assert!(
        matches!(parity.operands[0].terms.as_slice(), [(read, Num::Small(1))] if read.root == Root::Bound(0)),
        "the binder is the first operand: {parity:?}"
    );
    assert_eq!(parity.operands[1], Linear::constant(1));
}

/// [REL-4, OP-16] a range clause's guard or conclusion holds where its own
/// reads are defined, while the draft defines `!=` of two values as the
/// complement of their equality [REL-1]. A negated value equality of
/// `Option<u32>` values, whose payload reads are defined only where a side is
/// `Some`, cannot be stated as one such conclusion, so it stops at a
/// compiler limit, as a conclusion and as a guard. The same `!=` in a
/// requirement is the complement of the equality, and forms.
#[test]
fn a_range_disequality_of_payload_values_stops_at_a_limit() {
    let slots = "a: &Slots<Option<u32>, 4>, b: &Slots<Option<u32>, 4>";
    for clause in [
        "forall unlike(k in 0_u64..a^.len): a^[k] != b^[k]",
        "forall unlike(k in 0_u64..a^.len) when a^[k] != b^[k]: a^.len <= 4_u64",
    ] {
        let record = record_in(&contract(slots, &format!("  requires {clause};\n")), "forall unlike(k in 0_u64..a^.len)");
        assert!(
            matches!(
                record.new,
                Err(FormationFailure::Unsupported {
                    limit: Limit::RangePayloadDisequality,
                    ..
                })
            ),
            "{clause}: {:?}",
            record.new
        );
    }
    let plain = record_in(&contract("a: Option<u32>, b: Option<u32>", "  requires a != b;\n"), "a != b");
    assert!(
        matches!(plain.new, Ok(Formed::Plain(Relation::Not(_)))),
        "the complement of the equality: {:?}",
        plain.new
    );
}

/// The modules below `std` whose interface appendix B states, by its
/// markers "`std::<module>`, the record `<module>/module.wfm`:".
fn appendix_b_modules() -> Vec<String> {
    let appendix = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../spec/next/kernel-appendix.md"),
    )
    .expect("the draft appendix reads");
    appendix
        .lines()
        .filter_map(|line| {
            let module = line.strip_prefix("`std::")?.split('`').next()?;
            line.ends_with(&format!("the record `{module}/module.wfm`:"))
                .then(|| module.to_owned())
        })
        .collect()
}

/// The functions of a `std` module's interface record that write a
/// `requires` or an `ensures` clause.
fn contract_bearing_functions(module: &str) -> Vec<String> {
    let record = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../lib/std/{module}/module.wfm")),
    )
    .expect("a std module record reads");
    let mut found = Vec::new();
    let mut current = None;
    for line in record.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed
            .strip_prefix("public fn ")
            .or_else(|| trimmed.strip_prefix("fn "))
        {
            current = rest
                .split(['(', '<'])
                .next()
                .map(|name| name.trim().to_owned());
        }
        if (trimmed.starts_with("requires ") || trimmed.starts_with("ensures "))
            && let Some(name) = &current
            && !found.contains(name)
        {
            found.push(name.clone());
        }
    }
    found
}

/// [PRE-2, REL-1] the host declaration shape: every contract of a function
/// that appendix B's modules declare forms under the new relation language,
/// with no refusal and no compiler limit. A program naming one function of
/// each module has the active checker check that module's interface record,
/// and each contract-bearing function there must have formed relations.
/// That a host signature writes its effects, uses ordinary types and is
/// named by no core rule is held elsewhere: by the grammar and the ordinary
/// module rules, by TYPE-12 giving every type a row through its class, and
/// by `.github/check-spec-next.py`.
#[test]
fn every_host_contract_forms_under_the_new_relation_language() {
    let modules = appendix_b_modules();
    assert_eq!(modules.len(), 6, "appendix B states six modules: {modules:?}");
    let mut missing = Vec::new();
    let mut refused = Vec::new();
    let mut functions = 0_usize;
    for module in &modules {
        let bearing = contract_bearing_functions(module);
        let Some(first) = bearing.first() else {
            continue;
        };
        functions += bearing.len();
        // The alias joins the program's alias group, which FORM-2 writes
        // with no blank line inside it.
        let source = format!(
            "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\nalias anchor = std::{module}::{first};\n\nfn main() -> status: ExitStatus pure {{\n  return exit_status(code: 0_u8);\n}}\n"
        );
        let recording = Recording::start();
        let checked = check(
            &[SourceInput::new("host.wf", source.as_bytes())],
            CompilerLimits::default(),
        );
        let records = recording.finish();
        assert!(
            checked.is_ok(),
            "the program naming std::{module} checks: {}",
            checked.err().map(|failure| failure.to_string()).unwrap_or_default()
        );
        for function in &bearing {
            let own = records
                .iter()
                .filter(|record| {
                    record.home.as_ref().is_some_and(|(home, name)| home == module && name == function)
                })
                .collect::<Vec<_>>();
            if own.is_empty() {
                missing.push(format!("std::{module}::{function}"));
            }
            for record in own {
                if record.new.is_err() {
                    refused.push(format!(
                        "std::{module}::{function}\t{:?}\t{}\t{}",
                        record.site,
                        outcome(&record.new),
                        record.spelling.replace('\n', " ")
                    ));
                }
            }
        }
    }
    assert!(functions > 10, "the host modules write contracts: {functions}");
    assert!(
        missing.is_empty() && refused.is_empty(),
        "contract-bearing host functions with no formed relation: {missing:?}\nhost relations the new formation does not form:\n{}",
        refused.join("\n")
    );
}

/// [REL-1, OP-16] `!=` of two Bools in a range conclusion is the complement
/// of their equality, one conclusion, since a Bool has no payload part. The
/// active checker refuses it (`range1-neg-equality-bool-disequality`).
#[test]
fn a_range_disequality_of_two_bools_is_formed() {
    let record = record_in(
        "struct Entry {\n  first: Bool;\n  second: Bool;\n}\n\nfn inspect(rows: &[Entry]) -> result: unit pure contract {\n  requires forall observed(k in 0_u64..rows^.len): rows^[k].first != rows^[k].second;\n} {\n  return unit;\n}\n",
        "forall observed(k in 0_u64..rows^.len)",
    );
    assert!(matches!(record.old, OldOutcome::Refused(_)), "{:?}", record.old);
    assert!(
        matches!(conclusions(&record.new), [Relation::Not(_)]),
        "the complement of the equality: {:?}",
        record.new
    );
}

const INSTRUCTIONS: &str = "enum Instr {\n  Jump(t: u64);\n  Branch(t: u64, c: u64);\n  Halt();\n}\n";

/// [REL-5] the conditions the formation judges on the relation alone: a
/// range clause binds at most two variables and no conclusion reads two
/// variants of one element, or one its guards exclude (condition 5); a type
/// invariant reads its binder (condition 4). The active checker refuses each
/// at the same relation; before these conditions the formation formed them.
#[test]
fn a_relation_failing_a_condition_of_its_own_is_refused() {
    let follow = |clause: &str| {
        format!("{INSTRUCTIONS}\nfn follow(code: &Box<Slots<Instr>>, pc: u64) -> r: u64 reads(code) contract {{\n  requires pc < code^.inner.len;\n  requires {clause};\n}} {{\n  return pc;\n}}\n")
    };
    let cases = [
        (
            "fn cube(cells: &[u64]) -> result: unit reads(cells) contract {\n  requires forall all(a in 0_u64..cells^.len, b in 0_u64..cells^.len, c in 0_u64..cells^.len): cells^[a] + cells^[b] >= cells^[c];\n} {\n  return unit;\n}\n".to_owned(),
            "forall all(",
            "ManyBinders",
        ),
        (
            follow("forall order(j in 0_u64..code^.inner.len): code^.inner[j].Jump.t < code^.inner[j].Branch.t"),
            "forall order(",
            "ConflictingVariants",
        ),
        (
            follow("forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is Jump: code^.inner[j].Branch.t < code^.inner.len"),
            "forall targets(",
            "ConflictingVariants",
        ),
        (
            follow("forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is not Jump: code^.inner[j].Jump.t < code^.inner.len"),
            "forall targets(",
            "ConflictingVariants",
        ),
        (
            "struct Pair {\n  first: u64;\n  second: u64;\n  invariant trivial(pair): 1_u64 <= 2_u64;\n}\n".to_owned(),
            "1_u64 <= 2_u64",
            "BinderUnread",
        ),
    ];
    for (items, spelling, reason) in &cases {
        let record = record_in(items, spelling);
        assert!(matches!(record.old, OldOutcome::Refused(_)), "{items}: {:?}", record.old);
        assert_eq!(outcome(&record.new), *reason, "{items}");
    }
    // The same clauses with one variant per conclusion, and guards that
    // admit the variant read, form.
    for clause in [
        "forall order(j in 0_u64..code^.inner.len): code^.inner[j].Jump.t < code^.inner.len, code^.inner[j].Branch.t < code^.inner.len",
        "forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is Jump: code^.inner[j].Jump.t < code^.inner.len",
        "forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is not Jump: code^.inner[j].Branch.t < code^.inner.len",
    ] {
        let record = record_in(&follow(clause), "forall ");
        assert!(record.new.is_ok(), "{clause}: {:?}", record.new);
    }
}

/// Each reason a relation is not formed fails the condition of [REL-5] it
/// names in the payload: 1 for a value or step the relation language does
/// not have, 2 for a version, variant or equality the value's type does not
/// give, 4 for a type invariant that does not read its binder, and 5 for the
/// shape of a range clause.
#[test]
fn each_refusal_names_the_condition_it_fails() {
    for reason in Refusal::ALL {
        let condition = match reason {
            Refusal::Product
            | Refusal::NotAValue
            | Refusal::NotAnInteger
            | Refusal::NotARelation
            | Refusal::BareTruth
            | Refusal::RelationAsValue
            | Refusal::TooManyNodes
            | Refusal::NoSuchStep
            | Refusal::UnboundRoot | Refusal::PendingSpawnResult => 1,
            Refusal::NoTwoVersions | Refusal::NotAVariant | Refusal::NotAnEqualityType => 2,
            Refusal::BinderUnread => 4,
            Refusal::ManyBinders | Refusal::ConflictingVariants => 5,
        };
        assert_eq!(reason.condition(), condition, "{reason:?}");
    }
}
