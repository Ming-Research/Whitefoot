//! [DIAG-3] The request that deletes redundant source, driven by judges that
//! stand in for the new checker until it reports redundant rejections, and
//! the pins of the redundant repairs [DIAG-5] with the sources their words
//! direct.
//!
//! The active judge reads the active checker's one rejection: a decided
//! condition [OP-5], a redundant `use` block [PRF-1], or a covered or
//! unexhibited effect-row entry [EFF-1, EFF-2] becomes the repair the new
//! checker gives, its unreachable statements read from the kernel's
//! structure of the function; any other rejection stops the request. Its
//! limit: the active checker reports one rejection per check, so a round
//! deletes one form, and a rejection that is not redundant and that the
//! active checker ranks after a redundant one stops the request a round
//! later. The new checker removes the limit when it supplies the judgment.
//!
//! Each expected output is written by hand from its rejected source.

use std::path::PathBuf;

use super::{CompilationFailureKind, CompilerLimits, check};
use crate::diagnostic_repairs::redundant::{RedundantWords, redundant_fix};
use crate::driver::redundant_deletion::{Carried, Judgment, Outcome, Span, apply, delete_redundant};
use crate::driver::{CompilationFailure, canonical_syntax, check_under};
use crate::semantic::kernel::certificate::Outcome as Certificate;
use crate::semantic::kernel::certificate::rejection::Alternative;
use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::redundancy::{self, Change, Deletion, Repair, entry_deletion};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;
use crate::syntax::NodeId;
use crate::syntax::grammar::Production;
use crate::syntax::views::SyntaxView;
use crate::{CanonicalSyntaxUnit, NodePath, RuleSet, SourceBundle, SourceInput};

mod calls;
mod delays;
mod joins;
mod left_forms;

type Check<'c> = &'c dyn Fn(&[SourceInput<'_>]) -> Result<(), CompilationFailure>;

fn limits() -> CompilerLimits {
    CompilerLimits::default()
}

fn program(inputs: &[SourceInput<'_>]) -> Result<(), CompilationFailure> {
    check(inputs, limits())
}

/// The unit the active checker checks `inputs` as, whose node paths the
/// kernel's records name.
pub(super) fn checker_unit(inputs: &[SourceInput<'_>]) -> CanonicalSyntaxUnit {
    let bundle = SourceBundle::with_prelude_under(inputs, limits().source, RuleSet::Active).expect("a bundle");
    canonical_syntax(&bundle, limits(), false).expect("canonical syntax")
}

pub(super) fn span_of(view: &SyntaxView<'_>, path: &NodePath) -> Span {
    let node = view.node_with_path(path).expect("a node at the path");
    let coordinate = view.coordinate(node).expect("an extent");
    Span {
        source: coordinate.source().ordinal() as usize,
        start: usize::try_from(coordinate.start().value()).expect("an offset"),
        end: usize::try_from(coordinate.end().value()).expect("an offset"),
    }
}

/// Every node of the source `source` of `inputs`: its production, extent
/// and bytes, parents first.
fn syntax_nodes(inputs: &[SourceInput<'_>], source: usize) -> Vec<(Production, Span, Vec<u8>)> {
    let bundle = SourceBundle::with_limits(&inputs[source..=source], limits().source).expect("a bundle");
    let unit = canonical_syntax(&bundle, limits(), false).expect("canonical syntax");
    let view = SyntaxView::new(&unit).expect("a view");
    let mut stack: Vec<NodeId> = vec![view.root()];
    let mut found = Vec::new();
    while let Some(node) = stack.pop() {
        stack.extend(view.children(node).expect("children").iter().rev().copied());
        // A node that covers no source bytes has no extent.
        let Ok(coordinate) = view.coordinate(node) else {
            continue;
        };
        let (start, end) = (coordinate.start().value() as usize, coordinate.end().value() as usize);
        found.push((
            view.production(node).expect("a production"),
            Span { source, start, end },
            inputs[source].bytes()[start..end].to_vec(),
        ));
    }
    found
}

/// The span of the innermost node of `production` in the source `source`
/// of `inputs` that starts at the first occurrence of `text`.
fn node_at(inputs: &[SourceInput<'_>], source: usize, text: &str, production: Production) -> Span {
    let start = inputs[source]
        .bytes()
        .windows(text.len())
        .position(|window| window == text.as_bytes())
        .unwrap_or_else(|| panic!("{text} is in the source"));
    syntax_nodes(inputs, source)
        .into_iter()
        .filter(|(found, span, _)| *found == production && span.start == start)
        .map(|(_, span, _)| span)
        .next_back()
        .unwrap_or_else(|| panic!("a {production:?} starts at {text}"))
}

/// The repair that deletes the test whose condition or link is at `site`,
/// keeping `keep`'s branch, with the statements the kernel's structure of
/// its function says the deletion leaves unreachable.
fn test_repair(inputs: &[SourceInput<'_>], check: Check<'_>, site: Span, keep: bool) -> Repair<Span> {
    let states = Recording::keeping_all();
    let _ = check(inputs);
    let (_, kept) = states.finish();
    let unit = checker_unit(inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    for form in &kept {
        for condition in redundancy::conditions(&form.form, &form.function) {
            let link = span_of(&view, &condition.link);
            if span_of(&view, &condition.site) != site && link != site {
                continue;
            }
            let deletion = if condition.value {
                Deletion::ResolveValueIf { link, keep }
            } else {
                Deletion::RemoveTest { link, keep }
            };
            let mut state = form.state().expect("the state forms");
            return Repair {
                deletion,
                then_unreachable: redundancy::then_unreachable(&form.form, &condition, keep)
                    .iter()
                    .map(|path| span_of(&view, path))
                    .collect(),
                one_a_round: !form.function.waiting.context_awaits.is_empty(),
                changes: redundancy::changes(&mut state, &form.form, &form.function, &condition, keep)
                    .expect("the released types are declared"),
            };
        }
    }
    panic!("a condition at {site:?}")
}

/// The nodes of `productions` whose extent holds `at` in the source
/// `source`, innermost first.
fn enclosing(inputs: &[SourceInput<'_>], source: usize, at: usize, productions: &[Production]) -> Vec<(Span, Vec<u8>)> {
    let mut found = syntax_nodes(inputs, source)
        .into_iter()
        .filter(|(production, span, _)| productions.contains(production) && span.start <= at && at <= span.end)
        .map(|(_, span, bytes)| (span, bytes))
        .collect::<Vec<_>>();
    found.reverse();
    found
}

/// The quoted texts of the list field `label` of a rejection's payload.
fn listed(failure: &CompilationFailure, label: &str) -> Vec<String> {
    let detail = failure.detail();
    let Some(line) = detail.lines().find_map(|line| line.trim().strip_prefix(&format!("{label}: "))) else {
        return Vec::new();
    };
    line.split('"').skip(1).step_by(2).map(str::to_owned).collect()
}

/// The repairs the active checker's rejection of `inputs` stands for, or
/// the rejection itself where it is not redundant.
fn active(inputs: &[SourceInput<'_>], check: Check<'_>) -> Judgment {
    let Err(failure) = check(inputs) else {
        return Judgment {
            redundant: Vec::new(),
            other: None,
        };
    };
    let redundant = redundant_repairs(inputs, check, &failure);
    if redundant.is_empty() {
        Judgment {
            redundant,
            other: Some(failure),
        }
    } else {
        Judgment { redundant, other: None }
    }
}

fn redundant_repairs(inputs: &[SourceInput<'_>], check: Check<'_>, failure: &CompilationFailure) -> Vec<Repair<Span>> {
    let (Some(coordinate), Some(location)) = (failure.source_coordinate(), failure.location()) else {
        return Vec::new();
    };
    // A module program's check numbers the sources of each module's check on
    // their own, so the rejected source is found by its path.
    let Some(source) = inputs.iter().position(|input| input.display_path() == location.path()) else {
        return Vec::new();
    };
    let site = Span {
        source,
        start: coordinate.start().value() as usize,
        end: coordinate.end().value() as usize,
    };
    match (failure.rule_id(), failure.kind_name()) {
        (Some("OP-5"), Some("RedundantCondition")) => {
            vec![test_repair(inputs, check, site, failure.detail().contains("decided: True"))]
        }
        (Some("PRF-1"), Some("UndischargedSourceProof")) if failure.detail().contains("RedundantUseBlock") => {
            let found = enclosing(inputs, site.source, site.start, &[Production::InvariantStmt]);
            vec![entry_like(Deletion::RemoveUseBlock { invariant: found[0].0 })]
        }
        (Some("EFF-1"), Some("SubsumedEffectEntry")) => {
            let found = enclosing(inputs, site.source, site.start, &[Production::Effect]);
            vec![entry_deletion(found[0].0, Some(String::new())).repair]
        }
        (Some("EFF-2"), Some("EffectMismatch")) if listed(failure, "missing").is_empty() => {
            // The rejection is at the function's own row, so an entry of a
            // function parameter's row [GRAM-2] is not among its entries.
            let extra = listed(failure, "extra");
            syntax_nodes(inputs, site.source)
                .into_iter()
                .filter(|(production, span, bytes)| {
                    *production == Production::Effect
                        && site.start <= span.start
                        && span.end <= site.end
                        && extra.iter().any(|entry| entry.as_bytes() == bytes.as_slice())
                })
                .map(|(_, span, _)| entry_deletion(span, None).repair)
                .collect()
        }
        _ => Vec::new(),
    }
}

fn entry_like(deletion: Deletion<Span>) -> Repair<Span> {
    Repair {
        deletion,
        then_unreachable: Vec::new(),
        changes: Vec::new(),
        one_a_round: false,
    }
}

/// Runs the request with the active judge.
fn request(inputs: &[SourceInput<'_>], check: Check<'_>) -> Outcome {
    delete_redundant(inputs, limits(), &mut |current| active(current, check)).expect("the request runs")
}

fn one(name: &str, bytes: &[u8]) -> Outcome {
    request(&[SourceInput::new(name, bytes)], &program)
}

fn case(id: &str) -> Vec<u8> {
    std::fs::read(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf")))
        .unwrap_or_else(|_| panic!("{id} reads"))
}

fn text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).expect("UTF-8")
}

/// The statement an unreachable-statement rejection that stopped the
/// request names, read from the written source at its coordinate.
fn unreachable_at(outcome: &Outcome) -> Option<String> {
    let rejection = outcome.rejection.as_ref()?;
    if rejection.kind_name() != Some("UnreachableStatement") {
        return None;
    }
    let coordinate = rejection.source_coordinate()?;
    let bytes = &outcome.sources[coordinate.source().ordinal() as usize];
    let start = coordinate.start().value() as usize;
    let line = text(&bytes[start..]).lines().next()?;
    Some(line.to_owned())
}

const ALIASES: &str = "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\n";
const MAIN: &str = "\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n";

fn with_main(items: &str) -> String {
    format!("{ALIASES}{items}{MAIN}")
}

/// [DIAG-3, OP-5] a condition refuted with no `else` goes with its whole
/// statement in one round, and the result is accepted.
#[test]
fn a_refuted_test_is_deleted_whole() {
    let outcome = one("op5-neg-redundant-refuted.wf", &case("op5-neg-redundant-refuted"));
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn choose(x: u64) -> r: u64 pure contract {\n  requires 8_u64 <= x;\n} {\n  doc \"The requirement refutes the condition.\";\n  return x;\n}\n\nfn main() -> status: ExitStatus pure {\n  doc \"The checker judges every body.\";\n  return exit_status(code: 0_u8);\n}\n"
    );
    assert!(outcome.unreachable.is_empty());
    assert_eq!(outcome.unread, Some(Vec::new()));
}

/// [DIAG-3, PRF-1] a redundant certificate's steps and braces go, and the
/// invariant ends with `;`.
#[test]
fn a_redundant_certificate_is_deleted() {
    let outcome = one("prf1-neg-redundant-use-block.wf", &case("prf1-neg-redundant-use-block"));
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn retain(value: u64, limit: u64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  invariant upper_bound: value <= limit;\n  return unit;\n}\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n"
    );
}

/// [DIAG-3, PRF-1] the deletion five cases' repairs name: each original
/// with its certificate deleted is its `-certificate-deleted` case's source,
/// whose `doc` line alone was rewritten.
#[test]
fn the_certificates_the_ready_lines_delete_are_deleted() {
    for (original, deleted, invariant) in [
        ("ent5-neg-header-frozen-flat", "ent5-pos-header-frozen-flat", "invariant third:"),
        ("ent5-neg-header-frozen-nested", "ent5-pos-header-frozen-nested", "invariant third:"),
        ("ent5-neg-header-frozen-nested-release", "ent5-pos-header-frozen-nested-release", "invariant third:"),
        ("ent5-pos-header-real-boundary", "ent5-pos-header-real-boundary", "invariant third:"),
        (
            "msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted",
            "msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted",
            "invariant total_bound:",
        ),
    ] {
        let bytes = case(original);
        let inputs = [SourceInput::new("case.wf", &bytes)];
        let invariant = node_at(&inputs, 0, invariant, Production::InvariantStmt);
        let applied = apply(
            &inputs,
            &[entry_like(Deletion::RemoveUseBlock { invariant })],
            Carried::Deletion,
            limits(),
        )
        .expect("the deletion applies");
        assert!(applied.unreachable.is_empty() && applied.undeleted.is_empty());
        let written = applied.sources;
        let ready = std::fs::read(
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join(format!("../tests/conformance/next/cases/{deleted}-certificate-deleted.wf")),
        )
        .expect("the case without the certificate reads");
        // That case rewrote `doc` lines and nothing else of
        // the original but the certificate: each takes back the original's
        // `doc` line in the same order.
        let mut original_docs = text(&bytes).lines().filter(|line| line.trim_start().starts_with("doc "));
        let expected = text(&ready)
            .lines()
            .map(|line| {
                if line.trim_start().starts_with("doc ") {
                    original_docs.next().expect("as many doc lines")
                } else {
                    line
                }
            })
            .map(|line| format!("{line}\n"))
            .collect::<String>();
        assert_eq!(text(&written[0]), expected, "{original}");
    }
}

/// [DIAG-3, OP-5, FN-11] each early-return pair: the round that keeps the
/// `return` is written, the statement after it is listed and not deleted,
/// and the next judgment stops the request with the unreachable statement,
/// which the draft numbers [FN-11] and the active checker, the test's
/// judge, reports under its own [FN-1].
#[test]
fn a_kept_return_leaves_its_continuation_listed() {
    // Decided by the active checker.
    let outcome = one("op5-neg-redundant-proved.wf", &case("op5-neg-redundant-proved"));
    assert_eq!(outcome.rounds, 1);
    assert_eq!(unreachable_at(&outcome), Some("return 0_u64;".to_owned()));
    assert_eq!(outcome.unreachable, vec!["op5-neg-redundant-proved.wf: return 0_u64;".to_owned()]);
    assert_eq!(
        text(&outcome.sources[0]),
        "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  doc \"The requirement proves the condition.\";\n  return x;\n  return 0_u64;\n}\n\nfn main() -> status: ExitStatus pure {\n  doc \"The checker judges every body.\";\n  return exit_status(code: 0_u8);\n}\n"
    );
    // Accepted by the active checker; the deletion their ledger lines name.
    for (id, condition, kept) in [
        ("op5-pos-redundant-explicit-use-needed", "if abc <= capabc {", "    return 1_u64;\n"),
        ("op5-pos-redundant-comparison-transport", "if m <= n {", "    return 1_u64;\n"),
    ] {
        let bytes = case(id);
        let inputs = [SourceInput::new("case.wf", &bytes)];
        let link = node_at(&inputs, 0, condition, Production::IfStmt);
        let named = test_repair(&inputs, &program, link, true);
        let mut first = Some(named);
        let outcome = delete_redundant(&inputs, limits(), &mut |current| match first.take() {
            Some(repair) => Judgment {
                redundant: vec![repair],
                other: None,
            },
            None => active(current, &program),
        })
        .expect("the request runs");
        assert_eq!(outcome.rounds, 1, "{id}");
        assert!(unreachable_at(&outcome).is_some_and(|at| at.starts_with("return ")), "{id}");
        assert_eq!(outcome.unreachable.len(), 1, "{id}: {:?}", outcome.unreachable);
        let original = text(&bytes);
        let test_start = original.find(&format!("  {condition}")).expect("the test");
        let test_end = test_start + original[test_start..].find("\n  }\n").expect("its end") + "\n  }\n".len();
        let expected = format!("{}{}{}", &original[..test_start], kept.replacen("    ", "  ", 1), &original[test_end..]);
        assert_eq!(text(&outcome.sources[0]), expected, "{id}");
    }
}

/// [DIAG-3, OP-5, GRAM-6] a later link of a chain decided true becomes the
/// chain's final `else`, and one decided false leaves the chain.
#[test]
fn a_decided_later_link_is_deleted_from_its_chain() {
    let held = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    return 2_u64;\n  } else {\n    return 3_u64;\n  }\n}\n",
    );
    let outcome = one("held.wf", held.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else {\n    return 2_u64;\n  }\n}\n")
    );
    let refuted = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x >= 9_u64 {\n    return 2_u64;\n  } else {\n    return 3_u64;\n  }\n}\n",
    );
    let outcome = one("refuted.wf", refuted.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else {\n    return 3_u64;\n  }\n}\n")
    );
}

/// [DIAG-3, OP-5, GRAM-7] a later link of a value `if` chain is deleted as
/// a statement chain's later link is, not as an `if` statement its branch
/// holds: decided true it becomes the chain's final `else`, decided false
/// it leaves the chain.
#[test]
fn a_decided_later_link_of_a_value_chain_is_deleted_from_its_chain() {
    let held = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 2_u64 {\n    give 1_u64;\n  } else if x < 9_u64 {\n    if x == 3_u64 {\n      return 7_u64;\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
    );
    let outcome = one("held.wf", held.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 2_u64 {\n    give 1_u64;\n  } else {\n    if x == 3_u64 {\n      return 7_u64;\n    }\n    give 2_u64;\n  }\n  return selected;\n}\n")
    );
    let refuted = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 2_u64 {\n    give 1_u64;\n  } else if x >= 9_u64 {\n    if x == 3_u64 {\n      return 7_u64;\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
    );
    let outcome = one("refuted.wf", refuted.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 2_u64 {\n    give 1_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n")
    );
}

/// [FN-11, GIVE-1] a later link of a value `if` chain whose kept branch and
/// every earlier selected branch return stands for the whole `let`, so the
/// statement after the `let` is listed as left unreachable.
#[test]
fn a_returning_later_link_of_a_value_chain_lists_the_statement_after_its_let() {
    let source = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    return 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
    );
    let outcome = one("chain.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert_eq!(outcome.unreachable, vec!["chain.wf: return selected;".to_owned()]);
}

/// [DIAG-3, OP-5, GIVE-1] a decided value `if`: the kept branch's
/// statements before its `give` go before the `let`, which binds the
/// delivered value.
#[test]
fn a_decided_value_if_binds_its_delivery() {
    let source = with_main(
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x != 0_u64;\n} {\n  let selected = if x != 0_u64 {\n    let kept = x;\n    give kept;\n  } else {\n    give 1_u64;\n  }\n  return selected;\n}\n",
    );
    let outcome = one("value.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(
        text(&outcome.sources[0]),
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x != 0_u64;\n} {\n  let kept = x;\n  let selected = kept;\n  return selected;\n}\n")
    );
}

/// A module program written to a scratch directory, with its graph.
fn module_program(name: &str, files: &[(&str, &str)]) -> (crate::ModuleGraph, Vec<crate::ModuleSourceFile>) {
    let root = std::env::temp_dir().join(format!("wf-redundant-deletion-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (path, bytes) in files {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
        std::fs::write(&path, bytes).expect("a file");
    }
    let graph = crate::form_module_program_graph(&root.join("modules.wfg"), limits()).expect("a graph");
    let sources = crate::discover_module_sources(&root, &graph).expect("the sources");
    let _ = std::fs::remove_dir_all(&root);
    (graph, sources)
}

/// [DIAG-3, EFF-2, MOD-7] an entry no access exhibits goes from the
/// definition's row and from the row of its interface declaration, and from
/// no row of another module's function of the same name.
#[test]
fn an_unexhibited_entry_goes_from_both_rows() {
    let (graph, sources) = module_program(
        "unexhibited",
        &[
            ("modules.wfg", "pkg::others: [];\npkg::pairs: [];\npkg: [pkg::others, pkg::pairs, std::process];\n\nentry main = pkg::main;\n"),
            ("module.wfm", "alias ExitStatus = std::process::ExitStatus;\n\npublic fn main() -> status: ExitStatus pure doc \"Runs the program.\";\n"),
            ("main.wf", "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n"),
            ("others/module.wfm", "public struct Pair {\n  public readonly first: u64;\n  public readonly second: u64;\n}\n\npublic fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) doc \"The distance from one pair's first to the other's second.\";\n"),
            ("others/others.wf", "fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) {\n  let a = p^.first;\n  let b = q^.second;\n  let d = b +wrap a;\n  return d;\n}\n"),
            ("pairs/module.wfm", "public struct Pair {\n  public readonly first: u64;\n  public readonly second: u64;\n}\n\npublic fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) doc \"The distance from first to second.\";\n"),
            ("pairs/pairs.wf", "fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) {\n  let a = p^.first;\n  let b = p^.second;\n  let d = b +wrap a;\n  return d;\n}\n"),
        ],
    );
    let inputs = sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    let check = |inputs: &[SourceInput<'_>]| crate::check_module_program(&graph, inputs, limits());
    let outcome = request(&inputs, &check);
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    for (index, source) in sources.iter().enumerate() {
        let path = &source.logical_path;
        let written = text(&outcome.sources[index]);
        if path.ends_with("pairs/module.wfm") {
            assert!(written.contains("-> result: u64 reads(p) doc"), "{written}");
        } else if path.ends_with("pairs/pairs.wf") {
            assert!(written.contains("-> result: u64 reads(p) {"), "{written}");
        } else {
            assert_eq!(written.as_bytes(), source.bytes.as_slice(), "{path}");
        }
    }
}

/// [DIAG-3, EFF-1, MOD-7] a covered entry goes from the row it is judged in
/// and from the row of the corresponding declaration, as its repair's words
/// direct, and the module program is then accepted.
#[test]
fn a_covered_entry_goes_from_both_rows() {
    let (graph, sources) = module_program(
        "covered",
        &[
            ("modules.wfg", "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry main = pkg::main;\n"),
            ("module.wfm", "alias ExitStatus = std::process::ExitStatus;\n\npublic fn main() -> status: ExitStatus pure doc \"Runs the program.\";\n"),
            ("main.wf", "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n"),
            ("pairs/module.wfm", "public struct Pair {\n  public readonly first: u64;\n  public readonly second: u64;\n}\n\npublic fn total(p: &Pair) -> result: u64 reads(p), reads(p.first) doc \"The sum of both fields.\";\n"),
            ("pairs/pairs.wf", "fn total(p: &Pair) -> result: u64 reads(p), reads(p.first) {\n  let a = p^.first;\n  let b = p^.second;\n  let d = b +wrap a;\n  return d;\n}\n"),
        ],
    );
    let inputs = sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    let check = |inputs: &[SourceInput<'_>]| crate::check_module_program(&graph, inputs, limits());
    let outcome = request(&inputs, &check);
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    for (index, source) in sources.iter().enumerate() {
        let path = &source.logical_path;
        let written = text(&outcome.sources[index]);
        if path.ends_with("pairs/module.wfm") {
            assert!(written.contains("-> result: u64 reads(p) doc"), "{written}");
        } else if path.ends_with("pairs/pairs.wf") {
            assert!(written.contains("-> result: u64 reads(p) {"), "{written}");
        } else {
            assert_eq!(written.as_bytes(), source.bytes.as_slice(), "{path}");
        }
    }
}

/// [DIAG-3] rounds repeat until nothing redundant is left: deleting the
/// outer test leaves the inner one, which the next round deletes.
#[test]
fn rounds_repeat_until_nothing_redundant_is_left() {
    let source = with_main(
        "fn choose(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  if x < 9_u64 {\n    if x < 10_u64 {\n      set y = 1_u64;\n    }\n  }\n  return y;\n}\n",
    );
    let outcome = one("nested.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 2);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    let expected = with_main(
        "fn choose(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  set y = 1_u64;\n  return y;\n}\n",
    );
    assert_eq!(text(&outcome.sources[0]), expected);
    let again = one("nested.wf", expected.as_bytes());
    assert_eq!(again.rounds, 0, "a second run changes nothing");
    assert!(again.rejection.is_none());
    assert_eq!(again.sources[0], expected.as_bytes());
}

/// [DIAG-3] a rejection that is not redundant before any deletion writes
/// nothing and is reported.
#[test]
fn a_rejection_before_any_deletion_writes_nothing() {
    let source = with_main(
        "fn choose(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 9_u64 {\n    return missing;\n  }\n  return x;\n}\n",
    );
    let outcome = one("unresolved.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 0);
    let rejection = outcome.rejection.expect("a rejection");
    assert_eq!(rejection.kind(), CompilationFailureKind::Source);
    assert_ne!(rejection.rule_id(), Some("OP-5"));
    assert_eq!(outcome.sources[0], source.as_bytes());
}

/// [DIAG-3] a `let` only the deleted test read is listed and kept.
#[test]
fn a_let_left_unread_is_listed() {
    let source = with_main(
        "fn choose(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let limit = 9_u64;\n  let y = x;\n  if x < limit {\n    set y = 1_u64;\n  }\n  return y;\n}\n",
    );
    let outcome = one("unread.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(outcome.unread, Some(vec!["unread.wf: limit".to_owned()]));
    assert!(text(&outcome.sources[0]).contains("  let limit = 9_u64;\n"));
}

/// The spelling of `span` in `inputs`.
fn spelled(inputs: &[SourceInput<'_>], span: Span) -> String {
    text(&inputs[span.source].bytes()[span.start..span.end]).to_owned()
}

/// One pin of a repair kind [DIAG-5]: the new checker's one redundant
/// rejection of `rejected`, which the active checker rejects under the same
/// rule, and whose words are `words`, carried out as they
/// direct, gives a source the active checker accepts and in which the new
/// checker finds nothing redundant, every local invariant derived, and no
/// invariant derived only in a contradictory state.
fn pin(name: &str, rejected: &[u8], words: &str) -> Vec<u8> {
    let inputs = [SourceInput::new(name, rejected)];
    let mut active = None;
    let judged = judge_unit(|| {
        active = program(&inputs).err();
    })
    .expect("the states form");
    let [(_, found)] = judged.redundant.as_slice() else {
        panic!("{name}: one redundant rejection: {judged:?}");
    };
    assert_eq!(
        active.as_ref().and_then(CompilationFailure::rule_id),
        Some(found.rule),
        "{name}: the active checker rejects the pinned source under the new checker's rule"
    );
    let unit = checker_unit(&inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    let repair = found.repair.clone().map(|path| span_of(&view, &path));
    let site = span_of(&view, &found.site);
    let unreachable = repair
        .then_unreachable
        .iter()
        .map(|span| spelled(&inputs, *span))
        .collect::<Vec<_>>();
    let condition = spelled(&inputs, site);
    let later = |link: Span| text(&rejected[..link.start]).trim_end().ends_with("else");
    let rendered = match &repair.deletion {
        Deletion::RemoveTest { link, keep } => redundant_fix(
            RedundantWords::Test {
                condition: &condition,
                keep: *keep,
                later: later(*link),
            },
            &unreachable,
        ),
        Deletion::ResolveValueIf { keep, .. } => redundant_fix(
            RedundantWords::ValueIf {
                condition: &condition,
                keep: *keep,
            },
            &unreachable,
        ),
        // A redundant certificate's repair is its rejection's one
        // alternative [PRF-1].
        Deletion::RemoveUseBlock { .. } => Alternative::DeleteSteps.words(),
        Deletion::RemoveRowEntry { .. } => panic!("the kernel judges no row entry"),
    };
    assert_eq!(rendered, words, "{name}");
    let written = applied(name, &inputs, &repair);
    if found.rule == "OP-5" {
        assert_draft_repair(name, rejected, "redundant", words, &written);
    }
    written
}

/// The draft's rejection of the decided condition of `rejected` has the
/// disposition `disposition` and the words `words` [DIAG-1, DIAG-5], and the
/// draft accepts `repaired`.
fn assert_draft_repair(name: &str, rejected: &[u8], disposition: &str, words: &str, repaired: &[u8]) {
    let judge = |bytes: &[u8]| check_under(&[SourceInput::new(name, bytes)], limits(), RuleSet::Draft);
    let failure = judge(rejected).expect_err("the draft rejects the source");
    assert_eq!(failure.rule_id(), Some("OP-5"), "{name}: {failure}");
    for line in [format!("disposition: {disposition}"), format!("mechanical_fix: {words}")] {
        assert!(failure.detail().lines().any(|found| found.trim() == line), "{name}: no line {line:?}: {failure}");
    }
    if let Err(failure) = judge(repaired) {
        panic!("{name}: the draft rejects the repaired source: {failure}\n{}", text(repaired));
    }
}

/// The source `repair` carried out as its words direct gives, judged by
/// both checkers.
fn applied(name: &str, inputs: &[SourceInput<'_>], repair: &Repair<Span>) -> Vec<u8> {
    let applied = apply(inputs, std::slice::from_ref(repair), Carried::Whole, limits()).expect("the repair applies");
    assert!(applied.undeleted.is_empty(), "{name}: {:?}", applied.undeleted);
    let written = applied.sources;
    let applied = [SourceInput::new(name, &written[0])];
    if let Err(failure) = program(&applied) {
        panic!("{name}: the active checker rejects the applied source: {failure}\n{}", text(&written[0]));
    }
    let judged = judge_unit(|| {
        let _ = program(&applied);
    })
    .expect("the states form");
    assert!(judged.redundant.is_empty() && judged.stopped.is_empty(), "{name}: {judged:?}");
    // Every record is answered, so none is missing from `unproved` only
    // because nothing judged it.
    assert_eq!(judged.unanswered, 0, "{name}: {judged:?}");
    assert!(judged.unproved.is_empty(), "{name}: {judged:?}");
    assert!(judged.contradictory_successes.is_empty(), "{name}: {judged:?}");
    written[0].clone()
}

/// [DIAG-5, OP-5] the repairs of a condition decided true and false, of a
/// decided later link, and of a decided value `if`.
#[test]
fn the_redundant_condition_repairs_are_pinned() {
    let proved = pin(
        "op5-neg-redundant-proved.wf",
        &case("op5-neg-redundant-proved"),
        "`x < 9_u64` always holds here: delete the test and its else branch and keep the then branch's statements in place; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`; then delete the statements this leaves unreachable: `return 0_u64;`",
    );
    assert!(text(&proved).contains("  return x;\n}\n"), "{}", text(&proved));
    pin(
        "op5-neg-redundant-refuted.wf",
        &case("op5-neg-redundant-refuted"),
        "`x < 8_u64` never holds here: delete the test and its then branch and keep the else branch's statements in place, or delete the whole statement when it has no else; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`",
    );
    pin(
        "later.wf",
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    return 2_u64;\n  } else {\n    return 3_u64;\n  }\n}\n").as_bytes(),
        "`x < 9_u64` always holds here: delete the test and every later link of the chain, and keep this link's then branch as the chain's final `else` branch; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`",
    );
    // The kept branch is one `if` statement, which continues the chain.
    let one_if = pin(
        "later-one-if.wf",
        with_main("fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    if y < 4_u64 {\n      return 2_u64;\n    }\n  }\n  return 3_u64;\n}\n").as_bytes(),
        "`x < 9_u64` always holds here: delete the test and every later link of the chain, and keep this link's then branch as the chain's final `else` branch; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`",
    );
    assert!(text(&one_if).contains("  } else if y < 4_u64 {\n"), "{}", text(&one_if));
    pin(
        "value.wf",
        with_main("fn choose(x: u64) -> r: u64 pure contract {\n  requires x != 0_u64;\n} {\n  let selected = if x != 0_u64 {\n    let kept = x;\n    give kept;\n  } else {\n    give 1_u64;\n  }\n  return selected;\n}\n").as_bytes(),
        "`x != 0_u64` always holds here: delete the test and its else branch, move the then branch's statements before the first that delivers in front of the `let`, and bind the `let` to the rest: a lone `give`'s value, a lone `if` with an `else` or a lone `match` as the `let`'s value form; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`",
    );
    // The kept branch delivers through an `if` with an `else`, which the
    // `let` binds as its value `if`.
    let inner = pin(
        "value-inner-if.wf",
        with_main("fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y < 4_u64 {\n      give 1_u64;\n    } else {\n      give 2_u64;\n    }\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n").as_bytes(),
        "`x < 9_u64` always holds here: delete the test and its else branch, move the then branch's statements before the first that delivers in front of the `let`, and bind the `let` to the rest: a lone `give`'s value, a lone `if` with an `else` or a lone `match` as the `let`'s value form; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`",
    );
    assert!(text(&inner).contains("  let selected = if y < 4_u64 {\n"), "{}", text(&inner));
}

/// One pin of the repair of a decided condition [OP-5, DIAG-5]: the request
/// leaves `items` as it is and lists the test, the words of its repair are
/// `words`, and `rewritten`, the source a person writes as they direct, is
/// accepted by the active checker with nothing left for the new one to call
/// redundant.
fn pin_decided(name: &str, items: &str, render: impl Fn(&str) -> String, words: &str, rewritten: &str) {
    let source = with_main(items);
    left_listed(name, &source);
    let inputs = [SourceInput::new(name, source.as_bytes())];
    let judged = judge_unit(|| {
        let _ = program(&inputs);
    })
    .expect("the states form");
    let [(_, found)] = judged.redundant.as_slice() else {
        panic!("{name}: one decided condition: {judged:?}");
    };
    let unit = checker_unit(&inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    assert_eq!(render(&spelled(&inputs, span_of(&view, &found.site))), words, "{name}");
    let rewritten = canonical(&with_main(rewritten));
    let inputs = [SourceInput::new(name, rewritten.as_bytes())];
    if let Err(failure) = program(&inputs) {
        panic!("{name}: the active checker rejects the rewritten source: {failure}");
    }
    let judged = judge_unit(|| {
        let _ = program(&inputs);
    })
    .expect("the states form");
    assert!(judged.redundant.is_empty() && judged.stopped.is_empty(), "{name}: {judged:?}");
    assert_draft_repair(name, canonical(&source).as_bytes(), "decided", words, rewritten.as_bytes());
}

/// The active checker rejects `source` at OP-5, and the request writes
/// nothing, stops at no rejection and lists the test.
fn left_listed(name: &str, source: &str) {
    let source = canonical(source);
    let first = program(&[SourceInput::new(name, source.as_bytes())]).expect_err("the source is rejected");
    assert_eq!(first.rule_id(), Some("OP-5"), "{name}: {first}");
    let outcome = one(name, source.as_bytes());
    assert_eq!(outcome.rounds, 0, "{name}");
    assert!(outcome.rejection.is_none(), "{name}: {:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(outcome.undeleted, vec![format!("{name}: if x < 9_u64")]);
    assert_eq!(text(&outcome.sources[0]), source, "{name}");
}

/// The words of a first link decided true, whose deletion makes `changes`.
fn decided<'a>(condition: &'a str, value: bool, several: bool, changes: &'a [Change]) -> RedundantWords<'a> {
    RedundantWords::Decided {
        condition,
        keep: true,
        later: false,
        value,
        several,
        competing: &[],
        changes,
    }
}

/// [OP-5, DIAG-5] the repairs of a decided condition: of a kept branch that
/// delivers through an `if` with no `else` before its `give`, of one that
/// delivers below two `if`s, and of a kept branch whose block releases a cell
/// at its end, as a statement and as a value.
#[test]
fn the_decided_condition_repairs_are_pinned() {
    let several = |condition: &str| redundant_fix(decided(condition, true, true, &[]), &[]);
    let words = "`x < 9_u64` always holds here, and deleting the test alone would leave the `let` no form to take: end the then branch in one statement that delivers on every path, such as a `give`, a `match`, or an `if` whose `else` holds the statements that now follow it; then delete the test and its else branch, move the then branch's other statements in front of the `let`, and bind the `let` to that statement";
    pin_decided("before-give.wf", BEFORE_GIVE, several, words, "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if y < 4_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  return selected;\n}\n");
    pin_decided(
        "below-an-if.wf",
        "fn choose(x: u64, y: Bool, z: Bool) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y {\n      if z {\n        give 1_u64;\n      }\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
        several,
        words,
        "fn choose(x: u64, y: Bool, z: Bool) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if band(y, z) {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  return selected;\n}\n",
    );
    pin_decided(
        "releases.wf",
        RELEASES,
        |condition| redundant_fix(decided(condition, false, false, &[Change::BlockEnd]), &[]),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the releases and joins at the then branch's end: move the then branch's statements in front of the `if`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`; then delete the test and its else branch",
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let cell = box_new::<u64>(value: x);\n  let seen = cell.inner;\n  release::<Box<u64>>(value: move cell);\n  return x;\n}\n",
    );
    pin_decided(
        "releases-value.wf",
        RELEASES_VALUE,
        |condition| redundant_fix(decided(condition, true, false, &[Change::BlockEnd]), &[]),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the releases and joins at the then branch's end: move the then branch's other statements in front of the `let`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`, with the delivered value bound first where it reads one of them; then delete the test and its else branch, and bind the `let` to what the branch delivers",
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let cell = box_new::<u64>(value: x);\n  let seen = cell.inner;\n  release::<Box<u64>>(value: move cell);\n  let selected = seen;\n  return selected;\n}\n",
    );
}

/// [DIAG-5, PRF-1] the repair of a redundant certificate.
#[test]
fn the_redundant_certificate_repair_is_pinned() {
    let applied = pin(
        "prf1-neg-redundant-use-block.wf",
        &case("prf1-neg-redundant-use-block"),
        "delete the certificate's steps, and a local invariant's braces with them, ending the invariant with `;`: the entering state decides the target without them",
    );
    assert!(text(&applied).contains("  invariant upper_bound: value <= limit;\n"));
}

/// [DIAG-5, EFF-1, EFF-2] the repairs of a covered and of an unexhibited
/// row entry, from the structural checker's rejections.
#[test]
fn the_redundant_row_entry_repairs_are_pinned() {
    for (id, entry, covering, words, row) in [
        (
            "eff1-neg-read-below-read-path",
            "reads(stats.count)",
            Some("reads(stats)"),
            "`reads(stats)` covers `reads(stats.count)`: delete `reads(stats.count)` from the row and from the row of the declaration that corresponds to this one in its module, if there is one",
            "-> result: u64 reads(stats) {",
        ),
        (
            "eff2-neg-declared-unexhibited",
            "writes(cell)",
            None,
            "no access of the body exhibits `writes(cell)`: delete it from the row and from the row of the declaration that corresponds to the definition",
            "-> result: i32 pure {",
        ),
    ] {
        let bytes = case(id);
        let inputs = [SourceInput::new("case.wf", &bytes)];
        let judgment = active(&inputs, &program);
        let [repair] = judgment.redundant.as_slice() else {
            panic!("{id}: one redundant rejection");
        };
        let Deletion::RemoveRowEntry { entry: span } = repair.deletion else {
            panic!("{id}: a row entry");
        };
        assert_eq!(spelled(&inputs, span), entry);
        assert_eq!(
            redundant_fix(RedundantWords::RowEntry { entry, covering }, &[]),
            words,
            "{id}"
        );
        let written = applied(id, &inputs, repair);
        assert!(text(&written).contains(row), "{id}: {}", text(&written));
    }
}

/// `source` in its canonical rendering [FORM-2], so that the hand-written
/// sources below need not spell the canonical layout.
fn canonical(source: &str) -> String {
    let rendered = crate::driver::canonical_format(
        &[SourceInput::new("canonical.wf", source.as_bytes())],
        crate::driver::FormatGrammar::Program,
        limits(),
    )
    .expect("the source renders");
    String::from_utf8(rendered[0].bytes.clone()).expect("UTF-8")
}

/// Runs the request on the function items `items` with the active judge,
/// after checking that the active checker rejects them first under `rule`
/// and accepts `expected`, so a failure below is the request's: the request
/// writes `expected` and stops with no rejection.
fn deletes_to(name: &str, items: &str, rule: &str, expected: &str) -> Outcome {
    let source = canonical(&with_main(items));
    let expected = canonical(&with_main(expected));
    let first = program(&[SourceInput::new(name, source.as_bytes())]).expect_err("the source is rejected");
    assert_eq!(first.rule_id(), Some(rule), "{name}: {first}");
    if let Err(failure) = program(&[SourceInput::new(name, expected.as_bytes())]) {
        panic!("{name}: the active checker rejects the expected source: {failure}");
    }
    let outcome = one(name, source.as_bytes());
    assert!(
        outcome.rejection.is_none(),
        "{name}: {:?}\n{}",
        outcome.rejection.as_ref().map(ToString::to_string),
        text(&outcome.sources[0])
    );
    assert_eq!(text(&outcome.sources[0]), expected, "{name}");
    outcome
}

/// [DIAG-3, DIAG-5, OP-5, GRAM-6] a later link decided true whose branch is
/// exactly one `if` statement: the chain's final `else` would hold exactly
/// that `if`, which GRAM-6 rejects wherever it is written (active
/// specification, the `else` holding exactly one `if_stmt`), so the kept
/// `if` continues the chain as its last link.
#[test]
fn a_kept_later_branch_that_is_one_if_continues_the_chain() {
    deletes_to(
        "one-if.wf",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    if y < 4_u64 {\n      return 2_u64;\n    }\n  }\n  return 3_u64;\n}\n",
        "OP-5",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if y < 4_u64 {\n    return 2_u64;\n  }\n  return 3_u64;\n}\n",
    );
}

/// [DIAG-3, DIAG-5, OP-5, GRAM-6] a later link decided true whose branch is
/// empty: an empty `else` is rejected wherever it is written (active
/// specification GRAM-6, the draft's `if_stmt` row), and the kept branch
/// executes nothing, so the chain ends at the link before it.
#[test]
fn a_kept_empty_later_branch_ends_the_chain() {
    deletes_to(
        "empty.wf",
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n  }\n  return 3_u64;\n}\n",
        "OP-5",
        "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  }\n  return 3_u64;\n}\n",
    );
}

/// [DIAG-3, DIAG-5, OP-5, GRAM-6] a refuted test deleted from an `else`
/// block that then holds exactly one `if` statement: GRAM-6 rejects that
/// `else`, so the remaining `if` continues the chain.
#[test]
fn an_else_left_with_one_if_becomes_a_chain() {
    deletes_to(
        "else-one-if.wf",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else {\n    if y < 4_u64 {\n      return 2_u64;\n    }\n    if x >= 9_u64 {\n      return 4_u64;\n    }\n  }\n  return 3_u64;\n}\n",
        "OP-5",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 2_u64 {\n    return 1_u64;\n  } else if y < 4_u64 {\n    return 2_u64;\n  }\n  return 3_u64;\n}\n",
    );
}

/// [DIAG-3, OP-5, GIVE-1, FN-11] a decided value `if` whose kept branch
/// delivers through an `if` statement both of whose branches `give` (active
/// specification GIVE-1, the last-statement recursion): the repair keeps
/// the branch's delivery [OP-5], so the `let` binds the inner `if`, now its
/// value `if`, and no statement is left unreachable.
#[test]
fn a_kept_branch_that_delivers_through_an_inner_if_keeps_its_binding() {
    let outcome = deletes_to(
        "inner.wf",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y < 4_u64 {\n      give 1_u64;\n    } else {\n      give 2_u64;\n    }\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
        "OP-5",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if y < 4_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  return selected;\n}\n",
    );
    assert!(outcome.unreachable.is_empty(), "{:?}", outcome.unreachable);
}

/// The inputs of a module program's sources, each in its module and role.
fn inputs_of(sources: &[crate::ModuleSourceFile]) -> Vec<SourceInput<'_>> {
    sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect()
}

/// [DIAG-3, EFF-2, MOD-7] an unexhibited entry goes from the definition's
/// row and from its own declaration's row, and not from the row of an
/// interface member that shares the function's name: EFF-2's repair deletes
/// the entry "from the row of the declaration that corresponds to the
/// definition", and an interface member is a different declaration whose
/// row the binding below must match.
#[test]
fn an_interface_member_of_the_same_name_keeps_its_row() {
    let pairs_interface = |row: &str| {
        format!(
            "public struct Pair {{\n  public readonly first: u64;\n  public readonly second: u64;\n}}\n\ninterface Measure {{\n  fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q);\n}}\n\npublic fn span(p: &Pair, q: &Pair) -> result: u64 {row} doc \"The distance from first to second.\";\n"
        )
    };
    let pairs_definition = |row: &str| {
        format!(
            "fn span(p: &Pair, q: &Pair) -> result: u64 {row} {{\n  let a = p^.first;\n  let b = p^.second;\n  let d = b +wrap a;\n  return d;\n}}\n\nfn both(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) {{\n  let a = p^.first;\n  let b = q^.second;\n  let d = b +wrap a;\n  return d;\n}}\n\nbinding Both : Measure {{\n  span = both;\n}}\n"
        )
    };
    let program_with = |name: &str, row: &str| {
        let interface = pairs_interface(row);
        let definition = pairs_definition(row);
        module_program(
            name,
            &[
                ("modules.wfg", "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry main = pkg::main;\n"),
                ("module.wfm", "alias ExitStatus = std::process::ExitStatus;\n\npublic fn main() -> status: ExitStatus pure doc \"Runs the program.\";\n"),
                ("main.wf", "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n"),
                ("pairs/module.wfm", interface.as_str()),
                ("pairs/pairs.wf", definition.as_str()),
            ],
        )
    };
    // The program with the entry deleted where EFF-2 directs is accepted.
    let (graph, sources) = program_with("member-expected", "reads(p)");
    let inputs = inputs_of(&sources);
    if let Err(failure) = crate::check_module_program(&graph, &inputs, limits()) {
        panic!("the expected program is rejected: {failure}");
    }
    let (graph, sources) = program_with("member", "reads(p), reads(q)");
    let inputs = inputs_of(&sources);
    let check = |inputs: &[SourceInput<'_>]| crate::check_module_program(&graph, inputs, limits());
    let first = check(&inputs).expect_err("the program is rejected");
    assert_eq!(first.rule_id(), Some("EFF-2"), "{first}");
    let outcome = request(&inputs, &check);
    for (index, source) in sources.iter().enumerate() {
        let path = &source.logical_path;
        let written = text(&outcome.sources[index]);
        if path.ends_with("pairs/module.wfm") {
            assert!(written.contains("fn span(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q);\n"), "{written}");
            assert!(written.contains("public fn span(p: &Pair, q: &Pair) -> result: u64 reads(p) doc"), "{written}");
        } else if path.ends_with("pairs/pairs.wf") {
            assert!(written.contains("fn span(p: &Pair, q: &Pair) -> result: u64 reads(p) {"), "{written}");
            assert!(written.contains("fn both(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q) {"), "{written}");
        }
    }
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
}

/// A decided value `if` whose kept branch delivers first through an `if` with
/// no `else` whose branch never continues, then through a `give`.
const BEFORE_GIVE: &str = "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y < 4_u64 {\n      give 1_u64;\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n";

/// A decided `if` whose kept branch's block releases a cell at its end.
const RELEASES: &str = "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  if x < 9_u64 {\n    let cell = box_new::<u64>(value: x);\n    let seen = cell.inner;\n  }\n  return x;\n}\n";

/// The same release where the kept branch delivers a value.
const RELEASES_VALUE: &str = "fn choose(x: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    let cell = box_new::<u64>(value: x);\n    give cell.inner;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n";

/// [DIAG-3, OP-5, GIVE-1] a kept branch that delivers through an `if` with no
/// `else` before its `give`: the binding could take the `if` only with an
/// `else` written for the `give`, and a deletion writes nothing, so the test
/// is listed and left.
#[test]
fn a_kept_branch_that_delivers_before_its_give_is_listed_and_left() {
    left_listed("before-give.wf", &with_main(BEFORE_GIVE));
}

/// [DIAG-3, OP-5, STOR-3, TYPE-12] a kept branch whose block releases a cell
/// at its end: in the enclosing block the cell would live to that block's
/// end, so the test is listed and left, whether the branch delivers or not.
#[test]
fn a_kept_branch_whose_block_releases_a_cell_is_listed_and_left() {
    left_listed("releases.wf", &with_main(RELEASES));
    left_listed("releases-value.wf", &with_main(RELEASES_VALUE));
}

/// [DIAG-3, OP-5, STOR-3] what keeps a deletion one: a kept branch whose
/// binding is released with no work, that hands its cell away, that returns,
/// and that is a later link's, which stays a block of its chain; and a cell
/// of a block inside the branch, which that block still ends.
#[test]
fn a_kept_branch_that_delays_no_working_release_loses_its_test() {
    let choose = |body: &str| format!("fn choose(x: u64) -> r: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n{body}  return x;\n}}\n");
    let kept = |statements: &str| {
        let branch = statements.lines().map(|line| format!("  {line}\n")).collect::<String>();
        (choose(&format!("  if x < 9_u64 {{\n{branch}  }}\n")), choose(statements))
    };
    for (name, (rejected, expected)) in [
        ("empty-release.wf", kept("  let window = slots_new::<u64, 4>();\n  place_back(window: &window, value: x);\n")),
        (
            "handed-away.wf",
            kept("  let cell = box_new::<u64>(value: x);\n  release::<Box<u64>>(value: move cell);\n"),
        ),
        (
            "inner-block.wf",
            kept("  if x < 2_u64 {\n    let cell = box_new::<u64>(value: x);\n    let seen = cell.inner;\n  }\n"),
        ),
    ] {
        let outcome = deletes_to(name, &rejected, "OP-5", &expected);
        assert!(outcome.undeleted.is_empty(), "{name}: {:?}", outcome.undeleted);
    }
    let later = |link: &str| {
        choose(&format!(
            "  if x < 2_u64 {{\n    let low = x;\n  }} else {link}{{\n    let cell = box_new::<u64>(value: x);\n    let seen = cell.inner;\n  }}\n"
        ))
    };
    let outcome = deletes_to("later-link.wf", &later("if x < 9_u64 "), "OP-5", &later(""));
    assert!(outcome.undeleted.is_empty(), "{:?}", outcome.undeleted);
    let returning = with_main(&choose(
        "  if x < 9_u64 {\n    let cell = box_new::<u64>(value: x);\n    return cell.inner;\n  }\n",
    ));
    let outcome = one("returning.wf", returning.as_bytes());
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.undeleted.is_empty(), "{:?}", outcome.undeleted);
}

/// [DIAG-3, OP-5, GIVE-1] a decided value `if` whose kept branch delivers
/// through an `if` whose branch can continue, before more statements: no
/// deletion of the test leaves a value form the `let` can bind, so the
/// request leaves the source as it is and lists the test.
#[test]
fn a_kept_branch_with_no_value_form_is_listed_and_left() {
    let source = canonical(&with_main(
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y < 4_u64 {\n      if y < 2_u64 {\n        give 1_u64;\n      }\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
    ));
    let first = program(&[SourceInput::new("no-form.wf", source.as_bytes())]).expect_err("the source is rejected");
    assert_eq!(first.rule_id(), Some("OP-5"), "{first}");
    let outcome = one("no-form.wf", source.as_bytes());
    assert_eq!(outcome.rounds, 0);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(outcome.undeleted, vec!["no-form.wf: if x < 9_u64".to_owned()]);
    assert_eq!(text(&outcome.sources[0]), source);
}

/// [DIAG-3, EFF-2, MOD-7] an unexhibited entry goes from the definition's
/// row and its declaration's row, and not from the row of a function
/// parameter [GRAM-2] that each signature writes with the same spelling.
#[test]
fn a_function_parameter_s_row_keeps_its_entry() {
    let signature = |row: &str| {
        format!("fn span<fn measure(p: &Pair, q: &Pair) -> result: u64 reads(p), reads(q)>(p: &Pair, q: &Pair) -> result: u64 {row}")
    };
    let program_with = |name: &str, row: &str| {
        let interface = format!(
            "public struct Pair {{\n  public readonly first: u64;\n  public readonly second: u64;\n}}\n\npublic {} doc \"The distance from first to second.\";\n",
            signature(row)
        );
        let definition = format!(
            "{} {{\n  let a = p^.first;\n  let b = p^.second;\n  let d = b +wrap a;\n  return d;\n}}\n",
            signature(row)
        );
        module_program(
            name,
            &[
                ("modules.wfg", "pkg::pairs: [];\npkg: [pkg::pairs, std::process];\n\nentry main = pkg::main;\n"),
                ("module.wfm", "alias ExitStatus = std::process::ExitStatus;\n\npublic fn main() -> status: ExitStatus pure doc \"Runs the program.\";\n"),
                ("main.wf", "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n"),
                ("pairs/module.wfm", interface.as_str()),
                ("pairs/pairs.wf", definition.as_str()),
            ],
        )
    };
    let (graph, sources) = program_with("parameter-expected", "reads(p)");
    if let Err(failure) = crate::check_module_program(&graph, &inputs_of(&sources), limits()) {
        panic!("the expected program is rejected: {failure}");
    }
    let (graph, sources) = program_with("parameter", "reads(p), reads(q)");
    let inputs = inputs_of(&sources);
    let check = |inputs: &[SourceInput<'_>]| crate::check_module_program(&graph, inputs, limits());
    let first = check(&inputs).expect_err("the program is rejected");
    assert_eq!(first.rule_id(), Some("EFF-2"), "{first}");
    let outcome = request(&inputs, &check);
    assert_eq!(outcome.rounds, 1);
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    for (index, source) in sources.iter().enumerate() {
        if source.logical_path.starts_with("pairs/") {
            let written = text(&outcome.sources[index]);
            assert!(written.contains("-> result: u64 reads(p), reads(q)>(p: &Pair, q: &Pair) -> result: u64 reads(p) "), "{written}");
        }
    }
}

/// [DIAG-3, OP-5, GIVE-1] a kept branch that delivers through an `if` with no
/// `else` whose branch is a `loop`, before its `give`: listed and left, as any
/// `if` with no `else` is, whether a `break` ends an inner loop or leaves for
/// an outer one.
#[test]
fn a_kept_branch_that_delivers_in_a_loop_before_its_give_is_listed_and_left() {
    left_listed(
        "inner-break.wf",
        &with_main("fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    if y < 4_u64 {\n      loop {\n        loop {\n          break;\n        }\n        give 1_u64;\n      }\n    }\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n"),
    );
    left_listed(
        "outer-break.wf",
        &with_main("fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  loop @outer {\n    let selected = if x < 9_u64 {\n      if y < 4_u64 {\n        loop {\n          if y < 2_u64 {\n            break @outer;\n          }\n          give 1_u64;\n        }\n      }\n      give 2_u64;\n    } else {\n      give 3_u64;\n    }\n    return selected;\n  }\n  return 0_u64;\n}\n"),
    );
}

/// [DIAG-3, OP-5, GIVE-1, GRAM-7] a decided value `if` whose kept branch is
/// one `match` every arm of which delivers: the `match` delivers by GIVE-1's
/// recursion and has the one source body shape of a `value_match` (GRAM-7),
/// so the `let` binds it as its value `match`.
#[test]
fn a_kept_branch_that_is_one_match_becomes_the_value_match() {
    deletes_to(
        "match.wf",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x < 9_u64 {\n    match y {\n      0_u64 => {\n        give 1_u64;\n      }\n      else => {\n        give 2_u64;\n      }\n    }\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
        "OP-5",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = match y {\n    0_u64 => {\n      give 1_u64;\n    }\n    else => {\n      give 2_u64;\n    }\n  }\n  return selected;\n}\n",
    );
}

/// [DIAG-3, OP-5, GIVE-1] the first link of a value `if` chain decided
/// false: an else-position `value_if` is part of the chain and delivers to
/// its binding (GIVE-1), so the next link becomes the `let`'s value `if`.
#[test]
fn a_refuted_first_link_of_a_value_chain_leaves_the_next_link_bound() {
    deletes_to(
        "value-first-false.wf",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if x >= 9_u64 {\n    give 1_u64;\n  } else if y < 4_u64 {\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
        "OP-5",
        "fn choose(x: u64, y: u64) -> r: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let selected = if y < 4_u64 {\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return selected;\n}\n",
    );
}

/// [DIAG-3] one round that deletes two tests: in `first` the kept test was
/// the only read of `a`, which the round leaves unread, and in `second` the
/// deleted branch held another `let a` no use read. The request lists each
/// `let` its deletions leave with no read (the item's requirement that the
/// `let`s the deletion leaves redundant are listed for a reader), so `first`'s
/// `a` is listed, though a `let` of the same spelling that was unread before
/// the round is gone after it. The round's two repairs are given as the new
/// checker gives every redundant rejection of the unit at once [DIAG-3];
/// later rounds are the active checker's.
#[test]
fn a_let_left_unread_is_listed_when_the_round_deletes_an_unread_let_of_its_spelling() {
    let source = canonical(&with_main(
        "fn first(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let a = 9_u64;\n  let y = x;\n  if x < a {\n    set y = 1_u64;\n  }\n  return y;\n}\n\nfn second(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  if x >= 9_u64 {\n    let a = 2_u64;\n    set y = 3_u64;\n  }\n  return y;\n}\n",
    ));
    let expected = canonical(&with_main(
        "fn first(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let a = 9_u64;\n  let y = x;\n  set y = 1_u64;\n  return y;\n}\n\nfn second(x: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n} {\n  let y = x;\n  return y;\n}\n",
    ));
    let first = program(&[SourceInput::new("lets.wf", source.as_bytes())]).expect_err("the source is rejected");
    assert_eq!(first.rule_id(), Some("OP-5"), "{first}");
    if let Err(failure) = program(&[SourceInput::new("lets.wf", expected.as_bytes())]) {
        panic!("the active checker rejects the expected source: {failure}");
    }
    let inputs = [SourceInput::new("lets.wf", source.as_bytes())];
    let kept = node_at(&inputs, 0, "if x < a", Production::IfStmt);
    let refuted = node_at(&inputs, 0, "if x >= 9_u64", Production::IfStmt);
    let mut round = 0;
    let outcome = delete_redundant(&inputs, limits(), &mut |current| {
        round += 1;
        if round == 1 {
            Judgment {
                redundant: vec![
                    entry_like(Deletion::RemoveTest { link: kept, keep: true }),
                    entry_like(Deletion::RemoveTest {
                        link: refuted,
                        keep: false,
                    }),
                ],
                other: None,
            }
        } else {
            active(current, &program)
        }
    })
    .expect("the request runs");
    assert!(outcome.rejection.is_none(), "{:?}", outcome.rejection.map(|failure| failure.to_string()));
    assert_eq!(text(&outcome.sources[0]), expected);
    assert_eq!(outcome.unread, Some(vec!["lets.wf: a".to_owned()]));
}

/// [PRF-1] the check of each certificate of these three programs reaches a
/// verdict, and stops as unsupported at none: the last program's
/// is redundant at its template, though a step names an inactive range, and
/// its instance is not asked for its redundancy again [FN-2].
#[test]
fn the_certificates_of_three_programs_reach_a_verdict() {
    let mut found = Vec::<String>::new();
    for id in [
        "inv1-neg-false-target-with-range-fact",
        "range4-pos-use-in-local-invariant",
        "share2-pos-binding-named-only-in-inactive-range-use-one-object",
    ] {
        let bytes = case(id);
        let states = Recording::keeping_all();
        let relations = Relations::start();
        let _ = program(&[SourceInput::new("case.wf", &bytes)]);
        relations.finish();
        let (_, kept) = states.finish();
        for form in &kept {
            let mut state = form.state().expect("the state forms");
            let (walked, _) = form.judged(&mut state, Shortcuts::On).expect("the sources form");
            for certified in &walked.certificates {
                found.push(match &certified.verdict {
                    Ok(Certificate::Unsupported { stage, why }) => format!("{id} {}: stops at {stage:?}: {why}", certified.name),
                    Ok(Certificate::Rejected(_)) => format!("{id} {}: rejected", certified.name),
                    Ok(Certificate::TargetNotDerived(_)) => format!("{id} {}: not derived", certified.name),
                    Ok(Certificate::Holds) => format!("{id} {}: holds", certified.name),
                    Err(why) => format!("{id} {}: not posed: {why:?}", certified.name),
                });
            }
        }
    }
    assert_eq!(
        found,
        [
            "inv1-neg-false-target-with-range-fact bounded: not derived",
            "range4-pos-use-in-local-invariant bounded: holds",
            "share2-pos-binding-named-only-in-inactive-range-use-one-object combined: rejected",
            "share2-pos-binding-named-only-in-inactive-range-use-one-object combined: holds",
        ]
    );
}
