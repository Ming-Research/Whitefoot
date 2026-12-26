//! DIAG-1's independent raw-line segments, before whole-source canonical form.

use core::ops::Range;

use crate::syntax::grammar::{LookaheadPredicate, Production, grammar_prefixes};
use crate::syntax::terminal::{TerminalPredicate, is_identifier};
use crate::{ByteOffset, ParsedBundle, RuleSet, SourceBundle, SourceInput, SyntaxCoordinate};

use super::{CompilationFailure, CompilationFailureKind, CompilerLimits, derive_syntax};

/// The maximal lowercase word at a physical line's first byte. This boundary
/// operation reads raw bytes, including bytes inside an unfinished token.
fn leading_word(line: &[u8]) -> &[u8] {
    if !line.first().is_some_and(u8::is_ascii_lowercase) {
        return &[];
    }
    let length = line
        .iter()
        .take_while(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || **byte == b'_')
        .count();
    &line[..length]
}

fn starts_segment(rules: RuleSet, line: &[u8], graph: bool) -> bool {
    let word = leading_word(line);
    let productions: &[Production] = if graph {
        &[
            Production::PackageDecl,
            Production::ModuleRow,
            Production::EntryDecl,
        ]
    } else {
        &[Production::Item]
    };
    productions.iter().any(|production| {
        let mut words = production
            .root(rules)
            .into_iter()
            .flat_map(|root| grammar_prefixes(root, false));
        words.any(|row| {
            row[0].is_some_and(|atom| match atom.predicate() {
                LookaheadPredicate::Terminal(TerminalPredicate::Fixed(terminal)) => {
                    word == terminal.spelling_bytes()
                }
                LookaheadPredicate::Terminal(TerminalPredicate::Identifier) => {
                    is_identifier(rules, word)
                }
                _ => false,
            })
        })
    })
}

fn ranges(rules: RuleSet, bytes: &[u8], graph: bool) -> Vec<Range<usize>> {
    let mut starts = vec![0];
    let mut offset = 0;
    for line in bytes.split_inclusive(|byte| *byte == b'\n') {
        if offset != 0 && starts_segment(rules, line, graph) {
            starts.push(offset);
        }
        offset += line.len();
    }
    starts.push(bytes.len());
    starts.windows(2).map(|pair| pair[0]..pair[1]).collect()
}

/// A successful whole derivation also derives every diagnostic segment when
/// no raw boundary cuts one of its complete root children. Successful lexing
/// cannot form a token across LF, so these boundaries preserve lexical and
/// terminal membership results too. Each resulting source segment is an
/// `item*`, and each graph segment is a sequence of complete graph rows.
pub(super) fn aligns(bundle: &SourceBundle, parsed: &ParsedBundle, graph: bool) -> bool {
    let boundaries: Vec<Vec<usize>> = bundle
        .iter()
        .map(|(_, file)| {
            if file.prelude().is_some() {
                Vec::new()
            } else {
                ranges(bundle.rule_set(), file.bytes(), graph)
                    .into_iter()
                    .map(|range| range.start)
                    .collect()
            }
        })
        .collect();
    parsed.top_level_extents().all(|extent| {
        let starts = &boundaries[extent.source().ordinal() as usize];
        let next = starts.partition_point(|offset| *offset as u64 <= extent.start().value());
        starts
            .get(next)
            .is_none_or(|offset| *offset as u64 >= extent.end().value())
    })
}

pub(super) fn check(
    bundle: &SourceBundle,
    limits: CompilerLimits,
    graph: bool,
) -> Result<(), CompilationFailure> {
    let mut rejected: Option<CompilationFailure> = None;
    for (source, file) in bundle.iter() {
        // The ordinary whole-unit pass validates compiler-owned prelude heads,
        // whose private signature grammar is not writer source segmentation.
        if file.prelude().is_some() {
            continue;
        }
        for range in ranges(bundle.rule_set(), file.bytes(), graph) {
            let input = SourceInput::from_host_path(
                file.logical_path().as_str(),
                file.display_path(),
                &file.bytes()[range.clone()],
            );
            let segment =
                SourceBundle::with_limits_under(&[input], limits.source, bundle.rule_set())
                    .map_err(CompilationFailure::source_envelope)?;
            if let Err(mut failure) = derive_syntax(&segment, limits, graph, graph) {
                if failure.kind() != CompilationFailureKind::Source {
                    return Err(failure);
                }
                if let Some(local) = failure.source_coordinate() {
                    let offset = range.start as u64;
                    let coordinate = SyntaxCoordinate::new(
                        source,
                        ByteOffset::new(offset + local.start().value()),
                        ByteOffset::new(offset + local.end().value()),
                    );
                    failure.coordinate = Some(coordinate);
                    failure.record.relocate(bundle, coordinate);
                }
                match &mut rejected {
                    Some(first) => first.additional.push(failure),
                    None => rejected = Some(failure),
                }
            }
        }
    }
    rejected.map_or(Ok(()), Err)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{aligns, check, ranges, starts_segment};
    use crate::driver::{
        CompilationFailureKind, CompilerLimits, DiagnosticFormat, canonical_syntax, derive_syntax,
    };
    use crate::{RuleSet, SourceBundle, SourceInput};

    #[test]
    fn complete_root_children_certify_source_and_graph_segments() {
        let limits = CompilerLimits::default();
        let inputs = [
            SourceInput::new(
                "first.wf",
                b"alias Value = pkg::Value;\n\nfn first() -> r: unit pure {\n  return unit;\n}\n",
            ),
            SourceInput::new(
                "second.wf",
                b"interface Reader {\n  fn read() -> r: unit pure;\n}\n",
            ),
            SourceInput::new("empty.wf", b"\n"),
        ];
        let bundle = SourceBundle::with_limits(&inputs, limits.source).expect("source bundle");
        let parsed = derive_syntax(&bundle, limits, false, false).expect("whole source derives");
        assert_eq!(
            parsed
                .top_level_extents()
                .map(|extent| extent.source().ordinal())
                .collect::<Vec<_>>(),
            vec![1, 0, 0]
        );
        assert!(aligns(&bundle, &parsed, false));
        check(&bundle, limits, false).expect("the certified segments independently derive");
        canonical_syntax(&bundle, limits, false).expect("the reused derivation is canonical");

        let graph = SourceBundle::with_limits(
            &[SourceInput::new(
                "modules.wfg",
                b"pkg: [];\nother: [pkg];\n\nentry run = pkg;\n",
            )],
            limits.source,
        )
        .expect("graph bundle");
        let parsed = derive_syntax(&graph, limits, true, false).expect("whole graph derives");
        assert_eq!(parsed.top_level_extents().count(), 3);
        assert!(aligns(&graph, &parsed, true));
        check(&graph, limits, true).expect("the certified graph segments independently derive");
        canonical_syntax(&graph, limits, true).expect("the reused graph derivation is canonical");
    }

    #[test]
    fn whole_derivation_does_not_hide_a_boundary_inside_a_declaration_or_graph_row() {
        let limits = CompilerLimits::default();
        for (source, graph) in [
            ("public\nfn f() -> r: unit pure {\n  return unit;\n}\n", false),
            ("interface Reader {\nfn read() -> r: unit pure;\n}\n", false),
            ("pkg: [\nother\n];\n", true),
        ] {
            let bundle = SourceBundle::with_limits(
                &[SourceInput::new("split.wf", source.as_bytes())],
                limits.source,
            )
            .expect("bundle");
            let parsed = derive_syntax(&bundle, limits, graph, false)
                .expect("the complete token sequence derives");
            assert!(!aligns(&bundle, &parsed, graph), "{source}");
            let independent = check(&bundle, limits, graph).expect_err("a raw segment rejects");
            let actual = canonical_syntax(&bundle, limits, graph)
                .expect_err("independent syntax failures precede canonical rendering");
            assert_eq!(
                actual.render(DiagnosticFormat::Json),
                independent.render(DiagnosticFormat::Json),
                "{source}"
            );
        }
    }

    #[test]
    fn whole_source_failure_keeps_independent_segment_order_and_resource_precedence() {
        let inputs = [
            SourceInput::new("first.wf", b"fn first() -> r: unit {\n  return unit;\n}\n"),
            SourceInput::new(
                "second.wf",
                b"fn second() -> r: unit pure {\n  // bad\n}\n",
            ),
        ];
        let limits = CompilerLimits::default();
        let bundle = SourceBundle::with_limits(&inputs, limits.source).expect("bundle");
        let independent = check(&bundle, limits, false).expect_err("two independent failures");
        let actual = canonical_syntax(&bundle, limits, false).expect_err("two failures");
        assert_eq!(actual.diagnostics().count(), 2);
        assert_eq!(
            actual.render(DiagnosticFormat::Json),
            independent.render(DiagnosticFormat::Json)
        );

        let mut limits = limits;
        limits.lexer.max_tokens = 20;
        let bundle = SourceBundle::with_limits(
            &[SourceInput::new(
                "limited.wf",
                b"fn first() -> r: unit {\n  return unit;\n}\nfn second() -> r: unit pure {\n  return unit;\n}\n",
            )],
            limits.source,
        )
        .expect("bundle");
        assert_eq!(
            derive_syntax(&bundle, limits, false, false)
                .expect_err("the complete source exceeds the token ceiling")
                .kind(),
            CompilationFailureKind::Resource
        );
        let independent = check(&bundle, limits, false).expect_err("the first segment rejects");
        assert_eq!(independent.kind(), CompilationFailureKind::Source);
        let actual = canonical_syntax(&bundle, limits, false)
            .expect_err("the source rejection still precedes the whole-source resource failure");
        assert_eq!(
            actual.render(DiagnosticFormat::Json),
            independent.render(DiagnosticFormat::Json)
        );
    }

    #[test]
    fn later_segment_resource_failure_replaces_accumulated_source_rejections() {
        let first = "fn first() -> r: unit {\n  return unit;\n}\n";
        let second = "fn second() -> r: unit pure {\n  let value = 0_u64;\n  let other = 1_u64;\n  return unit;\n}\n";
        let source = format!("{first}{second}");
        let mut limits = CompilerLimits::default();
        let bundle = SourceBundle::with_limits(
            &[SourceInput::new("later-resource.wf", source.as_bytes())],
            limits.source,
        )
        .expect("bundle");
        let ordinary = check(&bundle, limits, false).expect_err("only the first segment rejects");
        assert_eq!(ordinary.kind(), CompilationFailureKind::Source);
        assert_eq!(ordinary.diagnostics().count(), 1);

        limits.lexer.max_tokens = 20;
        let first_bundle = SourceBundle::with_limits(
            &[SourceInput::new("later-resource.wf", first.as_bytes())],
            limits.source,
        )
        .expect("first segment bundle");
        let first_failure =
            check(&first_bundle, limits, false).expect_err("the earlier source rejection completes");
        assert_eq!(first_failure.kind(), CompilationFailureKind::Source);
        assert_eq!(
            first_failure.render(DiagnosticFormat::Json),
            ordinary.render(DiagnosticFormat::Json)
        );

        let second_bundle = SourceBundle::with_limits(
            &[SourceInput::new("later-resource.wf", second.as_bytes())],
            limits.source,
        )
        .expect("second segment bundle");
        let second_failure = check(&second_bundle, limits, false)
            .expect_err("the later segment alone exceeds the token ceiling");
        assert_eq!(second_failure.kind(), CompilationFailureKind::Resource);

        let independent = check(&bundle, limits, false)
            .expect_err("the later resource stop replaces the earlier source rejection");
        let actual = canonical_syntax(&bundle, limits, false)
            .expect_err("the optimized whole-source path preserves segment failure precedence");
        for failure in [&independent, &actual] {
            assert_eq!(failure.kind(), CompilationFailureKind::Resource);
            assert_eq!(failure.diagnostics().count(), 1);
            assert_eq!(failure.rule_id(), None);
            assert_eq!(failure.record.expected_terminals(), None);
        }
        assert_eq!(
            actual.render(DiagnosticFormat::Json),
            independent.render(DiagnosticFormat::Json)
        );
    }

    #[test]
    fn declaration_boundaries_are_generated_first_words_at_column_zero() {
        for keyword in [
            "alias", "public", "fn", "struct", "enum", "interface", "binding", "const",
            "program", "opaque", "nocopy", "nodrop",
        ] {
            assert!(
                starts_segment(RuleSet::Active, format!("{keyword} ").as_bytes(), false),
                "{keyword}"
            );
            assert!(!starts_segment(
                RuleSet::Active,
                format!(" {keyword} ").as_bytes(),
                false
            ));
            assert!(!starts_segment(
                RuleSet::Active,
                format!("{keyword}_extra ").as_bytes(),
                false
            ));
        }
        for text in ["doc ", "return ", "let ", "entry ", "package ", "fn0 "] {
            assert!(
                !starts_segment(RuleSet::Active, text.as_bytes(), false),
                "{text}"
            );
        }
    }

    #[test]
    fn prefix_empty_source_and_unfinished_quotes_keep_raw_boundaries() {
        assert_eq!(ranges(RuleSet::Active, b"", false), vec![0..0]);
        assert_eq!(
            ranges(RuleSet::Active, b"\nfn a\nfn b\n", false),
            vec![0..1, 1..6, 6..11]
        );
        assert_eq!(
            ranges(RuleSet::Active, b"doc \"unfinished\nfn b\n", false),
            vec![0..16, 16..21]
        );
        assert_eq!(
            ranges(RuleSet::Active, b"fn a\n  fn b\nfn c", false),
            vec![0..12, 12..16]
        );
    }

    #[test]
    fn graph_boundaries_use_identifier_membership_and_row_keywords() {
        for text in [
            "package x",
            "entry run",
            "pkg:",
            "std::io:",
            "other::child:",
        ] {
            assert!(
                starts_segment(RuleSet::Active, text.as_bytes(), true),
                "{text}"
            );
        }
        for text in [" fn", "fn", "Upper", "0_name", "pkg_extra:"] {
            assert_eq!(
                starts_segment(RuleSet::Active, text.as_bytes(), true),
                text == "pkg_extra:",
                "{text}"
            );
        }
        assert_eq!(
            ranges(
                RuleSet::Active,
                b"pkg: []; other: [];\nentry run = pkg;\n",
                true
            ),
            vec![0..20, 20..37]
        );
    }

    /// The corpus sources the equivalence test reads: the flat `.wf` programs
    /// of the conformance cases and of `tests/programs`, and every `.wfg`
    /// graph file beneath them. Nested `.wf` files are module records, which
    /// the module path segments by its own entry points.
    fn corpus_sources() -> Vec<(PathBuf, bool)> {
        fn collect(directory: &Path, flat: bool, found: &mut Vec<(PathBuf, bool)>) {
            let entries = std::fs::read_dir(directory)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
            for entry in entries {
                let path = entry
                    .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()))
                    .path();
                if path.is_dir() {
                    collect(&path, false, found);
                    continue;
                }
                match path.extension().and_then(|extension| extension.to_str()) {
                    Some("wf") if flat => found.push((path, false)),
                    Some("wfg") => found.push((path, true)),
                    _ => {}
                }
            }
        }
        let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("compiler package must live directly under the repository root");
        let mut found = Vec::new();
        for root in [
            repository.join("tests").join("conformance").join("cases"),
            repository.join("tests").join("programs"),
        ] {
            collect(&root, true, &mut found);
        }
        found.sort();
        found
    }

    /// `aligns` lets a whole derivation stand for its independent segments, so
    /// it must never certify a source whose segments would reject. The
    /// oracle is the unshortened segment pass, run on every corpus source
    /// whose whole derivation succeeds and aligns.
    #[test]
    fn an_aligned_whole_derivation_leaves_every_corpus_segment_derivable() {
        let limits = CompilerLimits::default();
        let mut read = 0_usize;
        let mut aligned = 0_usize;
        let mut disagreements = Vec::new();
        for (path, graph) in corpus_sources() {
            let bytes = std::fs::read(&path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
            let name = if graph { "modules.wfg" } else { "corpus.wf" };
            let Ok(bundle) =
                SourceBundle::with_limits(&[SourceInput::new(name, &bytes)], limits.source)
            else {
                continue;
            };
            read += 1;
            let Ok(parsed) = derive_syntax(&bundle, limits, graph, false) else {
                continue;
            };
            if !aligns(&bundle, &parsed, graph) {
                continue;
            }
            aligned += 1;
            if let Err(failure) = check(&bundle, limits, graph) {
                disagreements.push(format!("{}: {failure}", path.display()));
            }
        }
        assert!(
            disagreements.is_empty(),
            "{aligned} of {read} corpus sources aligned; these segments reject: {disagreements:#?}"
        );
        assert!(
            aligned * 2 > read,
            "only {aligned} of {read} corpus sources aligned, too few to witness the equivalence"
        );
    }
}
