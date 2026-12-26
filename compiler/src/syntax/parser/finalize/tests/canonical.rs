use crate::{SourceId, SourceInput};

use super::super::{
    CanonicalCompilerFailure, CanonicalLimit, CanonicalLimits, CanonicalLocation, CanonicalOutcome,
    CanonicalResourceFailure, FinalizeOutcome, audit_canonical, finalize,
};
use super::support::{
    CANONICAL_LIMITS, FINALIZE_LIMITS, reaches_canonical_syntax, rendered_bytes, token_spellings,
    with_parsed,
};

fn audit_source(source: &[u8], audit: impl FnOnce(CanonicalOutcome)) {
    let inputs = [SourceInput::new("format.wf", source)];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("complete derivation must finalize");
        };
        audit(audit_canonical(*finalized, CANONICAL_LIMITS));
    });
}

#[test]
fn exact_empty_and_nonempty_source_forests_publish_canonical_syntax() {
    for source in [
        b"\n".as_slice(),
        b"fn main() -> status: std::process::ExitStatus pure {\n}\n".as_slice(),
        b"const first: i32 = 1_i32;\n\nconst second: i32 = 2_i32;\n".as_slice(),
    ] {
        audit_source(source, |outcome| {
            let CanonicalOutcome::Complete(unit) = outcome else {
                panic!("exact FORM-2 source must pass: {outcome:?}");
            };
            assert_eq!(unit.classified_bundle().source_bundle().len(), 1);
            assert_eq!(unit.root_extent().len(), 1);
        });
    }
}

/// [GRAM-5, RANGE-1, FORM-2] Bool variant guards and comparison guards share
/// the comma-separated guard list; the colon still begins relation conclusions.
#[test]
fn range_bool_variant_guards_round_trip_with_comparison_guards() {
    let source = b"fn inspect(nodes: &[Bool], enabled: Bool) -> result: unit pure contract {\n  requires forall observed(k in 0_u64..nodes^.len) when k < nodes^.len, nodes^[k] is True, enabled is True: k == k;\n} {\n  return unit;\n}\n";
    assert_eq!(rendered_bytes(source).as_deref(), Some(source.as_slice()));
    audit_source(source, |outcome| {
        assert!(
            matches!(outcome, CanonicalOutcome::Complete(_)),
            "Bool variant and comparison guards must render canonically: {outcome:?}"
        );
    });
}

/// [GRAM-5, RANGE-1, FORM-2] a variant relation, plain and negated, is a
/// guard and a conclusion: `is` and `not` are spaced words before the
/// variant's TYPEID, beside comparison guards.
#[test]
fn range_variant_relations_round_trip_as_guards_and_conclusions() {
    let source = b"enum Step {\n  Next();\n  Stop();\n}\n\nfn inspect(steps: &[Step], flags: &[Bool]) -> result: unit pure contract {\n  requires forall observed(k in 0_u64..steps^.len) when k < flags^.len, steps^[k] is not Stop, flags^[k] is True: steps^[k] is Next, k + 1_u64 < steps^.len;\n} {\n  return unit;\n}\n";
    assert_eq!(rendered_bytes(source).as_deref(), Some(source.as_slice()));
    audit_source(source, |outcome| {
        assert!(
            matches!(outcome, CanonicalOutcome::Complete(_)),
            "variant relations must render canonically: {outcome:?}"
        );
    });
}

/// [FORM-2] a `<` or `>` selected by `compare_op` belongs to neither
/// attachment set, so a comparison is spaced while a type-argument list and
/// its `::` delimiter stay compact; the attached spelling of a comparison is
/// not canonical.
#[test]
fn comparison_angles_are_spaced_while_type_application_attaches() {
    let canonical = b"fn probe(a: u64, b: u64, w: u8) -> result: unit pure {\n  let lt = a < b;\n  let ge = a >= b;\n  let wide = cvt::<u8, u32>(w);\n  invariant bound: a <= b + 1_u64;\n  return unit;\n}\n";
    assert_eq!(
        rendered_bytes(canonical).as_deref(),
        Some(canonical.as_slice())
    );
    audit_source(canonical, |outcome| {
        assert!(
            matches!(outcome, CanonicalOutcome::Complete(_)),
            "spaced comparisons and attached type application are canonical: {outcome:?}"
        );
    });
    let attached = b"fn probe(a: u64, b: u64, w: u8) -> result: unit pure {\n  let lt = a<b;\n  let ge = a >= b;\n  let wide = cvt::<u8, u32>(w);\n  invariant bound: a <= b + 1_u64;\n  return unit;\n}\n";
    assert_eq!(
        rendered_bytes(attached).as_deref(),
        Some(canonical.as_slice())
    );
    audit_source(attached, |outcome| {
        assert!(
            matches!(outcome, CanonicalOutcome::SourceIssue(_)),
            "an attached comparison is a FORM-2 rejection: {outcome:?}"
        );
    });
}

#[test]
fn ordered_canonical_sources_keep_independent_forests() {
    let inputs = [
        SourceInput::new("empty.wf", b"\n"),
        SourceInput::new("first.wf", b"const first: i32 = 1_i32;\n"),
        SourceInput::new("second.wf", b"fn second() -> result: unit pure {\n}\n"),
    ];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("ordered canonical bundle must finalize");
        };
        let CanonicalOutcome::Complete(unit) = audit_canonical(*finalized, CANONICAL_LIMITS) else {
            panic!("each ordered source forest must pass independently");
        };
        assert_eq!(unit.root_extent().len(), 3);
        assert_eq!(unit.root_extent()[0].source(), SourceId::from_ordinal(0));
        assert_eq!(unit.root_extent()[1].source(), SourceId::from_ordinal(1));
        assert_eq!(unit.root_extent()[2].source(), SourceId::from_ordinal(2));
    });
}

#[test]
fn nested_blocks_arms_and_requires_follow_tree_depth() {
    let source = br#"fn guarded(value: i32) -> result: unit pure contract {
  requires value == 0_i32;
} {
  match value {
    Some(payload: item) => {
      let drift = item == payload;
    }
    None() => {
      return unit;
    }
  }
}
"#;
    audit_source(source, |outcome| {
        assert!(
            matches!(outcome, CanonicalOutcome::Complete(_)),
            "nested canonical fixture must pass: {outcome:?}"
        );
    });
}

#[test]
fn plain_and_variant_ensures_round_trip_with_clause_joins() {
    let source = br#"fn plain(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  return value;
}

fn selected(value: i32) -> result: Result<i32, i32> pure contract {
  requires value == value;
  ensures when Ok(value: payload): payload == value;
} {
  return Ok<i32, i32>(value: value);
}
"#;
    only_these_trivia_bytes_render(source);
}

#[test]
fn first_gap_mismatch_uses_exact_source_or_deepest_node_location() {
    audit_source(
        b"fn main() -> status: std::process::ExitStatus pure {}",
        |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("one-line block must reject: {outcome:?}");
            };
            assert_eq!(issue.rule(), crate::syntax::parser::SyntaxRule::Form2);
            let CanonicalLocation::SourceNode(path, coordinate) = issue.location() else {
                panic!("inside-item gap must use SourceNode");
            };
            assert_eq!(path.components(), &[0, 0]);
            assert_eq!(coordinate.source(), SourceId::from_ordinal(0));
            assert_eq!(coordinate.start(), coordinate.end());
        },
    );

    audit_source(
        b" fn main() -> status: std::process::ExitStatus pure {\n}\n",
        |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("leading trivia must reject: {outcome:?}");
            };
            let CanonicalLocation::SourceBytes(coordinate) = issue.location() else {
                panic!("source-leading gap must use SourceBytes");
            };
            assert_eq!(coordinate.start().value(), 0);
            assert_eq!(coordinate.end().value(), 1);
        },
    );

    audit_source(
        b"fn main() -> status: std::process::ExitStatus pure {\n}",
        |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("missing final LF must reject: {outcome:?}");
            };
            let CanonicalLocation::SourceBytes(coordinate) = issue.location() else {
                panic!("source-final gap must use SourceBytes");
            };
            assert_eq!(coordinate.start(), coordinate.end());
        },
    );

    audit_source(
        b"const first: i32 = 1_i32;\nconst second: i32 = 2_i32;\n",
        |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("missing inter-item blank line must reject: {outcome:?}");
            };
            assert!(matches!(
                issue.location(),
                CanonicalLocation::SourceBytes(_)
            ));
        },
    );
}

#[test]
fn inside_item_blank_line_fix_preserves_canonical_gap_and_coordinate() {
    let source = b"fn value() -> result: u32 pure {\n\n  return 0_u32;\n}\n";
    audit_source(source, |outcome| {
        let CanonicalOutcome::SourceIssue(issue) = outcome else {
            panic!("an inside-item blank line must reject: {outcome:?}");
        };
        assert_eq!(issue.expected, "\n  ");
        assert_eq!(issue.found, "\n\n  ");
        assert_eq!(
            issue.mechanical_fix().as_deref(),
            Some(
                "make the change below to reach the canonical layout; it gives the bytes FORM-2 requires between two terminals [FORM-2]: line 1 between `{` and `return`: write \"\\n  \" instead of \"\\n\\n  \""
            )
        );
        let CanonicalLocation::SourceNode(_, coordinate) = issue.location() else {
            panic!("the first mismatch is inside one item");
        };
        let gap_start = source
            .windows(2)
            .position(|pair| pair == b"\n\n")
            .unwrap_or(usize::MAX);
        assert_eq!(coordinate.start().value(), gap_start as u64);
        assert_eq!(coordinate.end().value(), (gap_start + 4) as u64);
    });
    audit_source(
        b"fn value() -> result: u32 pure {\n  return 0_u32;\n}\n",
        |outcome| {
            assert!(matches!(outcome, CanonicalOutcome::Complete(_)));
        },
    );
    audit_source(
        b"fn value() -> result: u32 pure {\n  return 0_u32;\n}\n\n\nfn other() -> result: unit pure {\n  return unit;\n}\n",
        |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("extra blank line between items must reject: {outcome:?}");
            };
            assert!(matches!(issue.location(), CanonicalLocation::SourceBytes(_)));
            assert_eq!(
                issue.mechanical_fix().as_deref(),
                Some(
                    "make the change below to reach the canonical layout; it gives the bytes FORM-2 requires between two terminals [FORM-2]: line 3 between `}` and `fn`: write \"\\n\\n\" instead of \"\\n\\n\\n\""
                )
            );
        },
    );
}

#[test]
fn zero_item_source_has_one_exact_lf_form() {
    audit_source(b"", |outcome| {
        let CanonicalOutcome::SourceIssue(issue) = outcome else {
            panic!("zero-byte source must fail FORM-2: {outcome:?}");
        };
        let CanonicalLocation::SourceBytes(coordinate) = issue.location() else {
            panic!("zero-item source mismatch must use SourceBytes");
        };
        assert_eq!(coordinate.start().value(), 0);
        assert_eq!(coordinate.end().value(), 0);
    });
}

#[test]
fn ordered_sources_stop_at_the_first_form2_mismatch() {
    let inputs = [
        SourceInput::new("first.wf", b"fn first() -> result: unit pure {\n}\n"),
        SourceInput::new("second.wf", b"fn second() -> result: unit pure {}"),
        SourceInput::new("third.wf", b"fn third() -> result: unit pure {}"),
    ];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("ordered bundle must finalize");
        };
        let CanonicalOutcome::SourceIssue(issue) = audit_canonical(*finalized, CANONICAL_LIMITS)
        else {
            panic!("second source must provide first FORM-2 mismatch");
        };
        let coordinate = match issue.location() {
            CanonicalLocation::SourceBytes(coordinate)
            | CanonicalLocation::SourceNode(_, coordinate) => coordinate,
        };
        assert_eq!(coordinate.source(), SourceId::from_ordinal(1));
    });
}

#[test]
fn tree_mutation_with_the_original_tape_cannot_publish_canonical_syntax() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n}\n";
    let inputs = [SourceInput::new("mutated.wf", source)];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(mut finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("fixture must finalize before the consistency edit");
        };
        let Some(node) = finalized
            .topology
            .nodes
            .iter_mut()
            .find(|node| node.production == crate::syntax::grammar::Production::FnDecl)
        else {
            panic!("fixture must contain fn_decl");
        };
        node.production = crate::syntax::grammar::Production::Item;
        assert!(matches!(
            audit_canonical(*finalized, CANONICAL_LIMITS),
            CanonicalOutcome::CompilerFailure(CanonicalCompilerFailure::InvalidFinalizedTree)
        ));
    });

    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(mut finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("fixture must finalize before the consistency edit");
        };
        finalized.topology.terminals[0].local_ordinal = 1;
        assert!(matches!(
            audit_canonical(*finalized, CANONICAL_LIMITS),
            CanonicalOutcome::CompilerFailure(
                CanonicalCompilerFailure::TerminalBindingDisagreement
            )
        ));
    });
}

#[test]
fn canonical_audit_resource_edges_are_explicit_and_deterministic() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n}\n";
    let cases = [
        (
            CanonicalLimit::Work,
            CanonicalLimits {
                max_work: 0,
                ..CANONICAL_LIMITS
            },
        ),
        (
            CanonicalLimit::SourceBytes,
            CanonicalLimits {
                max_source_bytes: 0,
                ..CANONICAL_LIMITS
            },
        ),
        (
            CanonicalLimit::TotalSourceBytes,
            CanonicalLimits {
                max_total_source_bytes: 0,
                ..CANONICAL_LIMITS
            },
        ),
        (
            CanonicalLimit::Gaps,
            CanonicalLimits {
                max_gaps: 0,
                ..CANONICAL_LIMITS
            },
        ),
    ];
    for (expected, limits) in cases {
        let inputs = [SourceInput::new("resource.wf", source)];
        with_parsed(&inputs, |parsed| {
            let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
                panic!("resource fixture must finalize");
            };
            let outcome = audit_canonical(*finalized, limits);
            assert!(
                matches!(
                    outcome,
                    CanonicalOutcome::ResourceFailure(
                        CanonicalResourceFailure::LimitExceeded { limit, .. }
                    ) if limit == expected
                ),
                "unexpected {expected:?} result: {outcome:?}"
            );
        });
    }

    let noncanonical = b"fn main() -> status: std::process::ExitStatus pure {}";
    let inputs = [SourceInput::new("path.wf", noncanonical)];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("path fixture must finalize");
        };
        let outcome = audit_canonical(
            *finalized,
            CanonicalLimits {
                max_path_components: 0,
                ..CANONICAL_LIMITS
            },
        );
        assert!(matches!(
            outcome,
            CanonicalOutcome::ResourceFailure(CanonicalResourceFailure::LimitExceeded {
                limit: CanonicalLimit::PathComponents,
                ..
            })
        ));
    });
}

/// Asserts that a source is canonical and no token-preserving trivia edit is.
///
/// The renderer is held to the same fixtures: canonical bytes must render to
/// themselves, so every layout rule pinned here is pinned in both directions.
fn only_these_trivia_bytes_render(canonical: &[u8]) {
    assert!(reaches_canonical_syntax(canonical));
    assert_eq!(rendered_bytes(canonical).as_deref(), Some(canonical));
    let canonical_tokens = token_spellings(canonical).expect("canonical tokens");
    let trivia_positions: Vec<_> = canonical
        .iter()
        .enumerate()
        .filter_map(|(index, byte)| matches!(byte, b' ' | b'\n').then_some(index))
        .collect();
    assert!(!trivia_positions.is_empty());
    for position in trivia_positions {
        let mut removed = canonical.to_vec();
        removed.remove(position);
        let mut duplicated = canonical.to_vec();
        duplicated.insert(position, canonical[position]);

        let mut replaced = canonical.to_vec();
        replaced[position] = if canonical[position] == b' ' {
            b'\n'
        } else {
            b' '
        };
        // Whatever a mutation derives, rendering it lands on canonical bytes
        // and stays there. A mutation that keeps the token stream renders back
        // to `canonical`; one that changes it renders that other program. The
        // fixed point is what holds for both, so it is what is asserted.
        for mutation in [&removed, &duplicated, &replaced] {
            let same_tokens = token_spellings(mutation).as_ref() == Some(&canonical_tokens);
            if same_tokens {
                assert!(
                    !reaches_canonical_syntax(mutation),
                    "changing canonical trivia at byte {position} unexpectedly stayed canonical: {:?}",
                    String::from_utf8_lossy(mutation)
                );
            }
            let Some(rendered) = rendered_bytes(mutation) else {
                continue;
            };
            if same_tokens {
                assert_eq!(rendered.as_slice(), canonical);
            }
            assert!(reaches_canonical_syntax(&rendered));
            assert_eq!(rendered_bytes(&rendered).as_ref(), Some(&rendered));
        }
    }
}

/// Removing the separator between `move` and its operand changes the tokens:
/// `movetaken` is a valid bare place, not a noncanonical explicit move.
#[test]
fn copy_and_consuming_destructuring_keep_distinct_canonical_tokens() {
    let consuming = b"fn probe() -> result: unit pure {\n  let Tree(left: kept, ..) = move taken;\n  return unit;\n}\n";
    let copy = b"fn probe() -> result: unit pure {\n  let Tree(left: kept, ..) = movetaken;\n  return unit;\n}\n";
    assert_ne!(token_spellings(consuming), token_spellings(copy));
    only_these_trivia_bytes_render(consuming);
    only_these_trivia_bytes_render(copy);
}

#[test]
fn generated_trivia_mutations_never_bypass_the_exact_forest_renderer() {
    only_these_trivia_bytes_render(b"const first: i32 = 1_i32;\n\nfn main() -> status: std::process::ExitStatus pure {\n  let value = 2_i32;\n  return unit;\n}\n");
}

/// Ordinary typed parameters use the same canonical function header.
const ORDINARY_HEADER_HEADER: &[u8] = b"fn main(args: std::text::Args, cwd: std::fs::DirectoryRead, out: std::io::OutputStream, err: std::io::OutputStream, files: std::io::HandleFactory) -> status: std::process::ExitStatus writes(cwd) {";

const ORDINARY_HEADER: &[u8] = b"fn main(args: std::text::Args, cwd: std::fs::DirectoryRead, out: std::io::OutputStream, err: std::io::OutputStream, files: std::io::HandleFactory) -> status: std::process::ExitStatus writes(cwd) {\n  return unit;\n}\n";

#[test]
fn ordinary_parameter_headers_follow_form2() {
    // C2 removes program_kind and input_label; ordinary parameters retain
    // FORM-2 exact trivia, including the negative mutation sweep.
    assert!(ORDINARY_HEADER.starts_with(ORDINARY_HEADER_HEADER));
    only_these_trivia_bytes_render(ORDINARY_HEADER);
}

/// The property the corpus migration rests on: a transform may produce any
/// layout it likes as long as the bytes parse, because rendering makes them
/// canonical. Each pair below holds the token stream fixed and varies only
/// trivia, so the rendered bytes must be the canonical spelling of that same
/// program rather than some other one.
#[test]
fn rendering_normalizes_any_parseable_layout_onto_canonical_bytes() {
    for (sloppy, canonical) in [
        // No trivia at all where FORM-2 requires a break.
        (
            b"fn main() -> status: std::process::ExitStatus pure {}".as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n}\n".as_slice(),
        ),
        // Leading trivia, which no canonical source carries.
        (
            b" fn main() -> status: std::process::ExitStatus pure {\n}\n".as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n}\n".as_slice(),
        ),
        // A missing final newline.
        (
            b"fn main() -> status: std::process::ExitStatus pure {\n}".as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n}\n".as_slice(),
        ),
        // Wrong indentation and a run of blank lines inside a body.
        (
            b"fn main() -> status: std::process::ExitStatus pure {\n\n\n        let value = 2_i32;\n   return std::process::exit_status(code: 0_u8);\n}\n"
                .as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n  let value = 2_i32;\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice(),
        ),
        // Two top-level items run together; FORM-2 separates them by a blank
        // line, which no amount of local spacing repair would supply.
        (
            b"const first: i32 = 1_i32;\nconst second: i32 = 2_i32;\n".as_slice(),
            b"const first: i32 = 1_i32;\n\nconst second: i32 = 2_i32;\n".as_slice(),
        ),
        // The join line, emitted rather than recognized. A migration writing
        // `if`/`else` from a `match` produces the close and the `else` with no
        // idea they share a line; the renderer is what puts them there.
        (
            b"fn main() -> status: std::process::ExitStatus pure {\nlet flag = True();\nif flag {\nlet then_value = flag;\n}\nelse\n{\nlet else_value = flag;\n}\nreturn unit;\n}\n".as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let then_value = flag;\n  } else {\n    let else_value = flag;\n  }\n  return unit;\n}\n".as_slice(),
        ),
        // A flattened `else if` chain, likewise joined by the renderer.
        (
            b"fn main() -> status: std::process::ExitStatus pure {\nlet flag = True();\nif flag {\nlet first = flag;\n} else if flag {\nlet second = flag;\n} else {\nlet third = flag;\n}\nreturn unit;\n}\n".as_slice(),
            b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let first = flag;\n  } else if flag {\n    let second = flag;\n  } else {\n    let third = flag;\n  }\n  return unit;\n}\n".as_slice(),
        ),
    ] {
        assert!(!reaches_canonical_syntax(sloppy));
        assert_eq!(rendered_bytes(sloppy).as_deref(), Some(canonical));
        assert!(reaches_canonical_syntax(canonical));
    }
}

/// A source holding no item is one newline, from the emitter side too.
#[test]
fn an_item_free_source_renders_as_one_newline() {
    assert_eq!(rendered_bytes(b"").as_deref(), Some(b"\n".as_slice()));
    assert_eq!(rendered_bytes(b"\n\n\n").as_deref(), Some(b"\n".as_slice()));
}

/// FORM-2's join line. `if_stmt` and `value_if` are the only productions
/// owning two brace blocks, and the close-and-open line `} else {` is a
/// rendering no v0.22 production produced. The `requires` block's `} {` is
/// the precedent both follow.
#[test]
fn if_else_renders_its_join_line_and_indents_both_blocks() {
    // An else-free `if`: one block, ordinary break after the close.
    only_these_trivia_bytes_render(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let then_value = flag;\n  }\n  return unit;\n}\n",
    );
    // A braced `else`: two blocks joined by `} else {` on one line.
    only_these_trivia_bytes_render(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let then_value = flag;\n  } else {\n    let else_value = flag;\n  }\n  return unit;\n}\n",
    );
    // An `else if` chain: the nested `if_stmt` owns the second block, so the
    // outer node has one pair plus an `else`, and still suppresses its break.
    only_these_trivia_bytes_render(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let first = flag;\n  } else if flag {\n    let second = flag;\n  } else {\n    let third = flag;\n  }\n  return unit;\n}\n",
    );
    // A `value_if` initializer delivers from both branches.
    only_these_trivia_bytes_render(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  let picked = if flag {\n    give 1_i32;\n  } else {\n    give 2_i32;\n  }\n  return unit;\n}\n",
    );
    // A three-deep chain renders flat: every arm sits at one indent level.
    // This is structural, not a special case. An else-position `if_stmt`
    // begins after the then-block's closing brace, so it is inside no brace
    // pair of its parent and `inside_body` leaves it at the outer format
    // depth. Nothing in the depth computation mentions `if_stmt`, and
    // `has_else` is read only when suppressing the break after a close
    // brace. Do not add a special case here: depth would then accumulate and
    // this fixture would indent each arm one level deeper.
    only_these_trivia_bytes_render(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let flag = True();\n  if flag {\n    let first = flag;\n  } else if flag {\n    let second = flag;\n  } else if flag {\n    let third = flag;\n  } else {\n    let fourth = flag;\n  }\n  return unit;\n}\n",
    );
}

/// Match arm `else` does not own an if continuation. Grammar permits a
/// following arm so GRAM-12 can reject its position after FORM-2 succeeds.
#[test]
fn match_else_arms_keep_the_ordinary_block_boundary() {
    let source =
        include_bytes!("../../../../../../tests/conformance/cases/gram12-neg-else-not-final.wf");
    only_these_trivia_bytes_render(source);
    assert_eq!(rendered_bytes(source).as_deref(), Some(source.as_slice()));
}

#[test]
fn counted_range_attaches_its_endpoints_and_round_trips_canonically() {
    // `(` remains in FORM-2's general right-attachment set, so the affine
    // parenthesized factor is `*(...)`, with no proof-syntax exception.
    let canonical = b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in lower..upper,\n    invariant limit: index + 1_u64 *(1_u64) <= upper\n  ) {\n    break @range;\n  }\n  return unit;\n}\n";
    only_these_trivia_bytes_render(canonical);
    let sloppy = b"fn probe(lower:u64,upper:u64)->result:unit pure{\nfor @range( index in lower .. upper,invariant limit : index+1_u64 * ( 1_u64 ) <= upper){\nbreak @range;\n}\nreturn unit;\n}\n";
    assert_eq!(
        rendered_bytes(sloppy).as_deref(),
        Some(canonical.as_slice())
    );
    assert_eq!(
        rendered_bytes(canonical).as_deref(),
        Some(canonical.as_slice())
    );
}

#[test]
fn a_counted_header_without_an_invariant_stays_on_one_line() {
    // FORM-2 breaks a loop header apart only to set its `header_invariant`
    // clauses on their own lines. A counted `for` whose header is nothing but
    // its binding has no invariant to set apart, so the whole header stays on
    // one line and the three-line spelling of that same header is rejected.
    let canonical = b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (index in lower..upper) {\n    break @range;\n  }\n  for (other in lower..upper) {\n  }\n  return unit;\n}\n";
    only_these_trivia_bytes_render(canonical);
    let sloppy = b"fn probe(lower:u64,upper:u64)->result:unit pure{\nfor @range(\n  index in lower..upper\n){\nbreak @range;\n}\nfor( other in lower .. upper ){}\nreturn unit;\n}\n";
    assert_eq!(
        rendered_bytes(sloppy).as_deref(),
        Some(canonical.as_slice())
    );
    assert_eq!(
        rendered_bytes(canonical).as_deref(),
        Some(canonical.as_slice())
    );
}

#[test]
fn local_invariant_certificates_render_their_header_and_steps_canonically() {
    let canonical = b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant ordered: left + 1_i32 <= right + 1_i32 {\n    use left times (left <= right);\n    use earlier(left);\n  }\n  return unit;\n}\n";
    only_these_trivia_bytes_render(canonical);
    let sloppy = b"fn probe(left:i32,right:i32)->result:unit pure{ invariant ordered : left+1_i32 <= right+1_i32 { use left times ( left <= right ); use earlier( left ); } return unit; }";
    assert_eq!(
        rendered_bytes(sloppy).as_deref(),
        Some(canonical.as_slice())
    );
    assert_eq!(
        rendered_bytes(canonical).as_deref(),
        Some(canonical.as_slice())
    );
}

/// The forms v0.60 adds render, and the one new stated space is emitted.
///
/// [FORM-2] makes `heap_decl` a line-bearing item, so `program no_heap;` takes
/// its own line and the blank line every top-level item pair gets. The range
/// step, the payload step and `&` are all attachment members, so `&run[lo..hi]`,
/// `node.Some.value`, `&node^.left` and `part: &[Int]` render compactly
/// with no sentence of their own. The single exception is a destructuring
/// consume's rest marker, which takes exactly one space after its preceding
/// `,` — so `, ..` is canonical and `,..` is not, while `Leaf(..)` keeps the
/// left attachment of `(` and takes no space at all.
#[test]
fn the_forms_the_amendment_adds_render_canonically() {
    let canonical = b"program no_heap;\n\nfn probe(part: &[Int], node: &Tree, run: &Slots<Int, 4>, lo: u64, hi: u64) -> result: unit pure {\n  let whole = &run[lo..hi];\n  let through = &node^.left;\n  let payload = node.Some.value;\n  let slice_read = part[lo];\n  let Tree(left: kept, ..) = move taken;\n  let Leaf(..) = move spare;\n  return unit;\n}\n";
    only_these_trivia_bytes_render(canonical);
    let sloppy = b"program  no_heap ;\nfn probe(part:&[Int],node:&Tree,run:&Slots<Int,4>,lo:u64,hi:u64)->result:unit pure{\nlet whole = & run [ lo .. hi ];\nlet through = & node ^ . left;\nlet payload = node . Some . value;\nlet slice_read = part [ lo ];\nlet Tree(left: kept,..) = move taken;\nlet Leaf( .. ) = move spare;\nreturn unit;\n}\n";
    assert!(!reaches_canonical_syntax(sloppy));
    assert_eq!(
        rendered_bytes(sloppy).as_deref(),
        Some(canonical.as_slice())
    );
    assert_eq!(
        rendered_bytes(canonical).as_deref(),
        Some(canonical.as_slice())
    );
}

#[test]
fn ordinary_loop_header_invariants_use_the_same_multiline_layout() {
    let canonical = b"fn probe(value: i32) -> result: unit pure {\n  loop @again (\n    invariant stable: value <= value\n  ) {\n    break @again;\n  }\n  return unit;\n}\n";
    only_these_trivia_bytes_render(canonical);
    let sloppy = b"fn probe(value:i32)->result:unit pure{ loop @again(invariant stable : value <= value){ break @again; } return unit; }";
    assert_eq!(
        rendered_bytes(sloppy).as_deref(),
        Some(canonical.as_slice())
    );
}

/// The reference suffix attaches on its left, while arithmetic/comparison
/// operators and assignment retain their ordinary spaces [FORM-2].
#[test]
fn caret_attaches_to_places_without_absorbing_the_following_operator() {
    let canonical = b"fn probe(p: &u64, q: &u64) -> result: unit reads(q), writes(p) {\n  let sum = p^ +wrap q^;\n  let greater = p^ > q^;\n  set p^ = q^;\n  return unit;\n}\n";
    let spaced = b"fn probe(p: &u64, q: &u64) -> result: unit reads(q), writes(p) {\n  let sum = p ^+wrap q ^;\n  let greater = p ^>q ^;\n  set p ^=q ^;\n  return unit;\n}\n";
    assert!(reaches_canonical_syntax(canonical));
    assert!(!reaches_canonical_syntax(spaced));
    assert_eq!(
        rendered_bytes(spaced).as_deref(),
        Some(canonical.as_slice())
    );
}

/// The trivia before, between and after a source's tokens, each with the
/// offset it begins at. The sources compared here hold only spaces and line
/// feeds outside their tokens.
fn trivia_gaps(bytes: &[u8], tokens: &[Vec<u8>]) -> Vec<(usize, Vec<u8>)> {
    let mut gaps = Vec::new();
    let mut cursor = 0;
    for token in tokens {
        let blanks = bytes[cursor..]
            .iter()
            .take_while(|byte| **byte == b' ' || **byte == b'\n')
            .count();
        gaps.push((cursor, bytes[cursor..cursor + blanks].to_vec()));
        cursor += blanks;
        assert!(
            bytes[cursor..].starts_with(token),
            "each token follows the trivia before it"
        );
        cursor += token.len();
    }
    gaps.push((cursor, bytes[cursor..].to_vec()));
    gaps
}

const FOUR_LAYOUT_FAULTS: &[u8] = b"fn helper() -> result: u64 pure {\n  return 1_u64;\n}\n\n\nfn main() -> status: std::process::ExitStatus pure {\n  let a =  1_u64;\n  let b = a +wrap\n    2_u64;\n\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// A function whose twenty-five `let` statements each carry a double space.
fn twenty_five_layout_faults() -> String {
    let mut source = String::from("fn many() -> result: unit pure {\n");
    for index in 0..25 {
        source.push_str(&format!("  let v{index} =  1_u64;\n"));
    }
    source.push_str("  return unit;\n}\n");
    source
}

/// [FORM-2, DIAG-1] the audit reports the first difference only, and its
/// repair lists the other three beside it.
#[test]
fn the_first_rejection_names_one_gap_and_its_repair_lists_every_one() {
    audit_source(FOUR_LAYOUT_FAULTS, |outcome| {
        let CanonicalOutcome::SourceIssue(issue) = outcome else {
            panic!("four layout faults must reject: {outcome:?}");
        };
        // The rejection itself is the first fault alone.
        assert_eq!(issue.expected, "\n\n");
        assert_eq!(issue.found, "\n\n\n");
        assert_eq!(issue.difference_count, 4);
        assert_eq!(issue.differences.len(), 4);
        assert_eq!(
            issue.mechanical_fix().as_deref(),
            Some(
                "make all 4 changes below to reach the canonical layout, then compile again; each gives the bytes FORM-2 requires between two terminals [FORM-2]: line 3 between `}` and `fn`: write \"\\n\\n\" instead of \"\\n\\n\\n\"; line 7 between `=` and `1_u64`: write \" \" instead of \"  \"; line 8 between `+wrap` and `2_u64`: write \" \" instead of \"\\n    \"; line 9 between `;` and `return`: write \"\\n  \" instead of \"\\n\\n  \""
            )
        );
    });
    // Making all four changes is what rendering does.
    assert_eq!(
        rendered_bytes(FOUR_LAYOUT_FAULTS).as_deref(),
        Some(
            b"fn helper() -> result: u64 pure {\n  return 1_u64;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let a = 1_u64;\n  let b = a +wrap 2_u64;\n  return std::process::exit_status(code: 0_u8);\n}\n"
                .as_slice()
        )
    );
}

/// [FORM-2] the listed gaps are exactly the ones rendering changes: an
/// oracle that compares the source and its rendering gap by gap, with the
/// leading, trailing, same-line and multi-line cases, and more faults than a
/// repair names.
#[test]
fn the_listed_differences_are_exactly_the_gaps_rendering_changes() {
    let many = twenty_five_layout_faults();
    let sources: [&[u8]; 6] = [
        FOUR_LAYOUT_FAULTS,
        b"\n\nfn main() -> status: std::process::ExitStatus pure {\n}\n",
        b"fn main() -> status: std::process::ExitStatus pure {\n}",
        b"fn main() -> status: std::process::ExitStatus pure {\n}\n\n\n",
        b"fn main() -> status: std::process::ExitStatus pure { }\n",
        many.as_bytes(),
    ];
    for source in sources {
        let canonical = rendered_bytes(source).expect("the fixture derives");
        let tokens = token_spellings(source).expect("the fixture lexes");
        let found = trivia_gaps(source, &tokens);
        let wanted = trivia_gaps(&canonical, &tokens);
        let mut differing = Vec::new();
        for (found_gap, wanted_gap) in found.iter().zip(&wanted) {
            if found_gap.1 != wanted_gap.1 {
                differing.push((found_gap, wanted_gap));
            }
        }
        assert!(!differing.is_empty(), "the fixture is not canonical");
        audit_source(source, |outcome| {
            let CanonicalOutcome::SourceIssue(issue) = outcome else {
                panic!("a non-canonical fixture must reject: {outcome:?}");
            };
            assert_eq!(
                issue.difference_count,
                u64::try_from(differing.len()).expect("small count")
            );
            assert_eq!(issue.differences.len(), differing.len().min(20));
            for (listed, (found_gap, wanted_gap)) in issue.differences.iter().zip(&differing) {
                assert_eq!(listed.found.as_bytes(), found_gap.1.as_slice());
                assert_eq!(listed.expected.as_bytes(), wanted_gap.1.as_slice());
                let line = source[..found_gap.0]
                    .iter()
                    .filter(|byte| **byte == b'\n')
                    .count()
                    + 1;
                assert_eq!(listed.line, u64::try_from(line).expect("small line"));
            }
            // The rejection names the first of them.
            assert_eq!(issue.differences[0].found, issue.found);
            assert_eq!(issue.differences[0].expected, issue.expected);
        });
    }
}

/// [FORM-2] a repair names a bounded number of gaps and counts the rest.
#[test]
fn a_repair_past_the_listing_bound_counts_the_rest() {
    audit_source(twenty_five_layout_faults().as_bytes(), |outcome| {
        let CanonicalOutcome::SourceIssue(issue) = outcome else {
            panic!("twenty-five layout faults must reject: {outcome:?}");
        };
        assert_eq!(issue.difference_count, 25);
        assert_eq!(issue.differences.len(), 20);
        let fix = issue.mechanical_fix().expect("a rejection lists its gaps");
        // The lead says how many gaps differ and how many the sentence names.
        assert!(
            fix.starts_with("25 gaps differ from the canonical layout; make the 20 changes below"),
            "{fix}"
        );
        assert!(fix.ends_with("; and 5 more after these"), "{fix}");
    });
}

/// What an audit of one source under one work ceiling came to, as far as the
/// repair goes.
#[derive(Debug, Eq, PartialEq)]
enum Reached {
    ResourceFailure,
    Rejection(Option<String>),
    Other,
}

fn reached_under(source: &[u8], max_work: u64) -> Reached {
    let inputs = [SourceInput::new("format.wf", source)];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("complete derivation must finalize");
        };
        let limits = CanonicalLimits {
            max_work,
            ..CANONICAL_LIMITS
        };
        match audit_canonical(*finalized, limits) {
            CanonicalOutcome::ResourceFailure(_) => Reached::ResourceFailure,
            CanonicalOutcome::SourceIssue(issue) => Reached::Rejection(issue.mechanical_fix()),
            _ => Reached::Other,
        }
    })
}

/// [FORM-2, DIAG-1] the walk that lists the gaps has a work ceiling of its
/// own: the audit stops at the first fault, so a source it rejects with little
/// work may be too long to list. The rejection is then still the audit's,
/// without a list, and not a resource failure.
#[test]
fn a_repair_past_the_work_ceiling_leaves_the_rejection_without_a_list() {
    let source = twenty_five_layout_faults();
    let source = source.as_bytes();
    assert!(matches!(
        reached_under(source, CANONICAL_LIMITS.max_work),
        Reached::Rejection(Some(_))
    ));
    assert_eq!(reached_under(source, 0), Reached::ResourceFailure);
    // The smallest ceiling the audit itself fits under, found by bisection.
    let (mut below, mut at) = (0, CANONICAL_LIMITS.max_work);
    while at - below > 1 {
        let middle = below + (at - below) / 2;
        if reached_under(source, middle) == Reached::ResourceFailure {
            below = middle;
        } else {
            at = middle;
        }
    }
    assert_eq!(reached_under(source, at), Reached::Rejection(None));
}

/// [FORM-2] the repair lists the gaps of the source the rejection is in, not
/// those of the first source of the bundle.
#[test]
fn the_listed_gaps_belong_to_the_rejected_source() {
    let inputs = [
        SourceInput::new(
            "first.wf",
            b"fn first() -> result: unit pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  return unit;\n}\n",
        ),
        SourceInput::new(
            "second.wf",
            b"fn second() -> result: unit pure {\n  let a =  1_u64;\n  let b = 2_u64;\n  let c =  3_u64;\n  return unit;\n}\n",
        ),
    ];
    with_parsed(&inputs, |parsed| {
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
            panic!("two sources must finalize");
        };
        let CanonicalOutcome::SourceIssue(issue) = audit_canonical(*finalized, CANONICAL_LIMITS)
        else {
            panic!("a non-canonical second source must reject");
        };
        assert_eq!(
            issue.location().coordinate().source(),
            SourceId::from_ordinal(1)
        );
        assert_eq!(issue.difference_count, 2);
        let lines: Vec<u64> = issue.differences.iter().map(|gap| gap.line).collect();
        assert_eq!(lines, [2, 4]);
        assert!(
            issue
                .mechanical_fix()
                .is_some_and(|fix| fix.starts_with("make all 2 changes below")),
        );
    });
}
