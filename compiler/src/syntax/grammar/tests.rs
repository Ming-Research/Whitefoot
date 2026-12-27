#![allow(clippy::panic)]

use super::{
    DecisionKind, GrammarNodeKind, LookaheadPredicate, Production, decisions,
    grammar_node, productions,
};
use crate::syntax::terminal::{
    ALL_FIXED_TERMINALS, ALL_TERMINAL_PREDICATES, FixedTerminal, TerminalPredicate,
};

use super::generated::DECISIONS;

/// The rows of [GRAM-9]'s first table in `specification`: each production it
/// names, in order.
fn gram9_owners(specification: &str) -> Vec<String> {
    let rule = specification
        .split("\n[GRAM-9] ")
        .nth(1)
        .expect("the specification has GRAM-9");
    let table = rule
        .split("| Production | Atom-only occurrence |\n| --- | --- |\n")
        .nth(1)
        .expect("GRAM-9 has its occurrence table");
    table
        .lines()
        .take_while(|line| line.starts_with('|'))
        .map(|line| {
            line.split('`')
                .nth(1)
                .expect("a row names its production")
                .to_owned()
        })
        .collect()
}

/// The name a production has in the specification.
fn written_name(production: Production) -> String {
    let mut name = String::new();
    for character in format!("{production:?}").chars() {
        if character.is_ascii_uppercase() && !name.is_empty() {
            name.push('_');
        }
        name.push(character.to_ascii_lowercase());
    }
    name
}

/// The occurrences marked atom-only are the ones the specification's GRAM-9
/// table lists, no more and no fewer.
#[test]
fn atom_only_provenance_matches_the_gram9_occurrence_table() {
    let expected = [
        (Production::AtomList, 2),
        (Production::Fieldinit, 1),
        (Production::InfixTail, 1),
        (Production::TruthApply, 2),
        (Production::Psuffix, 1),
        (Production::RangeTail, 1),
        (Production::ForBinding, 2),
    ];
    let mut listed = gram9_owners(crate::ACTIVE_KERNEL_SPEC_TEXT);
    listed.sort();
    let mut owners = expected
        .iter()
        .map(|(production, _)| written_name(*production))
        .collect::<Vec<_>>();
    owners.sort();
    assert_eq!(owners, listed);
    marks(&expected, 10);
}

fn marks(expected: &[(Production, usize)], total: usize) {
    let mut marked = 0;
    for &production in productions() {
        let count = expected
            .iter()
            .find_map(|&(owner, count)| (owner == production).then_some(count))
            .unwrap_or(0);
        let mut atom_references = 0;
        let mut nodes = vec![production.root()];
        while let Some(id) = nodes.pop() {
            let node = grammar_node(id).expect("generated source node");
            // References are leaves of their owner's source EBNF; following
            // a production root would count another owner's occurrences.
            if node.kind() == GrammarNodeKind::Production(Production::Atom) {
                atom_references += 1;
                assert_eq!(node.is_atom_only_reference(), count != 0, "{production:?}");
                marked += usize::from(node.is_atom_only_reference());
            } else {
                assert!(!node.is_atom_only_reference(), "{production:?}: {node:?}");
            }
            nodes.extend_from_slice(node.children());
        }
        if count != 0 {
            assert_eq!(atom_references, count, "{production:?}");
        }
    }
    // `expr` and `affine_factor` both admit calls as alternatives, so their
    // atom references contribute none of the GRAM-9 occurrences.
    assert_eq!(marked, total);
}

/// An independent linear scan of the provenance rows checks every generated
/// lookup bucket, including absent predicates and the source-end sentinel.
#[test]
fn first_predicate_index_preserves_every_original_row_in_order() {
    for decision in DECISIONS {
        for predicate in ALL_TERMINAL_PREDICATES
            .into_iter()
            .map(LookaheadPredicate::Terminal)
            .chain([LookaheadPredicate::SourceEnd])
        {
            let expected: Vec<_> = decision
                .rows()
                .iter()
                .filter(|row| row.position(0).unwrap().predicate() == predicate)
                .collect();
            let actual: Vec<_> = decision.rows_starting_with(predicate).collect();
            assert_eq!(actual, expected, "{decision:?}, {predicate:?}");
        }
    }
}

/// Compare the indexed selector with the original complete-row judgment on
/// every two-token combination, every one-token tail, and source end. Real
/// classification retains `unit`'s simultaneous fixed/literal membership.
#[test]
fn indexed_selection_matches_a_linear_scan_for_all_token_pairs() {
    let mut source = ALL_FIXED_TERMINALS
        .into_iter()
        .map(FixedTerminal::spelling)
        .collect::<Vec<_>>()
        .join(" ");
    source.push_str(" name Type @label cvt.wrap 0_u64 \"text\" 17");
    indexed_selection_matches(&source);
}

fn indexed_selection_matches(source: &str) {
    use crate::syntax::parser::{DecisionSelection, Work, select_arm};
    use crate::{
        ClassifiedToken, CompilerLimits, LexOutcome, SourceBundle, SourceInput, TerminalOutcome,
        classify_terminals, lex,
    };

    let limits = CompilerLimits::default();
    let bundle = SourceBundle::with_limits(
        &[SourceInput::new("lookahead.wf", source.as_bytes())],
        limits.source,
    )
    .unwrap();
    let LexOutcome::Complete(lexed) = lex(&bundle, limits.lexer) else {
        panic!("terminal witnesses must lex");
    };
    let TerminalOutcome::Complete(classified) =
        classify_terminals(&lexed, crate::ACTIVE_KERNEL_SPEC_HASH, limits.terminals)
    else {
        panic!("terminal witnesses must classify");
    };
    for predicate in ALL_TERMINAL_PREDICATES {
        assert!(
            classified
                .tokens()
                .iter()
                .any(|token| token.terminals().contains(predicate)),
            "{predicate:?}"
        );
    }

    let check = |tokens: &[ClassifiedToken]| {
        let accepts = |predicate: LookaheadPredicate, position: usize| match (
            tokens.get(position),
            predicate,
        ) {
            (Some(token), LookaheadPredicate::Terminal(terminal)) => {
                token.terminals().contains(terminal)
            }
            (None, LookaheadPredicate::SourceEnd) => true,
            _ => false,
        };
        for decision in decisions() {
            let mut expected = None;
            for row in decision.rows() {
                if accepts(row.position(0).unwrap().predicate(), 0)
                    && accepts(row.position(1).unwrap().predicate(), 1)
                {
                    match expected {
                        Some(Ok(arm)) if arm != row.arm() => {
                            expected = Some(Err(()));
                            break;
                        }
                        Some(_) => {}
                        None => expected = Some(Ok(row.arm())),
                    }
                }
            }
            let actual = match select_arm(*decision, tokens, 0, &mut Work::new(u64::MAX)) {
                Ok(DecisionSelection::NoMatch) => None,
                Ok(DecisionSelection::Arm(arm)) => Some(Ok(arm)),
                Ok(DecisionSelection::Conflict) => Some(Err(())),
                Err(_) => panic!("generated decision must select with ample limits"),
            };
            assert_eq!(actual, expected, "{decision:?}, {tokens:?}");
        }
    };
    check(&[]);
    for first in classified.tokens() {
        check(&[*first]);
        for second in classified.tokens() {
            check(&[*first, *second]);
        }
    }
}

/// `borrow_expr` is `"&" place` and owns no decision.
///
/// v0.59 wrote `"&" ("uniq")? (REGIONID)? place`, whose two optionals were the
/// last grammar-visible trace of the permission marker and of regions. Their
/// absence is the property, so it is asserted directly rather than left to the
/// inventory count above [GRAM-5, REF-1].
#[test]
fn borrow_expr_owns_no_decision() {
    assert!(
        !DECISIONS
            .iter()
            .any(|decision| decision.production() == Production::BorrowExpr)
    );
}

#[test]
fn active_inventory_has_only_ordinary_function_parameters() {
    assert!(productions().contains(&Production::FnDecl));
    assert!(productions().contains(&Production::FnSig));
    assert!(FixedTerminal::from_spelling(b"command").is_none());
    assert!(FixedTerminal::from_spelling(b"as").is_none());
}

/// Retired atoms are ordinary names and the current keywords are present.
///
/// `from_spelling` is what decides whether a word is a keyword or a name, so
/// a retired atom left in the inventory would keep stealing its spelling from
/// IDENT or TYPEID without any decision table noticing [GRAM-1, FORM-3].
#[test]
fn the_retired_atoms_leave_the_inventory_and_the_new_ones_enter() {
    for retired in [
        b"region".as_slice(),
        b"uniq",
        b"dispose",
        b"replace",
        b"allocates",
        b"array",
        b"box",
        b"arena",
        b"buffer",
        b"Slice",
        b"MutSlice",
        b"formal",
        b"actual",
        b"linear",
        b"affine",
        b"own",
    ] {
        assert!(
            FixedTerminal::from_spelling(retired).is_none(),
            "retired atom still in the inventory: {retired:?}"
        );
    }
    assert_eq!(
        FixedTerminal::from_spelling(b"program"),
        Some(FixedTerminal::Program)
    );
    assert_eq!(
        FixedTerminal::from_spelling(b"no_heap"),
        Some(FixedTerminal::NoHeap)
    );
    assert_eq!(
        FixedTerminal::from_spelling(b"readonly"),
        Some(FixedTerminal::Readonly)
    );
    assert_eq!(
        FixedTerminal::from_spelling(b"musttail"),
        Some(FixedTerminal::Musttail)
    );
    for (spelling, terminal) in [
        (b"public".as_slice(), FixedTerminal::Public),
        (b"alias".as_slice(), FixedTerminal::Alias),
        (b"pkg".as_slice(), FixedTerminal::Pkg),
        (b"std".as_slice(), FixedTerminal::Std),
    ] {
        assert_eq!(
            FixedTerminal::from_spelling(spelling),
            Some(terminal)
        );
    }
    for (spelling, terminal) in [
        (b"apart".as_slice(), FixedTerminal::Apart),
        (b"forall".as_slice(), FixedTerminal::Forall),
        (b"not".as_slice(), FixedTerminal::Not),
        (b"unchanged".as_slice(), FixedTerminal::Unchanged),
    ] {
        assert_eq!(
            FixedTerminal::from_spelling(spelling),
            Some(terminal)
        );
    }
    // No fixed atom is capitalized any more, so nothing competes with TYPEID.
    assert!(ALL_FIXED_TERMINALS.iter().all(|terminal| {
        !terminal
            .spelling_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase)
    }));
}

/// The fixed terminals are the ones the grammar writes, each once.
#[test]
fn the_fixed_terminals_are_the_grammar_s() {
    let mut derived = super::diagnostic_terminal_order()
        .iter()
        .filter_map(|predicate| match predicate {
            LookaheadPredicate::Terminal(TerminalPredicate::Fixed(terminal)) => Some(*terminal),
            _ => None,
        })
        .collect::<Vec<_>>();
    derived.sort_unstable();
    let mut listed = ALL_FIXED_TERMINALS.to_vec();
    listed.sort_unstable();
    assert_eq!(derived, listed);
}

/// The grammar holds the productions the specification's `wf-ebnf` fences
/// define, in their order, and every node, terminal and decision its
/// productions reach is its own.
#[test]
fn the_grammar_is_the_specification_s() {
    let mut written = Vec::new();
    let mut inside = false;
    for line in crate::ACTIVE_KERNEL_SPEC_TEXT.lines() {
        if line.starts_with("```") {
            inside = line.starts_with("```wf-ebnf ");
        } else if inside
            && let Some((name, _)) = line.split_once(":=")
            && name
                .trim()
                .bytes()
                .all(|byte| byte.is_ascii_lowercase() || byte == b'_')
        {
            written.push(name.trim().to_owned());
        }
    }
    let own = productions();
    let names = own
        .iter()
        .map(|name| written_name(*name))
        .collect::<Vec<_>>();
    assert_eq!(names, written);
    let mut reached = Vec::new();
    for production in own {
        let mut stack = vec![production.root()];
        while let Some(id) = stack.pop() {
            let node = grammar_node(id).expect("generated node must exist");
            if let GrammarNodeKind::Production(target) = node.kind() {
                assert!(own.contains(&target), "{production:?} names {target:?}");
            }
            if let Some(decision) = node.decision() {
                assert_eq!(decision.node(), id);
                reached.push(id);
            }
            stack.extend_from_slice(node.children());
        }
    }
    reached.sort_unstable_by_key(|id| id.index());
    let mut listed = decisions()
        .iter()
        .map(|decision| decision.node())
        .collect::<Vec<_>>();
    listed.sort_unstable_by_key(|id| id.index());
    assert_eq!(reached, listed);
}

#[test]
fn every_decision_has_two_position_rows_and_complete_arm_coverage() {
    let mut walked = 0_usize;
    for production in productions() {
        let mut stack = vec![production.root()];
        while let Some(node_id) = stack.pop() {
            let Some(node) = grammar_node(node_id) else {
                panic!("generated node must exist");
            };
            if let Some(decision) = node.decision() {
                walked += 1;
                let mut seen = vec![false; usize::from(decision.arm_count())];
                for row in decision.rows() {
                    assert!(row.position(0).is_some());
                    assert!(row.position(1).is_some());
                    seen[usize::from(row.arm())] = true;
                }
                assert!(seen.into_iter().all(|value| value));
            }
            stack.extend_from_slice(node.children());
        }
    }
    // A decision in the table that no production reaches would show up as the
    // two counts disagreeing.
    assert_eq!(walked, decisions().len());
}

#[test]
fn program_is_one_repeat_decision_over_items() {
    let Some(root) = grammar_node(Production::Program.root()) else {
        panic!("program root must exist");
    };
    assert_eq!(root.kind(), GrammarNodeKind::RepeatZero);
    let Some(decision) = root.decision() else {
        panic!("program repetition must own a decision");
    };
    assert_eq!(decision.kind(), DecisionKind::Repeat0);
    assert_eq!(decision.arm_count(), 2);
}

#[test]
fn fn_decl_opens_with_the_ordinary_fn_terminal() {
    let root = grammar_node(Production::FnDecl.root()).expect("fn_decl root");
    assert_eq!(root.kind(), GrammarNodeKind::Sequence);
    let first = grammar_node(root.children()[0]).expect("first fn_decl child");
    assert_eq!(first.kind(), GrammarNodeKind::TerminalSequence);
    assert_eq!(
        first.terminals(),
        &[LookaheadPredicate::Terminal(TerminalPredicate::Fixed(
            FixedTerminal::Fn
        ))]
    );
}

#[test]
fn diagnostic_order_contains_no_source_end() {
    assert!(
        super::diagnostic_terminal_order()
            .iter()
            .all(|item| !matches!(item, LookaheadPredicate::SourceEnd))
    );
}

fn overlaps(left: LookaheadPredicate, right: LookaheadPredicate) -> bool {
    if left == right {
        return true;
    }
    matches!(
        (left, right),
        (
            LookaheadPredicate::Terminal(TerminalPredicate::Fixed(FixedTerminal::Unit)),
            LookaheadPredicate::Terminal(TerminalPredicate::Literal)
        ) | (
            LookaheadPredicate::Terminal(TerminalPredicate::Literal),
            LookaheadPredicate::Terminal(TerminalPredicate::Fixed(FixedTerminal::Unit))
        )
    )
}

#[test]
fn all_detailed_rows_retain_provenance_and_remain_cross_arm_disjoint() {
    assert_eq!(decisions().len(), 186);
    let mut total_rows = 0_usize;
    let mut saw_atom_only = false;
    for (index, decision) in DECISIONS.iter().enumerate() {
        if index < decisions().len() {
            total_rows += decision.rows().len();
        }
        for row in decision.rows() {
            for position in 0..2 {
                let Some(atom) = row.position(position) else {
                    panic!("every row has exactly two atoms");
                };
                match atom.predicate() {
                    LookaheadPredicate::Terminal(_) => assert!(atom.provenance().is_some()),
                    LookaheadPredicate::SourceEnd => assert!(atom.provenance().is_none()),
                }
                saw_atom_only |= atom.is_atom_only();
            }
        }
        for (left_index, left) in decision.rows().iter().enumerate() {
            for right in &decision.rows()[left_index + 1..] {
                if left.arm() == right.arm() {
                    continue;
                }
                let first_overlaps = overlaps(
                    left.position(0)
                        .map(|atom| atom.predicate())
                        .unwrap_or(LookaheadPredicate::SourceEnd),
                    right
                        .position(0)
                        .map(|atom| atom.predicate())
                        .unwrap_or(LookaheadPredicate::SourceEnd),
                );
                let second_overlaps = overlaps(
                    left.position(1)
                        .map(|atom| atom.predicate())
                        .unwrap_or(LookaheadPredicate::SourceEnd),
                    right
                        .position(1)
                        .map(|atom| atom.predicate())
                        .unwrap_or(LookaheadPredicate::SourceEnd),
                );
                assert!(!(first_overlaps && second_overlaps));
            }
        }
    }
    // Count the complete active inventory independently by summing each decision's
    // rows, including the explicit interface import arm [FN-3].
    assert_eq!(total_rows, 8_502);
    assert!(saw_atom_only);
}
