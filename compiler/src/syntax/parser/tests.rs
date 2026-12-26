#![allow(clippy::panic)]

use crate::lexer::{LexLimits, LexOutcome, lex};
use crate::syntax::NodeId;
use crate::syntax::grammar::{Production, productions};
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::{SourceBundle, SourceId, SourceInput, SourceLimits};

use crate::{TerminalLimits, TerminalOutcome, classify_terminals};

use super::finalize::{FinalizeLimits, FinalizeOutcome, finalize};
use super::{
    DerivationElement, ParseInvocationFailure, ParseLimit, ParseLimits, ParseOutcome,
    ParseResourceFailure, SyntaxRule, parse,
};

const SOURCE_LIMITS: SourceLimits = SourceLimits {
    max_sources: 16,
    max_logical_path_bytes: 128,
    max_source_bytes: 65_536,
    max_total_source_bytes: 262_144,
    max_binding_bytes: 524_288,
};

const LEX_LIMITS: LexLimits = LexLimits {
    max_sources: 16,
    max_source_bytes: 65_536,
    max_total_source_bytes: 262_144,
    max_token_bytes: 4_096,
    max_tokens: 65_536,
    max_lexemes: 131_072,
};

const PARSE_LIMITS: ParseLimits = ParseLimits {
    max_work: 4_000_000,
    max_tasks: 65_536,
    max_frames: 4_096,
    max_elements: 131_072,
};

fn bundle(inputs: &[SourceInput<'_>]) -> SourceBundle {
    let Ok(bundle) = SourceBundle::with_limits(inputs, SOURCE_LIMITS) else {
        panic!("test source bundle must be valid");
    };
    bundle
}

#[test]
fn minimal_function_and_multi_source_items_form_one_program_root() {
    let inputs = [
        SourceInput::new("one.wf", b"fn main() -> result: unit pure {}"),
        SourceInput::new("two.wf", b"const answer: i32 = 42_i32;"),
    ];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 128 },
    ) else {
        panic!("test source must classify");
    };
    let token_count = classified.tokens().len() as u64;
    let ParseOutcome::Complete(parsed) = parse(classified, PARSE_LIMITS) else {
        panic!("minimal multi-source program must parse");
    };
    assert_eq!(parsed.top_level_item_count(), Some(2));
    assert_eq!(parsed.terminal_count(), token_count);
    assert_eq!(parsed.classified_bundle().source_bundle().len(), 2);
}

#[test]
fn ordered_sources_report_the_first_invalid_record() {
    let inputs = [
        SourceInput::new("first.wf", b"fn main() -> result: unit pure {}"),
        SourceInput::new("second.wf", b"unknown value"),
        SourceInput::new(
            "third.wf",
            b"fn later() -> result: unit pure { object.member(); }",
        ),
    ];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("ordered source fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 64 },
    ) else {
        panic!("ordered source fixture must classify");
    };
    let ParseOutcome::SourceIssue(issue) = parse(classified, PARSE_LIMITS) else {
        panic!("the first invalid source record must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form1);
    assert_eq!(issue.coordinate().source(), SourceId::from_ordinal(1));
}

#[test]
fn shared_prefix_expression_forms_select_without_priority_or_backtracking() {
    let source = br#"
struct Value { field: i32; }
enum Choice { Some(value: i32); }
fn main() -> result: unit pure {
let atom = 0_i32;
let positional = user(atom);
let named = user(arg: atom);
let generic = user::<i32>(atom);
let made = Value(field: atom);
let selected = match atom { Some(value: payload) => { give payload; } }
let infix = atom + positional;
let suffixed = made.field * named;
let compared = atom <= generic;
let chosen = if compared { give atom; } else { give named; }
return unit;
}
"#;
    let inputs = [SourceInput::new("prefixes.wf", source)];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("shared-prefix fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 256 },
    ) else {
        panic!("shared-prefix fixture must classify");
    };
    let outcome = parse(classified, PARSE_LIMITS);
    assert!(
        matches!(outcome, ParseOutcome::Complete(_)),
        "every shared-prefix form must parse deterministically: {outcome:?}"
    );
}

/// Every form v0.60 adds parses, and each new production is reached.
///
/// The five productions the amendment adds are `heap_decl` [GRAM-2],
/// `range_tail` [GRAM-5], and `epbase`, `epsuffix` and `erange` [EFF-1]; the
/// new arms are the range-reference parameter kind `&[T]` [REF-4], the enum
/// payload step `.TYPEID.IDENT` [GRAM-5], a readonly field [TYPE-2], an
/// index or range position supplied as an argument [EFF-1], an unqualified
/// `&place` with no permission or region marker [REF-1], and a destructuring
/// consume's trailing rest marker [PROV-6]. The complete fixture below
/// exercises all 85 productions at once; this case is the narrow one that
/// says which forms are new, so a later amendment that drops one fails here
/// with its name rather than on a count.
#[test]
fn every_form_the_amendment_adds_parses() {
    let source = br#"
program no_heap;
struct Header { readonly len: u64; head: u64; }
fn window(run: &Slots<i32, 4>, part: &[i32], node: &Tree, lo: u64, hi: u64)
-> result: unit reads(node.Some.value), writes(run[lo]), writes(part[lo..hi])
{
let whole = &run[lo..hi];
let element = &run[lo];
let through = &node^.left;
let payload = node.Some.value;
let rest = run[lo..hi];
let Tree(left: kept, ..) = move taken;
let Leaf(..) = move spare;
return unit;
}
"#;
    let inputs = [SourceInput::new("added.wf", source)];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("added-form fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 512 },
    ) else {
        panic!("added-form fixture must classify");
    };
    let outcome = parse(classified, PARSE_LIMITS);
    let ParseOutcome::Complete(parsed) = outcome else {
        panic!("added-form fixture must parse: {outcome:?}");
    };
    for production in [
        Production::HeapDecl,
        Production::RangeTail,
        Production::Epbase,
        Production::Epsuffix,
        Production::Erange,
        Production::Field,
        Production::BorrowExpr,
        Production::Psuffix,
        Production::Param,
    ] {
        let present = parsed.tree.elements.iter().any(|element| {
            matches!(
                element,
                DerivationElement::Production { production: actual, .. } if *actual == production
            )
        });
        assert!(present, "added-form fixture omitted {production:?}");
    }
}

/// [GRAM-5] `IDENT "<"` begins a comparison and nothing else, because a
/// call writes its type arguments after the `::` delimiter; the `expr`
/// decision therefore still falls at the second token. A type-argument list
/// spelled without the delimiter parses as a comparison and fails at the
/// TYPEID, where an atom was expected.
#[test]
fn bare_angle_after_a_name_is_a_comparison_and_type_application_needs_its_delimiter() {
    let source = br#"
fn main() -> result: unit pure {
let lt = atom < other;
let gt = atom > other;
let le = atom <= other;
let ne = atom != other;
let call = user::<i32>(atom);
let consts = walk::<4, limit>(atom);
let both = pick::<i32, 2>(atom);
return unit;
}
"#;
    let inputs = [SourceInput::new("angles.wf", source)];
    let spaced = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&spaced, LEX_LIMITS) else {
        panic!("angle fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 256 },
    ) else {
        panic!("angle fixture must classify");
    };
    let outcome = parse(classified, PARSE_LIMITS);
    assert!(
        matches!(outcome, ParseOutcome::Complete(_)),
        "comparisons and delimited type application must parse: {outcome:?}"
    );

    let undelimited =
        b"fn main() -> result: unit pure {\nlet bad = user<i32>(atom);\nreturn unit;\n}\n";
    let inputs = [SourceInput::new("undelimited.wf", undelimited)];
    let attached = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&attached, LEX_LIMITS) else {
        panic!("undelimited fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 64 },
    ) else {
        panic!("undelimited fixture must classify");
    };
    let outcome = parse(classified, PARSE_LIMITS);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("a type-argument list without `::` must fail to derive: {outcome:?}");
    };
    let type_argument = undelimited
        .windows(4)
        .position(|window| window == b"i32>")
        .expect("the fixture spells the type argument");
    assert_eq!(
        usize::try_from(issue.coordinate().start().value()).expect("offset"),
        type_argument,
        "the rejection is at the TYPEID where the comparison expected an atom: {issue:?}"
    );
}

#[test]
fn one_empty_record_derives_before_the_later_form2_audit() {
    let inputs = [SourceInput::new("empty.wf", b"")];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("empty source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 0 },
    ) else {
        panic!("empty source must classify");
    };
    let ParseOutcome::Complete(parsed) = parse(classified, PARSE_LIMITS) else {
        panic!("empty item sequence must derive");
    };
    assert_eq!(parsed.top_level_item_count(), Some(0));
    assert_eq!(parsed.production_count(), 1);
    assert_eq!(parsed.element_count(), 1);
}

#[test]
fn unknown_ident_construct_uses_closed_form1_override() {
    let inputs = [SourceInput::new("unknown.wf", b"mystery value")];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 2 },
    ) else {
        panic!("test source must classify");
    };
    let ParseOutcome::SourceIssue(issue) = parse(classified, PARSE_LIMITS) else {
        panic!("unknown construct must be a source issue");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form1);
    assert_eq!(issue.coordinate().source(), SourceId::from_ordinal(0));
    assert_eq!(issue.coordinate().start().value(), 0);
    assert_eq!(issue.coordinate().end().value(), 7);
}

#[test]
fn dotted_call_spelling_uses_bounded_form3_override() {
    let source = b"fn main() -> result: unit pure { object.member(); }";
    let inputs = [SourceInput::new("dotted.wf", source)];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 32 },
    ) else {
        panic!("test source must classify");
    };
    let ParseOutcome::SourceIssue(issue) = parse(classified, PARSE_LIMITS) else {
        panic!("dotted call spelling must be rejected");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form3);
    let start = usize::try_from(issue.coordinate().start().value()).unwrap_or(usize::MAX);
    let end = usize::try_from(issue.coordinate().end().value()).unwrap_or(usize::MAX);
    assert_eq!(&source[start..end], b"object.member");
}

#[test]
fn nested_call_in_atom_only_argument_uses_gram9_override() {
    for (source, forbidden_start) in [
        (
            b"fn main() -> result: unit pure { outer(inner()); }".as_slice(),
            b"inner(".as_slice(),
        ),
        (
            b"fn main() -> result: unit pure { outer(std::process::exit_status(code: 0_u8)); }"
                .as_slice(),
            b"std::".as_slice(),
        ),
    ] {
        let inputs = [SourceInput::new("nested.wf", source)];
        let bundle = bundle(&inputs);
        let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
            panic!("test source must lex");
        };
        let TerminalOutcome::Complete(classified) = classify_terminals(
            &lexed,
            lexed.source_bundle().rule_set().grammar_hash(),
            TerminalLimits { max_tokens: 64 },
        ) else {
            panic!("test source must classify");
        };
        let outcome = parse(classified, PARSE_LIMITS);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("nested call must be rejected: {outcome:?}");
        };
        assert_eq!(issue.rule(), SyntaxRule::Gram9);
        let start = usize::try_from(issue.coordinate().start().value()).unwrap_or(usize::MAX);
        let end = usize::try_from(issue.coordinate().end().value()).unwrap_or(usize::MAX);
        assert_eq!(&source[start..end], forbidden_start);
    }
}

#[test]
fn mandatory_name_and_numeric_pattern_mismatches_keep_their_owners() {
    for (source, expected_rule) in [
        (
            b"fn struct() -> result: unit pure {}".as_slice(),
            SyntaxRule::Form3,
        ),
        (
            // [CONST-1] the tail of a const-expression takes only a decimal
            // literal or an IDENT, so a suffixed literal fails inside `const`
            // and the rejection keeps that production's owner. v0.59 wrote
            // the same case as `array<i32, 1_i32>`, whose `const` slot was
            // written directly into the `array` type form; v0.60 reaches the
            // same slot through `targ` [GRAM-3, TYPE-9].
            b"const value: Array<i32, 4 + 1_i32> =[0_i32];".as_slice(),
            SyntaxRule::Const1,
        ),
        (b"const value: i32 = 42;".as_slice(), SyntaxRule::Form5),
    ] {
        let inputs = [SourceInput::new("owner.wf", source)];
        let bundle = bundle(&inputs);
        let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
            panic!("test source must lex");
        };
        let TerminalOutcome::Complete(classified) = classify_terminals(
            &lexed,
            lexed.source_bundle().rule_set().grammar_hash(),
            TerminalLimits { max_tokens: 64 },
        ) else {
            panic!("test source must classify");
        };
        let outcome = parse(classified, PARSE_LIMITS);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("name or numeric mismatch must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), expected_rule, "source: {source:?}");
    }
}

#[test]
fn item_head_with_a_wrong_name_shape_is_a_name_slot_mismatch() {
    // [DIAG-1] row 5 applies only when the first actual token predicate
    // matches no consuming `item` row. `fn` and `enum` each do match one, so
    // the earlier name-slot row owns these frontiers and cites FORM-3 at the
    // offending name token.
    for (source, name) in [
        (
            b"fn Main() -> result: unit pure {}".as_slice(),
            b"Main".as_slice(),
        ),
        (b"enum sign { Neg(); }".as_slice(), b"sign".as_slice()),
    ] {
        let inputs = [SourceInput::new("item-head.wf", source)];
        let bundle = bundle(&inputs);
        let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
            panic!("test source must lex");
        };
        let TerminalOutcome::Complete(classified) = classify_terminals(
            &lexed,
            lexed.source_bundle().rule_set().grammar_hash(),
            TerminalLimits { max_tokens: 32 },
        ) else {
            panic!("test source must classify");
        };
        let outcome = parse(classified, PARSE_LIMITS);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("wrong name shape must reject: {source:?}");
        };
        assert_eq!(issue.rule(), SyntaxRule::Form3, "source: {source:?}");
        let start = usize::try_from(issue.coordinate().start().value()).unwrap_or(usize::MAX);
        let end = usize::try_from(issue.coordinate().end().value()).unwrap_or(usize::MAX);
        assert_eq!(&source[start..end], name, "source: {source:?}");
    }
}

#[test]
fn non_name_program_leftover_expects_only_source_end() {
    let inputs = [SourceInput::new("leftover.wf", b"42_i32")];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 8 },
    ) else {
        panic!("test source must classify");
    };
    let ParseOutcome::SourceIssue(issue) = parse(classified, PARSE_LIMITS) else {
        panic!("top-level literal leftover must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram2);
    assert_eq!(issue.expected().len(), 1);
    assert!(
        issue
            .expected()
            .contains(crate::syntax::grammar::LookaheadPredicate::SourceEnd)
    );
}

#[test]
fn fixed_word_program_leftover_is_a_grammar_shape_mismatch() {
    // Program kinds are now a closed fixed-terminal choice. A statement-only
    // word at top level therefore reaches the item grammar itself instead of
    // being mistaken for a reserved spelling in an IDENT kind slot.
    let inputs = [SourceInput::new("leftover.wf", b"return unit;")];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 8 },
    ) else {
        panic!("test source must classify");
    };
    let ParseOutcome::SourceIssue(issue) = parse(classified, PARSE_LIMITS) else {
        panic!("top-level statement must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram2);
}

#[test]
fn element_limit_is_explicit_and_failure_atomic() {
    let inputs = [SourceInput::new(
        "main.wf",
        b"fn main() -> result: unit pure {}",
    )];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 16 },
    ) else {
        panic!("test source must classify");
    };
    let limits = ParseLimits {
        max_elements: 0,
        ..PARSE_LIMITS
    };
    let ParseOutcome::ResourceFailure(ParseResourceFailure::LimitExceeded {
        limit: ParseLimit::Elements,
        maximum: 0,
        actual: 1,
    }) = parse(classified, limits)
    else {
        panic!("first element must hit the exact element ceiling");
    };
}

#[test]
fn envelope_and_each_control_stack_limit_are_distinct() {
    let no_inputs: [SourceInput<'_>; 0] = [];
    let empty_bundle = bundle(&no_inputs);
    let LexOutcome::Complete(empty_lexed) = lex(&empty_bundle, LEX_LIMITS) else {
        panic!("empty transport must lex as an envelope candidate");
    };
    let TerminalOutcome::Complete(empty_classified) = classify_terminals(
        &empty_lexed,
        empty_lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 0 },
    ) else {
        panic!("empty transport must classify as an envelope candidate");
    };
    assert!(matches!(
        parse(empty_classified, PARSE_LIMITS),
        ParseOutcome::InvocationFailure(ParseInvocationFailure::EmptySourceBundle)
    ));

    let inputs = [SourceInput::new(
        "main.wf",
        b"fn main() -> result: unit pure {}",
    )];
    let source_bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&source_bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 16 },
    ) else {
        panic!("test source must classify");
    };
    for (limits, expected_limit) in [
        (
            ParseLimits {
                max_work: 0,
                ..PARSE_LIMITS
            },
            ParseLimit::Work,
        ),
        (
            ParseLimits {
                max_tasks: 0,
                ..PARSE_LIMITS
            },
            ParseLimit::Tasks,
        ),
        (
            ParseLimits {
                max_frames: 0,
                ..PARSE_LIMITS
            },
            ParseLimit::Frames,
        ),
    ] {
        let ParseOutcome::ResourceFailure(ParseResourceFailure::LimitExceeded { limit, .. }) =
            parse(classified.clone(), limits)
        else {
            panic!("each zero control ceiling must fail explicitly");
        };
        assert_eq!(limit, expected_limit);
    }
}

#[test]
fn sufficient_limits_produce_identical_derivation_metrics() {
    let inputs = [SourceInput::new(
        "main.wf",
        b"fn main() -> result: unit pure { let x = unit; return x; }",
    )];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 64 },
    ) else {
        panic!("test source must classify");
    };
    let ParseOutcome::Complete(first) = parse(classified.clone(), PARSE_LIMITS) else {
        panic!("first sufficient limits must parse");
    };
    let larger = ParseLimits {
        max_work: PARSE_LIMITS.max_work * 2,
        max_tasks: PARSE_LIMITS.max_tasks * 2,
        max_frames: PARSE_LIMITS.max_frames * 2,
        max_elements: PARSE_LIMITS.max_elements * 2,
    };
    let ParseOutcome::Complete(second) = parse(classified, larger) else {
        panic!("second sufficient limits must parse");
    };
    assert_eq!(first.terminal_count(), second.terminal_count());
    assert_eq!(first.production_count(), second.production_count());
    assert_eq!(first.element_count(), second.element_count());
    assert_eq!(first.top_level_item_count(), second.top_level_item_count());
}

#[test]
fn complete_and_diagnostic_fixtures_reach_every_normative_production_kind() {
    let source = br#"
program no_heap;
alias Imported = pkg::library::Imported;
alias library = pkg::library;
public struct Types<T: Bound, const n: u64> {
doc "types";
a: i8; b: i16; c: i32; d: i64; e: u8; f: u16; g: u32; h: u64;
i: f32; j: f64; k: unit; l: Name<T, n>; m: Array<u8, n>;
o: Box<u8>; p: Slots<u8, 4>; public readonly q: Ring<u8, 2 * n>;
r: pkg::library::Imported; s: library::nested::Pair<u8>;
}
enum Choice<T: copy> { doc "choice"; None(); Some(public value: T); }
nodrop struct Lease { doc "lease"; slot: u8; invariant observed(lease): lease.slot <= 4_u8; }
nodrop enum Ticket { doc "ticket"; Open(value: u8); }
interface Behavior<T: drop> {
doc "interface";
fn member(x: T, part: &[u8]) -> result: T reads(part), writes(part);
}
binding Selected : Behavior<Name<T>> { doc "binding"; member = implementation::<fn other>; }
binding Qualified : library::Behavior<u8> { member = library::other; }
fn declared(value: u8) -> result: u8 pure;
public fn documented(value: u8) -> result: u8 pure doc "declared";
fn forwarded<interface Behavior<K>, interface pkg::library::Group<K>, fn operation(value: K) -> result: K pure>() -> result: unit pure {
Behavior<K>::member(x: unit);
return unit;
}
const zero: i32 = 0_i32;
const renamed: i32 = zero;
const variant: library::Sign = library::Sign::Neg();
const table: Array<i32, 2> =[0_i32, zero];
fn stored_entry(arguments: i32, directory: i32)
-> result: unit pure
{
return unit;
}
fn everything<T: drop, S>(x: i32, shared: &i32, run: &Slots<i32, 4>, part: &[i32])
-> result: unit reads(shared), reads(handle.Some.value), writes(run[index]), writes(part[lo..hi])
contract {
define pre = 0_i32 +wrap 1_i32;
define post = 0_i32 +wrap 1_i32;
requires pre;
requires pre /defined post;
requires held(shared, part);
requires forall ordered(k in 0_u64..2_u64, m in k..4_u64) when k < m, run[k] != 0_i32, run[m] is not None: run[k] <= run[m], 0_u64 <= k, run[k] is Some;
ensures when Some(value: routed): routed;
ensures 2_i32 * routed + 1_i32 <= post - 1_i32;
}
{
doc "body";
let ordinary = 0_i32 +wrap 1_i32;
let attempted = propagate user(arg: ordinary);
let selected = match ordinary { Some(value: payload) => { give payload; } }
let made = Name<T>(value: ordinary);
let moved = move ordinary;
let borrowed = &ordinary;
let field_borrow = &pointer^.field;
let range_borrow = &run[ordinary..moved];
let payload_read = made.Some.value;
let entry_read = entry(directory).len;
let loaded = table[ordinary];
let compared = ordinary < moved;
let least = imin(ordinary, moved);
let chosen = if compared { give ordinary; } else { give moved; }
set pointer^.field = ordinary;
user::<T, 2>(arg: ordinary);
library::helper(value: ordinary);
pkg::library::nested::helper::<T>(value: ordinary);
let owned = Choice<u8>::Some(value: ordinary);
let signed = Sign::Neg();
return unit;
loop @again { break @again; }
loop @resume { continue @resume; }
atomic state = &shared when compared { set state^ = 1_i32; }
for @range (
index in 0_u64..1_u64,
invariant limit: index + 1_u64 * (1_u64) <= 2_u64,
invariant forall prefix(q in 0_u64..index): run[q] == 0_i32,
apart(first, second) {
use ordered(first, second);
use limit;
}
) {
break @range;
}
invariant parser_proof: ordinary + 1_i32 <= moved + 1_i32 {
use (ordinary <= moved);
use 2 times (0_i32 <= 0_i32);
}
let named = ordinary;
let (kept, spare) = split(taken: move run);
let Name(value: destructured, ..) = move made;
let library::Pair(first: kept_first, ..) = move pair;
match ordinary { Some(value: payload) => { give payload; } }
match ordinary { Some(value: payload, ..) => { give payload; } None(..) => { give zero; } }
if compared { let then_branch = ordinary; } else if chosen { break @again; } else { return unit; }
}
fn main() -> result: unit pure {}
"#;
    let inputs = [SourceInput::new("all.wf", source)];
    let bundle = bundle(&inputs);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("full fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 65_536 },
    ) else {
        panic!("full fixture must classify");
    };
    let outcome = parse(classified, PARSE_LIMITS);
    let ParseOutcome::Complete(parsed) = outcome else {
        panic!("full fixture must parse: {outcome:?}");
    };
    let graph = b"package shared = \"../shared\";\n\npkg::library: [];\npkg: [pkg::library, shared::core, std::process, std::text];\n\nentry kernel = pkg::start {\n  no_heap;\n}\n\nentry tool = pkg::library::run;\n";
    let graph_inputs = [SourceInput::new("modules.wfg", graph)];
    let Ok(graph_bundle) = SourceBundle::with_limits(&graph_inputs, SOURCE_LIMITS) else {
        panic!("the graph fixture forms one source record");
    };
    let LexOutcome::Complete(graph_lexed) = lex(&graph_bundle, LEX_LIMITS) else {
        panic!("graph fixture must lex");
    };
    let TerminalOutcome::Complete(graph_classified) = classify_terminals(
        &graph_lexed,
        graph_lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 1_024 },
    ) else {
        panic!("graph fixture must classify");
    };
    // [GRAM-2, DIAG-1] gives graph diagnostics a separate entry, which is
    // never a subtree of either complete-record start production.
    let segment_outcome = super::parse_graph_segment(graph_classified.clone(), PARSE_LIMITS);
    let ParseOutcome::Complete(segment_parsed) = segment_outcome else {
        panic!("graph diagnostic fixture must parse: {segment_outcome:?}");
    };
    assert!(matches!(
        segment_parsed.tree.elements.last(),
        Some(DerivationElement::Production {
            production: Production::GraphSegment,
            ..
        })
    ));
    let graph_outcome = super::parse_graph(graph_classified, PARSE_LIMITS);
    let ParseOutcome::Complete(graph_parsed) = graph_outcome else {
        panic!("graph fixture must parse: {graph_outcome:?}");
    };
    assert!(
        !parsed
            .tree
            .elements
            .iter()
            .chain(graph_parsed.tree.elements.iter())
            .any(|element| {
                matches!(
                    element,
                    DerivationElement::Production {
                        production: Production::GraphSegment,
                        ..
                    }
                )
            })
    );
    for production in productions(crate::RuleSet::Active) {
        let present = parsed
            .tree
            .elements
            .iter()
            .chain(graph_parsed.tree.elements.iter())
            .chain(segment_parsed.tree.elements.iter())
            .any(|element| {
                matches!(
                    element,
                    DerivationElement::Production { production: actual, .. } if actual == production
                )
            });
        assert!(present, "fixture omitted {production:?}");
    }
    assert_eq!(productions(crate::RuleSet::Active).len(), 103);
    assert_eq!(
        parsed
            .tree
            .elements
            .last()
            .and_then(|element| match element {
                DerivationElement::Production { production, .. } => Some(*production),
                DerivationElement::Terminal { .. } => None,
            }),
        Some(Production::Program)
    );
    let FinalizeOutcome::Complete(finalized) = finalize(
        parsed,
        FinalizeLimits {
            max_work: 8_000_000,
            max_roots: 131_072,
            max_shape_tasks: 131_072,
            max_nodes: 131_072,
            max_child_edges: 131_072,
            max_terminals: 131_072,
            max_sources: 16,
        },
    ) else {
        panic!("the all-production derivation must pass the independent shape finalizer");
    };
    assert!(finalized.node_count() >= productions(crate::RuleSet::Active).len());
}

const ORDINARY_INPUTS_ENTRY: &[u8] =
    b"fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure {\n  return unit;\n}\n";

const EXTERNAL_EFFECT_ROW: &[u8] = b"fn probe() -> result: unit external {\n  return unit;\n}\n";

const BLOCKS_EFFECT_ROW: &[u8] = b"fn probe() -> result: unit blocks {\n  return unit;\n}\n";

const RETIRED_TRAPS_EFFECT_ROW: &[u8] = b"fn probe() -> result: unit traps {\n  return unit;\n}\n";

const FREED_SPELLINGS_AS_IDENTIFIERS: &[u8] =
    b"fn external(blocks: unit) -> result: unit pure {\n  return blocks;\n}\n";

const RETIRED_CLAIM_STATEMENT: &[u8] = b"fn probe() -> result: unit pure {\n  let flag = True();\n  claim observed: flag because \"retired\";\n  return unit;\n}\n";

const RETIRED_SPELLINGS_AS_IDENTIFIERS: &[u8] = b"fn probe(claim: i32, because: i32, deny_claims: i32, traps: i32, trap: i32) -> result: i32 pure {\n  let total = claim +wrap because;\n  let staged = total +wrap deny_claims;\n  let finished = staged +wrap traps;\n  return finished +wrap trap;\n}\n";

const RETIRED_DENY_CLAIMS_MARKER: &[u8] =
    b"deny_claims fn probe() -> result: unit pure {\n  return unit;\n}\n";

const BODY_CHECK_STATEMENT: &[u8] =
    b"fn probe() -> result: unit pure {\n  let flag = True();\n  check flag;\n  return unit;\n}\n";

const UNIFIED_CONTRACT: &[u8] = b"fn probe(value: i32) -> result: i32 pure contract {\n  define admitted = value == value;\n  requires admitted;\n  ensures result == value;\n} {\n  return value;\n}\n";

#[test]
fn held_requirements_parse_in_declarations_and_function_formals() {
    for source in [
        b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n".as_slice(),
        b"fn observe(left: &u64, right: &u64) -> result: u64 reads(left), reads(right) contract {\n  requires held(left, right);\n} {\n  return left^;\n}\n".as_slice(),
        b"interface Observation {\n  fn observe(value: &u64) -> result: u64 reads(value) contract {\n    requires held(value);\n  };\n}\n".as_slice(),
    ] {
        let outcome = parse_active("held.wf", source);
        assert!(matches!(outcome, ParseOutcome::Complete(_)), "{outcome:?}");
    }
}

#[test]
fn a_held_group_requires_a_nonempty_comma_separated_parameter_list() {
    for source in [
        b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held();\n} {\n  return value^;\n}\n".as_slice(),
        b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value,);\n} {\n  return value^;\n}\n".as_slice(),
    ] {
        let outcome = parse_active("held.wf", source);
        assert!(matches!(outcome, ParseOutcome::SourceIssue(_)), "{outcome:?}");
    }
}

const COUNTED_RANGE_STATEMENT: &[u8] = b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in lower..upper,\n    invariant limit: index + 1_u64 * (1_u64) <= upper\n  ) {\n    break @range;\n  }\n  return unit;\n}\n";

const LOCAL_INVARIANT_STATEMENT: &[u8] = b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant ordered: left + 1_i32 <= right + 1_i32 {\n    use 2 times (left <= right);\n    use prior_order;\n  }\n  return unit;\n}\n";

fn parse_active(name: &'static str, source: &'static [u8]) -> ParseOutcome {
    let bundle = bundle(&[SourceInput::new(name, source)]);
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("fixture must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits { max_tokens: 65_536 },
    ) else {
        panic!("fixture must classify");
    };
    parse(classified, PARSE_LIMITS)
}

#[test]
fn ordinary_inputs_parse_as_an_ordinary_parameter() {
    let outcome = parse_active("entry.wf", ORDINARY_INPUTS_ENTRY);
    assert!(matches!(outcome, ParseOutcome::Complete(_)), "{outcome:?}");
}

#[test]
fn active_contract_rejects_external_and_blocks_as_effect_atoms() {
    for source in [EXTERNAL_EFFECT_ROW, BLOCKS_EFFECT_ROW] {
        let outcome = parse_active("effects.wf", source);
        assert!(
            matches!(outcome, ParseOutcome::SourceIssue(_)),
            "{outcome:?}"
        );
    }
}

#[test]
fn retired_proof_control_spellings_are_ordinary_identifiers() {
    let outcome = parse_active("identifiers.wf", RETIRED_SPELLINGS_AS_IDENTIFIERS);
    assert!(
        matches!(outcome, ParseOutcome::Complete(_)),
        "retired source atoms must return to IDENT: {outcome:?}"
    );
}

#[test]
fn retired_claim_marker_and_traps_forms_do_not_parse() {
    for (name, source) in [
        ("claim.wf", RETIRED_CLAIM_STATEMENT),
        ("deny-claims.wf", RETIRED_DENY_CLAIMS_MARKER),
        ("traps.wf", RETIRED_TRAPS_EFFECT_ROW),
    ] {
        let outcome = parse_active(name, source);
        assert!(
            matches!(outcome, ParseOutcome::SourceIssue(_)),
            "retired source structure must not parse: {outcome:?}"
        );
    }
}

/// Check dissolution (#47): `check_stmt` left the [GRAM-4] `stmt`
/// alternation, so a body `check` no longer selects any statement and the
/// parser rejects it as an unknown statement construct under [FORM-1].
#[test]
fn active_contract_rejects_a_body_check_statement() {
    let outcome = parse_active("body-check.wf", BODY_CHECK_STATEMENT);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("a body check must not parse once check_stmt leaves stmt: {outcome:?}");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form1);
    let start = usize::try_from(issue.coordinate().start().value()).unwrap_or(usize::MAX);
    let end = usize::try_from(issue.coordinate().end().value()).unwrap_or(usize::MAX);
    assert_eq!(&BODY_CHECK_STATEMENT[start..end], b"check");
}

/// The unified contract owns erased definitions followed by plural requires
/// and ensures clauses, with no body-statement wrapper.
#[test]
fn active_contract_parses_definitions_and_clauses_as_direct_children() {
    let outcome = parse_active("contract.wf", UNIFIED_CONTRACT);
    let ParseOutcome::Complete(parsed) = outcome else {
        panic!("the unified contract must parse: {outcome:?}");
    };
    let FinalizeOutcome::Complete(finalized) = finalize(
        parsed,
        FinalizeLimits {
            max_work: 4_000_000,
            max_roots: 65_536,
            max_shape_tasks: 65_536,
            max_nodes: 65_536,
            max_child_edges: 65_536,
            max_terminals: 65_536,
            max_sources: 16,
        },
    ) else {
        panic!("the unified contract fixture must finalize");
    };
    let topology = &finalized.topology;
    let mut selected = Vec::new();
    for (index, node) in topology.nodes.iter().enumerate() {
        if node.production != Production::ContractBlock {
            continue;
        }
        let id = NodeId::from_index(index).expect("contract node id");
        selected.extend(
            topology
                .node_children(id)
                .expect("contract has children")
                .iter()
                .filter_map(|child| topology.node(*child).map(|record| record.production))
                .filter(|production| {
                    matches!(
                        production,
                        Production::ContractDefine
                            | Production::RequiresClause
                            | Production::EnsuresClause
                    )
                }),
        );
    }
    assert_eq!(
        selected,
        vec![
            Production::ContractDefine,
            Production::RequiresClause,
            Production::EnsuresClause,
        ],
        "definitions and clauses retain source order in one contract"
    );
}

#[test]
fn active_contract_frees_external_and_blocks_as_identifiers() {
    let outcome = parse_active("identifiers.wf", FREED_SPELLINGS_AS_IDENTIFIERS);
    assert!(matches!(outcome, ParseOutcome::Complete(_)), "{outcome:?}");
}

#[test]
fn active_contract_parses_the_complete_counted_range_statement() {
    let outcome = parse_active("range.wf", COUNTED_RANGE_STATEMENT);
    let ParseOutcome::Complete(parsed) = outcome else {
        panic!("the active tables must derive a counted range: {outcome:?}");
    };
    assert!(parsed.tree.elements.iter().any(|element| {
        matches!(
            element,
            DerivationElement::Production { production, .. }
                if *production == Production::ForStmt
        )
    }));
}

#[test]
fn active_contract_parses_and_finalizes_a_local_invariant_certificate() {
    let outcome = parse_active("invariant.wf", LOCAL_INVARIANT_STATEMENT);
    let ParseOutcome::Complete(parsed) = outcome else {
        panic!("the active tables must derive a local invariant certificate: {outcome:?}");
    };
    let invariant_statements = parsed
        .tree
        .elements
        .iter()
        .filter(|element| {
            matches!(
                element,
                DerivationElement::Production {
                    production: Production::InvariantStmt,
                    ..
                }
            )
        })
        .count();
    let proof_uses = parsed
        .tree
        .elements
        .iter()
        .filter(|element| {
            matches!(
                element,
                DerivationElement::Production {
                    production: Production::ProofUse,
                    ..
                }
            )
        })
        .count();
    assert_eq!(invariant_statements, 1);
    assert_eq!(proof_uses, 2);

    let FinalizeOutcome::Complete(_) = finalize(
        parsed,
        FinalizeLimits {
            max_work: 4_000_000,
            max_roots: 65_536,
            max_shape_tasks: 65_536,
            max_nodes: 65_536,
            max_child_edges: 65_536,
            max_terminals: 65_536,
            max_sources: 16,
        },
    ) else {
        panic!("the local invariant certificate must finalize");
    };
}

#[test]
fn retired_prove_spelling_is_an_identifier_but_use_remains_reserved() {
    let ordinary = b"fn prove() -> result: unit pure {\n  return unit;\n}\n";
    assert!(
        matches!(
            parse_active("ordinary-prove.wf", ordinary),
            ParseOutcome::Complete(_)
        ),
        "the retired prove keyword must return to IDENT"
    );

    let reserved = b"fn probe() -> result: unit pure {\n  let use = 0_i32;\n  return unit;\n}\n";
    let ParseOutcome::SourceIssue(issue) = parse_active("reserved-use.wf", reserved) else {
        panic!("use must remain excluded from IDENT");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form3);
}

#[test]
fn malformed_local_invariant_certificates_stop_at_their_first_grammar_boundary() {
    for (source, boundary) in [
        (
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant empty: left <= right {\n  }\n  return unit;\n}\n".as_slice(),
            b"}".as_slice(),
        ),
        (
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant missing_semicolon: left <= right {\n    use (left <= right)\n  }\n  return unit;\n}\n",
            b"}",
        ),
        (
            // A relation premise must be delimited: after `use IDENT` the only
            // continuations are `times` and `;`, so a bare relation stops at
            // its own operator rather than at the end of the block.
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant bare_relation: left <= right {\n    use left <= right;\n  }\n  return unit;\n}\n",
            b"<=",
        ),
        (
            // A relation with no operator: `left` completes an affine
            // expression and `right` can neither extend it nor open a block.
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant missing_operator: left right {\n    use (left <= right);\n  }\n  return unit;\n}\n",
            b"right",
        ),
        (
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant missing_open: left <= right\n    use (left <= right);\n  }\n  return unit;\n}\n",
            b"use",
        ),
        (
            // [GRAM-4, MSR-5] an `affine_factor` is an `atom`, so a field
            // selection derives under the production and [PRF-1] refuses it.
            // The grammar boundary here is the operator: `+wrap` is an
            // `infix_op` and is not one of the three affine operators, so it
            // can neither extend the expression nor stand as the relation.
            b"fn probe(value: i32, limit: i32) -> result: unit pure {\n  invariant affine_only: value <= limit {\n    use (value +wrap limit <= limit);\n  }\n  return unit;\n}\n",
            b"+wrap",
        ),
        (
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  assert disguised: left <= right {\n    use (left <= right);\n  }\n  return unit;\n}\n",
            // `assert` remains a legal IDENT and therefore starts an
            // expression statement. `disguised` is the first token that
            // cannot continue that statement; the parser must stop there.
            b"disguised",
        ),
        (
            b"fn probe(left: i32, right: i32) -> result: unit pure {\n  invariant disguised_premise: left <= right {\n    Bogus left <= right;\n  }\n  return unit;\n}\n",
            b"Bogus",
        ),
    ] {
        let outcome = parse_active("malformed-invariant.wf", source);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("malformed local invariant must reject: {outcome:?}");
        };
        assert_eq!(issue_bytes(source, issue), boundary);
    }

    let source = b"fn probe(left: i32, right: i32) -> result: unit pure {\n  use (left <= right);\n  return unit;\n}\n";
    let outcome = parse_active("stray-use.wf", source);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("a use step outside an invariant block must reject: {outcome:?}");
    };
    assert_eq!(issue.rule(), SyntaxRule::Form3);
    assert_eq!(issue_bytes(source, issue), b"use");
}

#[test]
fn loop_labels_and_break_labels_are_independently_optional() {
    let outcome = parse_active(
        "optional-loop-labels.wf",
        br#"fn probe() -> result: unit pure {
  loop {
    break;
  }
  for (
    index in 0_u64..1_u64,
    invariant within_range: index <= 1_u64
  ) {
    break;
  }
  loop @checked (
    invariant nonnegative: 0_u64 <= 1_u64
  ) {
    break @checked;
  }
  loop @outer {
    loop {
      break @outer;
    }
  }
  return unit;
}
"#,
    );
    assert!(matches!(outcome, ParseOutcome::Complete(_)), "{outcome:?}");
}

#[test]
fn counted_range_fixed_words_are_not_identifier_spellings() {
    for source in [
        b"fn for() -> result: unit pure {\n  return unit;\n}\n".as_slice(),
        b"fn probe() -> result: unit pure {\n  let in = 0_u64;\n  return unit;\n}\n",
    ] {
        let ParseOutcome::SourceIssue(issue) = parse_active("reserved-range.wf", source) else {
            panic!("for/in must be excluded from IDENT");
        };
        assert_eq!(issue.rule(), SyntaxRule::Form3);
    }
}

#[test]
fn malformed_counted_ranges_stop_at_their_first_grammar_boundary() {
    for (source, boundary) in [
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for (\n    invariant wrong_first: lower <= upper,\n  ) {\n  }\n  return unit;\n}\n".as_slice(),
            b"invariant".as_slice(),
        ),
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index lower..upper,\n  ) {\n  }\n  return unit;\n}\n",
            b"lower",
        ),
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in ..upper,\n  ) {\n  }\n  return unit;\n}\n",
            b"..",
        ),
        (
            b"fn probe() -> result: unit pure {\n  for @range (\n    index in 0_u64 . 1_u64,\n  ) {\n  }\n  return unit;\n}\n",
            b".",
        ),
        (
            b"fn probe(lower: u64) -> result: unit pure {\n  for @range (\n    index in lower..,\n  ) {\n  }\n  return unit;\n}\n",
            b",",
        ),
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in lower..upper..upper,\n  ) {\n  }\n  return unit;\n}\n",
            b"..",
        ),
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in lower..upper,\n  ) {\n  }\n  return unit;\n}\n",
            b")",
        ),
        (
            b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for @range (\n    index in lower..upper,\n    invariant blocked: lower <= upper {\n      use (lower <= upper);\n    },\n  ) {\n  }\n  return unit;\n}\n",
            b"{",
        ),
    ] {
        let outcome = parse_active("malformed-range.wf", source);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("malformed counted range must reject: {outcome:?}");
        };
        assert_eq!(issue_bytes(source, issue), boundary);
    }
}

#[test]
fn loop_headers_reject_a_trailing_comma_at_the_closing_delimiter() {
    for source in [
        b"fn probe(lower: u64, upper: u64) -> result: unit pure {\n  for (\n    index in lower..upper,\n    invariant stable: index <= upper,\n  ) {\n  }\n  return unit;\n}\n".as_slice(),
        b"fn probe(value: i32) -> result: unit pure {\n  loop (\n    invariant stable: value <= value,\n  ) {\n    break;\n  }\n  return unit;\n}\n",
    ] {
        let outcome = parse_active("trailing-loop-header-comma.wf", source);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("loop header with a trailing comma must reject: {outcome:?}");
        };
        assert_eq!(issue_bytes(source, issue), b")");
    }
}

/// Returns the exact source bytes a grammar rejection selected.
fn issue_bytes(source: &[u8], issue: super::SyntaxIssue) -> &[u8] {
    let start = usize::try_from(issue.coordinate().start().value()).unwrap_or(usize::MAX);
    let end = usize::try_from(issue.coordinate().end().value()).unwrap_or(usize::MAX);
    &source[start..end]
}

#[test]
fn retired_entry_kind_and_input_labels_are_not_grammar() {
    for source in [
        b"command fn main() -> status: std::process::ExitStatus pure {\n  return unit;\n}\n".as_slice(),
        b"fn main(command.args as args: std::text::Args) -> status: std::process::ExitStatus pure {\n  return unit;\n}\n",
    ] {
        let outcome = parse_active("retired-entry.wf", source);
        assert!(
            matches!(outcome, ParseOutcome::SourceIssue(_)),
            "{outcome:?}"
        );
    }
}

#[test]
fn declaration_and_parameter_optionals_report_their_complete_expected_sets() {
    // An ordinary parameter name must be followed by its colon.
    let unresolved_param =
        b"fn main(args own std::text::Args) -> status: std::process::ExitStatus pure {\n  return unit;\n}\n".as_slice();
    let outcome = parse_active("param.wf", unresolved_param);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("an IDENT continuing neither param arm must reject: {outcome:?}");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram2);
    assert_eq!(issue_bytes(unresolved_param, issue), b"own");
    assert_eq!(issue.expected().len(), 1);
    assert!(
        issue
            .expected()
            .contains(crate::syntax::grammar::LookaheadPredicate::Terminal(
                TerminalPredicate::Fixed(FixedTerminal::Colon)
            )),
        "an ordinary parameter name must be followed by a colon"
    );
}

/// The alias repair [MOD-5] a qualified path written where a value stands
/// carries for `pkg::qualified_source::marker`.
const QUALIFIED_MARKER_FIX: &str = "a qualified path names only a callee, type, construction or destructuring target, never a value [MOD-5]: to read the const `marker` here, add `alias marker = pkg::qualified_source::marker;` to this record's alias header and write `marker` in place of `pkg::qualified_source::marker` [MOD-4]; a const of this record's own module is written `marker` with no alias";

/// The rule, the cited bytes and the repair one rejected source selects.
fn qualified_value_issue(
    name: &'static str,
    source: &'static [u8],
) -> (SyntaxRule, &'static [u8], Option<String>) {
    let outcome = parse_active(name, source);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("{name}: a qualified path in a value position must reject: {outcome:?}");
    };
    let repair = issue
        .mechanical_fix()
        .and_then(|fix| fix.sentence(crate::RuleSet::Active, source));
    (issue.rule(), issue_bytes(source, issue), repair)
}

/// [DIAG-1, MOD-5] A qualified path that no `(` or `::` continues, written
/// where an `expr` or `affine_factor` stands, is cited at the complete path
/// with the alias that names it, expecting only the call continuation.
///
/// Before this rule the derivation failed after the path: at the next
/// statement's keyword under FORM-3 when the path ended a `let` or `set` and a
/// keyword followed, and at the `;` or operator under GRAM-5 otherwise, so a
/// writer read a call expected one line below the constant. The cases cover
/// both frontiers the failure can stop at — the `callee_path` continuation
/// (a keyword or operator follows) and the call's targs continuation once a
/// `; IDENT` or `; }` lookahead completed the callee — and both value
/// productions.
#[test]
fn qualified_const_in_a_value_position_cites_mod5_at_the_path() {
    for (name, source) in [
        (
            "set-before-set.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let holder = Holder(value: 0_u32, other: 0_u32);\n  set holder.value = pkg::qualified_source::marker;\n  set holder.other = 1_u32;\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice(),
        ),
        (
            "let-before-let.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let wanted = pkg::qualified_source::marker;\n  let other = 1_u32;\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "let-before-call.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let wanted = pkg::qualified_source::marker;\n  record(value: wanted);\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "let-before-close.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let wanted = pkg::qualified_source::marker;\n}\n",
        ),
        (
            "return-value.wf",
            b"fn main() -> result: u32 pure {\n  return pkg::qualified_source::marker;\n}\n",
        ),
        (
            "if-condition.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  if pkg::qualified_source::marker == 1_u32 {\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "left-operand.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let sum = pkg::qualified_source::marker + 1_u32;\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "requirement-operand.wf",
            b"fn bounded(value: u32) -> result: u32 pure contract {\n  requires value < pkg::qualified_source::marker;\n} {\n  return value;\n}\n",
        ),
    ] {
        let (rule, cited, repair) = qualified_value_issue(name, source);
        assert_eq!(rule, SyntaxRule::Mod5, "{name}");
        assert_eq!(cited, b"pkg::qualified_source::marker", "{name}");
        assert_eq!(repair.as_deref(), Some(QUALIFIED_MARKER_FIX), "{name}");
    }
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  let wanted = pkg::qualified_source::marker;\n  let other = 1_u32;\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice();
    let ParseOutcome::SourceIssue(issue) = parse_active("expected.wf", source) else {
        panic!("a qualified path in a value position must reject");
    };
    let expected: Vec<_> = issue.expected().iter().collect();
    assert_eq!(
        expected,
        [
            crate::syntax::grammar::LookaheadPredicate::Terminal(TerminalPredicate::Fixed(
                FixedTerminal::ColonColon
            )),
            crate::syntax::grammar::LookaheadPredicate::Terminal(TerminalPredicate::Fixed(
                FixedTerminal::LeftParen
            )),
        ],
        "a qualified path continues only as a call"
    );
}

/// [MOD-4, MOD-5] An alias path begins at `pkg`, `std` or a bound package
/// name, never at a module alias, and the grammar cannot tell the two roots
/// apart, so an IDENT-rooted path's repair also says how to spell its root.
#[test]
fn an_ident_rooted_qualified_const_repair_spells_its_root() {
    let (rule, cited, repair) = qualified_value_issue(
        "ident-root.wf",
        b"fn main() -> status: std::process::ExitStatus pure {\n  let wanted = data::origin;\n  let other = 1_u32;\n  return std::process::exit_status(code: 0_u8);\n}\n",
    );
    assert_eq!(rule, SyntaxRule::Mod5);
    assert_eq!(cited, b"data::origin");
    assert_eq!(
        repair.as_deref(),
        Some(
            "a qualified path names only a callee, type, construction or destructuring target, never a value [MOD-5]: to read the const `origin` here, add `alias origin = data::origin;` to this record's alias header and write `origin` in place of `data::origin` [MOD-4], spelling `data` as the complete module path it stands for when it is a module alias, since an alias path begins at `pkg`, `std` or a bound package name; a const of this record's own module is written `origin` with no alias"
        )
    );
}

/// [DIAG-1, GRAM-9] In an atom-only position the qualified path is a
/// forbidden call start and keeps GRAM-9 at its first two tokens, but its
/// repair is the alias, not the `let` that would bind the same refused path.
///
/// The positional argument and the two infix operands reach the atom only
/// after one token of lookahead, the `(` or the operator, so row 2 reads the
/// tokens that begin at the boundary; before, it read the `(` or operator
/// itself and FORM-3 cited `pkg` as a reserved word in an IDENT slot.
#[test]
fn qualified_const_in_an_atom_position_keeps_gram9_with_the_alias_repair() {
    for (name, source) in [
        (
            "named-argument.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let x = take(value: pkg::qualified_source::marker);\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice(),
        ),
        (
            "positional-argument.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let x = imin(pkg::qualified_source::marker, 1_u32);\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "construct-field.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let holder = Holder(value: pkg::qualified_source::marker, other: 0_u32);\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "right-operand.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let sum = 1_u32 + pkg::qualified_source::marker;\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
        (
            "compared-operand.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  if count == pkg::qualified_source::marker {\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n",
        ),
    ] {
        let (rule, cited, repair) = qualified_value_issue(name, source);
        assert_eq!(rule, SyntaxRule::Gram9, "{name}");
        assert_eq!(cited, b"pkg::", "{name}");
        assert_eq!(repair.as_deref(), Some(QUALIFIED_MARKER_FIX), "{name}");
    }
}

/// A qualified path that a call's `(` or `::` continues is a call: a nested
/// one keeps GRAM-9's binding repair, and a type application that never
/// reaches its `(` keeps GRAM-5 at the missing parenthesis [DIAG-1].
#[test]
fn a_qualified_call_is_not_a_qualified_const() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  let x = take(value: pkg::qualified_source::f(x: 1_u32));\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice();
    let ParseOutcome::SourceIssue(issue) = parse_active("nested-qualified-call.wf", source) else {
        panic!("a nested qualified call must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram9);
    assert_eq!(issue_bytes(source, issue), b"pkg::");
    assert_eq!(
        issue
            .mechanical_fix()
            .and_then(|fix| fix.sentence(crate::RuleSet::Active, source))
            .as_deref(),
        Some(
            "a `call` or `construct` in an atom position does not derive [GRAM-9]: bind the inner call with its own preceding `let` in this body and write that binder in the atom position — `let inner = f(x: 0_u64); let outer = g(y: inner);`"
        )
    );
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  let x = pkg::qualified_source::make::<u8>;\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice();
    let ParseOutcome::SourceIssue(issue) = parse_active("applied-without-call.wf", source) else {
        panic!("a type application without its call must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram5);
    assert_eq!(issue_bytes(source, issue), b";");
    assert!(issue.mechanical_fix().is_none());
}

/// [DIAG-1] row 2 reads the atom that begins after an infix operator, so a
/// construction written as the right operand is GRAM-9's forbidden construct
/// start, where the frontier's own lookahead, the operator, matched no row.
#[test]
fn a_construction_after_an_infix_operator_is_a_forbidden_atom() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  let sum = 1_u32 + Holder(value: 1_u32);\n  return std::process::exit_status(code: 0_u8);\n}\n".as_slice();
    let ParseOutcome::SourceIssue(issue) = parse_active("construct-operand.wf", source) else {
        panic!("a construction as an infix operand must reject");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram9);
    assert_eq!(issue_bytes(source, issue), b"Holder(");
}

#[test]
fn type_frontiers_use_only_the_actual_calling_context() {
    use FixedTerminal::{
        Comma, Equal, Pure, Reads, RightAngle, RightBracket, RightParen, Semicolon, Writes,
    };
    use crate::syntax::grammar::LookaheadPredicate;

    let cases: &[(&[u8], &[FixedTerminal])] = &[
        (
            b"fn main(inputs: std::process::Inputs) -> result: u32 {",
            &[Pure, Reads, Writes],
        ),
        (b"fn main(value: u64 {", &[RightParen, Comma]),
        (b"const value: u64 {", &[Equal]),
        (b"struct Cell { value: u64 {", &[Semicolon]),
        (b"fn main(value: &[u64 {", &[RightBracket]),
        (b"fn main() -> (first: u64 {", &[Comma]),
        (
            b"fn main() -> (first: u64, second: u64 {",
            &[RightParen, Comma],
        ),
        (b"fn main() -> result: Array<u64 {", &[Comma, RightAngle]),
    ];
    for (source, expected) in cases {
        let outcome = parse_active("type-context.wf", source);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("a type followed by an opening brace must reject: {outcome:?}");
        };
        assert_eq!(issue_bytes(source, issue), b"{", "{source:?}");
        let expected: Vec<_> = expected
            .iter()
            .map(|terminal| LookaheadPredicate::Terminal(TerminalPredicate::Fixed(*terminal)))
            .collect();
        assert_eq!(
            issue.expected().iter().collect::<Vec<_>>(),
            expected,
            "{source:?}"
        );
    }
}

#[test]
fn nullable_type_arguments_keep_their_own_prefix_and_the_real_outer_continuation() {
    use crate::syntax::grammar::LookaheadPredicate;

    // TYPEID's optional targs may enter with `<` or exit into the effect row.
    // The qualified spelling additionally crosses type_path's nullable
    // repetition and a production return before reaching that same suffix.
    for source in [
        b"fn main() -> result: Value {".as_slice(),
        b"fn main() -> result: pkg::Value {".as_slice(),
        b"fn main() -> result: pkg::nested::Value {".as_slice(),
    ] {
        let outcome = parse_active("nullable-context.wf", source);
        let ParseOutcome::SourceIssue(issue) = outcome else {
            panic!("the missing effect row must reject: {outcome:?}");
        };
        assert_eq!(issue_bytes(source, issue), b"{");
        let expected: Vec<_> = [
            FixedTerminal::LeftAngle,
            FixedTerminal::Pure,
            FixedTerminal::Reads,
            FixedTerminal::Writes,
        ]
        .into_iter()
        .map(|terminal| LookaheadPredicate::Terminal(TerminalPredicate::Fixed(terminal)))
        .collect();
        assert_eq!(
            issue.expected().iter().collect::<Vec<_>>(),
            expected,
            "{source:?}"
        );
    }
}

#[test]
fn bare_bool_range_guard_rejects_with_the_is_true_repair() {
    // [GRAM-5, RANGE-1] a guard requires one relation, so
    // a Bool datum written alone stops at its `:`.
    let source = b"fn inspect(nodes: &[Bool]) -> result: unit pure contract {\n  requires forall observed(k in 0_u64..nodes^.len) when nodes^[k]: k == k;\n} {\n  return unit;\n}\n".as_slice();
    let outcome = parse_active("bare-guard.wf", source);
    let ParseOutcome::SourceIssue(issue) = outcome else {
        panic!("a lone expression as a guard must reject: {outcome:?}");
    };
    assert_eq!(issue.rule(), SyntaxRule::Gram5);
    assert_eq!(issue_bytes(source, issue), b":");
    assert!(
        format!("{issue:?}").contains("`is True`"),
        "the diagnostic names the `is True` spelling: {issue:?}"
    );
}

/// [GRAM-5, RANGE-1] the suffix is parsed in guards and ordinary relations
/// so the semantic restriction can name RANGE-1 instead of a grammar error.
#[test]
fn unchanged_suffixes_parse_for_semantic_admission() {
    let source = br#"fn preserve(cell: &Array<u64, 1>) -> result: unit writes(cell) contract {
  requires cell^[0_u64] unchanged;
  requires forall incoming(k in 0_u64..cell^.len): cell^[k] unchanged;
  ensures forall preserved(k in 0_u64..entry(cell)^.len): cell^[k] unchanged;
  ensures forall guarded(k in 0_u64..cell^.len) when cell^[k] unchanged: cell^[k] == k;
} {
  return unit;
}
"#;
    let outcome = parse_active("unchanged.wf", source);
    assert!(matches!(outcome, ParseOutcome::Complete(_)), "{outcome:?}");
}

#[path = "repair_tests.rs"]
mod repair_hints;

#[test]
fn integer_match_arm_forms_are_grammar_alternatives() {
    let source = b"fn probe(value: i8) -> result: i8 pure {\n  match value {\n    -128_i8 => {\n      return 0_i8;\n    }\n    named => {\n      return 1_i8;\n    }\n    else => {\n      return 2_i8;\n    }\n  }\n}\n";
    let ParseOutcome::Complete(parsed) = parse_active("integer-match.wf", source) else {
        panic!("integer literals, named constants and else must parse as arm forms");
    };
    let limits = crate::CompilerLimits::default();
    let FinalizeOutcome::Complete(finalized) = finalize(parsed, limits.finalizer) else {
        panic!("integer arm derivation must finalize");
    };
    let crate::CanonicalOutcome::Complete(syntax) =
        crate::audit_canonical(*finalized, limits.canonical)
    else {
        panic!("integer arm fixture must use canonical formatting");
    };
    let view = crate::syntax::views::SyntaxView::new(&syntax).unwrap();
    let arms = view.descendants_with(view.root(), Production::Arm).unwrap();
    use crate::syntax::views::MatchArmHeader;
    assert!(matches!(
        view.match_arm_header(arms[0]).unwrap(),
        MatchArmHeader::Literal(_)
    ));
    assert!(matches!(
        view.match_arm_header(arms[1]).unwrap(),
        MatchArmHeader::Constant(_)
    ));
    assert_eq!(
        view.match_arm_header(arms[2]).unwrap(),
        MatchArmHeader::Else
    );
}

#[test]
fn integer_match_rejects_range_and_comma_grouped_value_headers_at_the_grammar() {
    for source in [
        b"fn probe(value: u8) -> result: unit pure { match value { 1_u8..=5_u8 => {} else => {} } }".as_slice(),
        b"fn probe(value: u8) -> result: unit pure { match value { 1_u8, 2_u8 => {} else => {} } }".as_slice(),
    ] {
        let outcome = parse_active("integer-pattern.wf", source);
        assert!(matches!(outcome, ParseOutcome::SourceIssue(_)), "{outcome:?}");
    }
}
