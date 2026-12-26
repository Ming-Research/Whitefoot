//! Repairs selected after grammar attribution, without changing its result.

use super::{DiagnosticResult, DiagnosticSite, ProbeContext, SyntaxRepair, SyntaxRule, fixed, has};
use crate::ClassifiedToken;
use crate::diagnostic_repairs::{
    ALIAS_FIX, ARRAY_FIX, ARRAY_TYPE_FIX, BOOLEAN_OPERATION_FIX, BORROW_MUT_FIX,
    CONDITIONAL_OPERAND_FIX, CONST_ARGUMENT_FIX, DRAFT_CONJUNCTION_FIX, EFFECT_ROW_FIX, ENTRY_FIX,
    EXACT_RELATION_FIX,
    FLAT_OPERATION_FIX, GIVE_CONDITIONAL_FIX, GRAPH_FIX, INVARIANT_FIX, LET_MUT_FIX, LET_TYPE_FIX,
    LOOP_FIX, MATCH_BINDER_FIX, RANGE1_BOOLEAN_AND_FIX, VALUE_MATCH_FIX,
};
use crate::syntax::grammar::{LookaheadPredicate, Production};
use crate::syntax::terminal::{FixedTerminal as F, TerminalPredicate as T};

pub(super) fn is_infix_operator(token: &ClassifiedToken) -> bool {
    [
        F::Plus,
        F::PlusWrap,
        F::PlusDefined,
        F::PlusChecked,
        F::PlusSat,
        F::Minus,
        F::MinusWrap,
        F::MinusDefined,
        F::MinusChecked,
        F::MinusSat,
        F::Star,
        F::StarWrap,
        F::StarDefined,
        F::StarChecked,
        F::StarSat,
        F::Slash,
        F::SlashDefined,
        F::SlashChecked,
        F::Percent,
        F::PercentDefined,
        F::PercentChecked,
        F::EqualEqual,
        F::BangEqual,
        F::LeftAngle,
        F::LessEqual,
        F::RightAngle,
        F::GreaterEqual,
    ]
    .into_iter()
    .any(|terminal| fixed(token, terminal))
}

/// How many terminals back from a `;` the `[` of a `&[T; N]` type is looked
/// for: far enough for a qualified or generic element type.
const REFERENCE_BRACKET_REACH: usize = 12;

/// Whether the `;` at `boundary` follows the element type of a `&[` written
/// just before it, as in `&[u8; 256]`. The bracket is the nearest unclosed
/// one, the terminal before it is `&`, and no `;` or brace lies between, so a
/// subscript such as `&buf[i;` is not taken for a type.
fn semicolon_after_reference_bracket(tokens: &[ClassifiedToken], boundary: usize) -> bool {
    let mut depth = 0_usize;
    for index in (boundary.saturating_sub(REFERENCE_BRACKET_REACH)..boundary).rev() {
        let Some(token) = tokens.get(index) else {
            return false;
        };
        if fixed(token, F::RightBracket) {
            depth += 1;
        } else if fixed(token, F::LeftBracket) {
            if depth == 0 {
                return index
                    .checked_sub(1)
                    .and_then(|before| tokens.get(before))
                    .is_some_and(|before| fixed(before, F::Ampersand));
            }
            depth -= 1;
        } else if fixed(token, F::Semicolon)
            || fixed(token, F::LeftBrace)
            || fixed(token, F::RightBrace)
        {
            return false;
        }
    }
    false
}

/// The infix operations whose result is not the exact sum, difference or
/// product of their operands.
const INEXACT_OPERATORS: [F; 13] = [
    F::PlusWrap, F::PlusSat, F::PlusChecked, F::MinusWrap, F::MinusSat, F::MinusChecked,
    F::StarWrap, F::StarSat, F::StarChecked, F::Slash, F::SlashChecked, F::Percent, F::PercentChecked,
];

/// Whether `spelling` is an unsigned decimal with an integer type's suffix,
/// whose digits alone are a `const` term [CONST-1].
fn is_suffixed_decimal(spelling: &[u8]) -> bool {
    std::str::from_utf8(spelling)
        .ok()
        .and_then(|spelling| spelling.split_once('_'))
        .is_some_and(|(digits, suffix)| {
            digits.bytes().all(|byte| byte.is_ascii_digit())
                && digits.parse::<u64>().is_ok()
                && matches!(
                    suffix,
                    "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
                )
        })
}

pub(super) fn attach(
    mut result: DiagnosticResult,
    context: ProbeContext,
    site: DiagnosticSite<'_>,
) -> DiagnosticResult {
    if let DiagnosticResult::Issue(issue) = &mut result {
        let boundary = site
            .tokens
            .iter()
            .position(|token| token.token().id().start() == issue.coordinate.start())
            .unwrap_or(site.tokens.len());
        let at =
            |index: usize, terminal| site.tokens.get(index).is_some_and(|t| fixed(t, terminal));
        let previous = |distance: usize, terminal| {
            boundary
                .checked_sub(distance)
                .is_some_and(|i| at(i, terminal))
        };
        let expects = |terminal| {
            issue
                .expected
                .iter()
                .any(|p| p == LookaheadPredicate::Terminal(terminal))
        };
        let spelling = |index: usize| {
            let id = site.tokens.get(index)?.token().id();
            let start = usize::try_from(id.start().value()).ok()?;
            let end = usize::try_from(id.end().value()).ok()?;
            site.bundle.file(site.source)?.bytes().get(start..end)
        };
        let word = |index: usize, text: &[u8]| spelling(index) == Some(text);
        let prior_word = |distance: usize, text: &[u8]| {
            boundary
                .checked_sub(distance)
                .is_some_and(|i| word(i, text))
        };
        let graph = matches!(
            context.production,
            Production::GraphFile
                | Production::GraphSegment
                | Production::ModuleRow
                | Production::ModulePath
                | Production::PackageDecl
                | Production::EntryDecl
        );
        let in_expression = expects(T::Literal)
            || matches!(
                context.production,
                Production::Expr
                    | Production::Atom
                    | Production::Place
                    | Production::Pbase
                    | Production::Psuffix
                    | Production::InfixTail
                    | Production::TruthApply
                    | Production::OrdinaryLetRhs
                    | Production::PropagateLetRhs
                    | Production::Fieldinit
                    | Production::FieldinitList
                    | Production::AtomList
                    | Production::ReturnStmt
                    | Production::GiveStmt
                    | Production::SetStmt
            )
            // A first positional atom can stop at the call's argument
            // optional before diagnostic traversal enters `atom_list`.
            // Its delimiters distinguish it from callee and type arguments.
            || (context.production == Production::Call
                && expects(T::Fixed(F::RightParen))
                && expects(T::Fixed(F::Comma)));
        let hint = if graph {
            Some(GRAPH_FIX)
        } else if previous(1, F::Give) && (at(boundary, F::If) || at(boundary, F::Match)) {
            Some(GIVE_CONDITIONAL_FIX)
        } else if expects(T::Literal) && (at(boundary, F::If) || at(boundary, F::Match)) {
            Some(CONDITIONAL_OPERAND_FIX)
        } else if expects(T::Fixed(F::Pure))
            && (at(boundary, F::LeftBrace) || at(boundary, F::Waits))
        {
            Some(EFFECT_ROW_FIX)
        } else if (context.after_value_match || context.production == Production::ValueMatch)
            && at(boundary, F::Semicolon)
            && previous(1, F::RightBrace)
        {
            Some(VALUE_MATCH_FIX)
        } else if (at(boundary, F::RightParen)
            && previous(1, F::LeftParen)
            && (previous(2, F::Loop)
                || boundary.checked_sub(2).is_some_and(|i| {
                    site.tokens.get(i).is_some_and(|t| has(t, T::Label))
                        && i.checked_sub(1).is_some_and(|j| at(j, F::Loop))
                })))
            || (at(boundary, F::LeftParen)
                && at(boundary + 1, F::RightParen)
                && previous(1, F::Loop))
        {
            Some(LOOP_FIX)
        } else if (previous(1, F::Invariant) || previous(2, F::Invariant))
            && matches!(
                context.production,
                Production::HeaderInvariant | Production::LoopStmt | Production::ForStmt
            )
        {
            Some(INVARIANT_FIX)
        } else if context.match_binder
            && matches!(
                context.production,
                Production::Fieldbind | Production::FieldbindList | Production::Arm
            )
            && (expects(T::Fixed(F::Colon)) || at(boundary, F::RightParen))
        {
            Some(MATCH_BINDER_FIX)
        } else if (word(boundary, b"mut") && previous(1, F::Let))
            || (prior_word(1, b"mut") && previous(2, F::Let))
        {
            Some(LET_MUT_FIX)
        } else if at(boundary, F::Colon) && previous(2, F::Let) {
            Some(LET_TYPE_FIX)
        } else if (word(boundary, b"mut") && previous(1, F::Ampersand))
            || (prior_word(1, b"mut") && previous(2, F::Ampersand))
        {
            Some(BORROW_MUT_FIX)
        } else if matches!(context.production, Production::Program | Production::Item)
            && at(boundary, F::Use)
        {
            Some(ALIAS_FIX)
        } else if matches!(context.production, Production::Program | Production::Item)
            && at(boundary, F::Entry)
            && at(boundary + 1, F::Fn)
        {
            Some(ENTRY_FIX)
        } else if at(boundary, F::Ampersand)
            && (at(boundary + 1, F::Ampersand) || previous(1, F::Ampersand))
        {
            if site.bundle.rule_set() == crate::RuleSet::Draft {
                Some(DRAFT_CONJUNCTION_FIX)
            } else if context.in_range {
                Some(RANGE1_BOOLEAN_AND_FIX)
            } else if !context.in_contract || context.in_contract_define {
                Some(BOOLEAN_OPERATION_FIX)
            } else {
                None
            }
        } else if (at(boundary, F::LeftBracket)
            && expects(T::TypeIdentifier)
            && expects(T::Fixed(F::U8)))
            || (at(boundary, F::Semicolon)
                && expects(T::Fixed(F::RightBracket))
                && semicolon_after_reference_bracket(site.tokens, boundary))
        {
            Some(ARRAY_TYPE_FIX)
        } else if context.in_contract
            && site.bundle.rule_set() == crate::RuleSet::Draft
            && INEXACT_OPERATORS.into_iter().any(|operator| at(boundary, operator))
        {
            Some(EXACT_RELATION_FIX)
        } else if !context.in_contract
            && at(boundary, F::LeftBracket)
            && (in_expression
                || (context.in_expression
                    && previous(1, F::RightAngle)
                    && expects(T::Fixed(F::LeftParen))))
        {
            Some(ARRAY_FIX)
        } else if !context.in_contract
            && ((at(boundary, F::LeftParen) && in_expression)
                || (in_expression
                    && site.tokens.get(boundary).is_some_and(is_infix_operator)
                    && !expects(T::Fixed(F::Colon))))
        {
            Some(FLAT_OPERATION_FIX)
        } else if expects(T::Digits)
            // A `targ` admits a type here too and a `const` is CONST-1's; the
            // multiplicity of a `proof_use` is neither.
            && (expects(T::Fixed(F::U8)) || issue.rule == SyntaxRule::Const1)
            && spelling(boundary).is_some_and(is_suffixed_decimal)
        {
            Some(CONST_ARGUMENT_FIX)
        } else {
            None
        };
        issue.mechanical_fix = hint.map(SyntaxRepair::Fixed).or(issue.mechanical_fix);
    }
    result
}
