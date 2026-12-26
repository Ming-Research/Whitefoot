//! [REL-2, REL-5] a relation, and each part of a range clause, is formed over
//! at most 4096 expression nodes once its definitions are substituted.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{assert_accepted, rejected};
use crate::driver::canonical_syntax;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    CallForm, DomainSide, Env, FormationFailure, Literal, Name, Parts, PendingRead, Refusal, Root, Selected,
    StepForm, Unanswered, Version, WrittenText, form_with_text,
};
use crate::semantic::model::{CheckedType, IntegerType};
use crate::syntax::NodeId;
use crate::syntax::grammar::Production;
use crate::syntax::views::SyntaxView;
use crate::{CompilerLimits, DeclarationId, RuleSet, SourceBundle, SourceInput};

/// A program whose one function states `clauses` over definitions of known
/// sizes: `d<k>` has `2^(k + 1) - 1` nodes, a sum of two of the definition
/// before it, and `e<k>` has `2^(k + 1)`, the same sum with one `i` replaced
/// by the two nodes of `p.low`. So `d10` has 2047 nodes and `e10` 2048.
fn program(doublings: usize, clauses: &str) -> String {
    let mut source = String::from(
        "struct Span {\n  low: u64;\n}\n\nfn probe(i: u64, p: Span) -> result: unit pure contract {\n  define d0 = i;\n  define e0 = p.low;\n",
    );
    for at in 1..=doublings {
        let before = at - 1;
        writeln!(source, "  define d{at} = d{before} + d{before};\n  define e{at} = e{before} + d{before};")
            .expect("a string takes text");
    }
    source.push_str(clauses);
    source.push_str("} {\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

/// The draft forms a requirement of 4096 nodes and refuses one of 4097 at
/// the definition's name that brings the count past the limit, or at the
/// comparison itself, with the repair of a value in a contract.
#[test]
fn draft_rules_form_4096_nodes_and_refuse_4097() {
    assert_accepted(&program(10, "  requires d10 <= e10;\n"), RuleSet::Draft);
    for (clause, form) in [("e10 <= e10", "e10 <= e10"), ("d10 <= e11", "e11")] {
        let source = program(11, &format!("  requires {clause};\n"));
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some("REL-5"), "{clause}: {failure}");
        let text = format!("{failure}\n");
        assert!(text.contains("\n  condition: 1\n  reason: TooManyNodes\n"), "{text}");
        assert!(
            text.contains("\n  mechanical_fix: where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`; where it reads only the parameters, take it as a parameter of its own, which the caller computes\n"),
            "{text}"
        );
        assert_eq!(cited, form, "{text}");
    }
}

/// A disjunction over the limit in an invariant is refused with no repair: no
/// change of its form is sure to keep what it states, and no parameter can
/// carry its value there.
#[test]
fn a_disjunction_over_the_limit_in_an_invariant_prints_no_repair() {
    let sum = |name: &str| vec![name; 1024].join(" + ");
    let small = format!("bor({} <= 9216_u64, {} <= 9216_u64)", sum("i"), sum("j"));
    let source = format!(
        "fn probe(i: u64, j: u64) -> result: unit pure contract {{\n  requires i <= 9_u64;\n  requires j <= 9_u64;\n}} {{\n  invariant small: {small};\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    let (failure, _) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
    let text = format!("{failure}\n");
    assert!(text.contains("\n  place: LocalInvariant\n  condition: 1\n  reason: TooManyNodes\n"), "{text}");
    assert!(!text.contains("mechanical_fix"), "{text}");
}

/// The names of [`program`]'s contract, over the syntax alone. The active
/// checker builds a clause's tree with every definition written out before
/// the relation forms, so a chain of doublings is formed here without it.
struct Names<'unit> {
    tree: SyntaxView<'unit>,
    definitions: BTreeMap<String, NodeId>,
}

const U64: CheckedType = CheckedType::Integer(IntegerType::U64);

impl Env for Names<'_> {
    fn tree(&self) -> &SyntaxView<'_> {
        &self.tree
    }
    fn domain_side(&self) -> DomainSide {
        DomainSide::ProvedBefore
    }
    fn version(&self, _: &Root, entry: bool) -> Option<Version> {
        (!entry).then_some(Version::Entry)
    }
    fn binder(&self) -> Option<Root> {
        None
    }
    fn binder_declaration(&self, _: NodeId) -> Option<DeclarationId> {
        DeclarationId::from_index(0)
    }
    fn used_declaration(&self, _: NodeId) -> Option<DeclarationId> {
        None
    }
    fn pending_read(&self, _: NodeId) -> Option<PendingRead> {
        None
    }
    fn name(&self, _: NodeId, pbase: NodeId) -> Result<Name, Unanswered> {
        let name = self.tree.source_spelling(pbase).map_err(|_| Unanswered::Malformed)?;
        if let Some(&expression) = self.definitions.get(&name) {
            return Ok(Name::Define(expression));
        }
        // `i` and `p`, which only `p.low` steps below.
        Ok(Name::Value {
            root: Root::Parameter(u32::from(name == "p")),
            selected: Selected::Value(U64),
        })
    }
    fn literal(&self, _: NodeId, _: usize) -> Result<Literal, Unanswered> {
        Ok(Literal::Integer(0, U64))
    }
    fn step(&self, _: Selected, _: NodeId, _: Option<NodeId>) -> Result<StepForm, Unanswered> {
        Ok(StepForm::Field(0, U64))
    }
    fn const_field(&self, _: DeclarationId, _: &[u32]) -> Option<Num> {
        None
    }
    fn const_generic_name(&self, _: DeclarationId) -> Option<String> {
        None
    }
    fn parts(&self, _: CheckedType) -> Parts {
        Parts::Integer
    }
    fn argument(&self, _: CheckedType) -> bool {
        false
    }
    fn admits_bare_truth(&self) -> bool {
        false
    }
    fn limits_nodes(&self) -> bool {
        true
    }
    fn variant(&self, _: CheckedType, _: NodeId) -> Result<u32, Unanswered> {
        Err(Unanswered::Malformed)
    }
    fn call(&self, _: NodeId, _: &[CheckedType]) -> Result<CallForm, Unanswered> {
        Err(Unanswered::Malformed)
    }
    fn infix(&self, _: NodeId, _: &[CheckedType]) -> Result<CallForm, Unanswered> {
        Err(Unanswered::Malformed)
    }
}

/// How `clause` forms over the definitions of [`program`]: the reason it is
/// refused for, or `None` where it forms.
fn refusal(doublings: usize, clause: &str) -> Option<Refusal> {
    let source = program(doublings, &format!("  requires {clause};\n"));
    let limits = CompilerLimits::default();
    let bundle = SourceBundle::with_limits(&[SourceInput::new("nodes.wf", source.as_bytes())], limits.source)
        .expect("a bundle");
    let unit = canonical_syntax(&bundle, limits, false).expect("canonical syntax");
    let tree = SyntaxView::new(&unit).expect("a view");
    let mut definitions = BTreeMap::new();
    for definition in tree.descendants_with(tree.root(), Production::ContractDefine).expect("definitions") {
        let expression = tree
            .first_child_with(definition, Production::Expr)
            .expect("a definition's children")
            .expect("a definition's expression");
        let written = tree.source_spelling(definition).expect("its text");
        let name = written.split_whitespace().nth(1).expect("its name");
        definitions.insert(name.to_owned(), expression);
    }
    let requirement = tree.descendants_with(tree.root(), Production::RequiresClause).expect("requirements")[0];
    let relation = tree.children(requirement).expect("a requirement's relation")[0];
    let env = Names { tree, definitions };
    match form_with_text(relation, &env, &mut WrittenText::default()) {
        Ok(_) => None,
        Err(FormationFailure::Refused { reason, .. }) => Some(reason),
        Err(other) => panic!("{clause}: {other:?}"),
    }
}

/// Each end of a range, each guard and each conclusion has a count of its
/// own: four parts of up to 4096 nodes form together, and one part past
/// them refuses the clause.
#[test]
fn each_part_of_a_range_clause_is_counted_on_its_own() {
    // `e11` has 4096 nodes and `d11` 4095; a comparison adds one.
    let clause = |start: &str, end: &str, guard: &str, conclusion: &str| {
        refusal(11, &format!("forall near(q in {start}..{end}) when {guard}: {conclusion}"))
    };
    let (at, over) = ("d10 <= e10", "e10 <= e10");
    assert_eq!(clause("e11", "e11", at, at), None);
    assert_eq!(clause("e11", "e11", at, &format!("{at}, {at}")), None);
    for refused in [
        clause("0_u64", "e11", over, at),
        clause("0_u64", "e11", at, over),
        clause("0_u64", "e11", at, &format!("{at}, {over}")),
    ] {
        assert_eq!(refused, Some(Refusal::TooManyNodes));
    }
    assert_eq!(refusal(12, "forall near(q in 0_u64..d12): q <= i"), Some(Refusal::TooManyNodes));
    assert_eq!(refusal(12, "forall near(q in e12..i): q <= i"), Some(Refusal::TooManyNodes));
}

/// A chain of sixty definitions, each twice the one before it, stands for
/// more nodes than can be formed; the count refuses it after 4096, as a
/// relation and as an end of a range.
#[test]
fn a_long_chain_of_doubling_definitions_is_refused_at_the_limit() {
    for clause in ["d60 <= i", "forall near(q in 0_u64..d60): q <= i"] {
        assert_eq!(refusal(60, clause), Some(Refusal::TooManyNodes), "{clause}");
    }
}
