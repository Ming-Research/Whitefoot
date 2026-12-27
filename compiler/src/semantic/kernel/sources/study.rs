//! Trial queries on a separately populated state. Input coordinates use
//! parameter ordinals and local storage ordinals in binding order.
use super::*;
use super::super::relation::{DomainSide, Root, Version, Written};
use crate::ir::IrRootKey;
use crate::semantic::CheckedPlaceRoot;
use operations::{relation, sum};

fn missing() -> StateFailure {
    StateFailure("measure or operand unavailable".into())
}

type Terms = Vec<(ValueId, i128)>;

fn compare(state: &mut State<'_>, point: Point, mut assuming: Vec<Fact>, pairs: Vec<(Terms, Terms)>)
    -> Result<String, StateFailure>
{
    let mut one = One::new(Shortcuts::On);
    let mut ask = |claim, facts: &[Fact]| {
        let goal = Goal { claim: Claim::Relation(claim), assuming: facts.to_vec() };
        Ok::<_, StateFailure>(one.judge(state, point, &goal)?.ok_or_else(missing)?.outcome)
    };
    let impossible = relation(&sum(&[], 1), Written::LessEqual, &sum(&[], 0));
    if matches!(ask(impossible, &assuming)?, Outcome::Proved) {
        return Ok("Contradictory".into());
    }
    let count = pairs.len();
    for (i, (before, after)) in pairs.into_iter().enumerate() {
        let (a, b) = (sum(&after, 0), sum(&before, 0));
        let strict = ask(relation(&a, Written::Less, &b), &assuming)?;
        if matches!(strict, Outcome::Proved) || i + 1 == count {
            return Ok(if i > 0 && matches!(strict, Outcome::Refuted) {
                "OpenPrefix".into()
            } else { format!("{strict:?}") });
        }
        let weak = ask(relation(&a, Written::LessEqual, &b), &assuming)?;
        if !matches!(weak, Outcome::Proved) { return Ok("OpenPrefix".into()) }
        assuming.push(Fact::Relation(relation(&a, Written::Equal, &b)));
    }
    Err(missing())
}

fn value(state: &mut State<'_>, root: Root, point: Point, version: Version) -> Result<ValueId, StateFailure> {
    let read = Read { root, steps: vec![], version, domain: DomainSide::ProvedBefore };
    state.value_of(point, &read)?.ok_or_else(missing)
}

pub(super) fn observe(state: &mut State<'_>, f: &CheckedFunction, assignment: &str) -> Result<(), StateFailure> {
    let form = state.form();
    let mut locals = form.analysis.roots.iter().filter_map(|r| {
        let IrRootKey::Storage(CheckedPlaceRoot::Binding(id)) = r.key else { return None };
        (!f.parameters.iter().any(|p| p.binding == id)).then_some(id)
    }).collect::<Vec<_>>();
    locals.sort_by_key(|id| id.0);
    let (kind, tuple) = assignment.split_once(':').ok_or_else(missing)?;
    let mut coordinates = Vec::new();
    for expr in tuple.split(',') {
        let mut terms = Vec::new();
        for (i, operand) in expr.split('-').enumerate() {
            let n: u32 = operand.get(1..).and_then(|s| s.parse().ok()).ok_or_else(missing)?;
            let root = match operand.as_bytes()[0] {
                b'p' => Root::Parameter(n),
                b'l' => Root::Local(*locals.get(n as usize).ok_or_else(missing)?),
                _ => return Err(missing()),
            };
            terms.push((root, if i == 0 { 1 } else { -1 }));
        }
        coordinates.push(terms);
    }
    if kind == "loop" {
        for (&header, plan) in &form.analysis.loops {
            if plan.binder.is_some() { continue }
            let start = Point { block: IrBlockId(header), index: 0 };
            for &(from, _) in &plan.next {
                let end = state.end(from);
                let facts = state.edge_facts(EdgeId { from, slot: 0 })?;
                let mut pairs = vec![];
                for coord in &coordinates {
                    let (mut a, mut b) = (vec![], vec![]);
                    for (root, sign) in coord.iter().cloned() {
                        a.push((value(state, root.clone(), start, Version::AtPoint)?, sign));
                        b.push((value(state, root, end, Version::AtPoint)?, sign));
                    }
                    pairs.push((a,b));
                }
                eprintln!("STUDY {} loop {}", f.name, compare(state, end, facts, pairs)?);
            }
        }
    } else if kind == "call" {
        for (block, ir) in form.blocks.iter().enumerate() {
            for (index, instruction) in ir.instructions.iter().enumerate() {
                let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) = instruction else { continue };
                if call.callee != f.id { continue }
                let at = Point::at(block, index)?;
                let mut pairs = vec![];
                for coord in &coordinates {
                    let (mut a, mut b) = (vec![], vec![]);
                    for (root, sign) in coord.iter().cloned() {
                        let Root::Parameter(n) = root else { return Err(missing()) };
                        let arg = call.arguments.get(n as usize).ok_or_else(missing)?;
                        if arg.reference.is_some() { return Err(missing()) }
                        a.push((value(state, root, at, Version::Entry)?, sign));
                        b.push((state.class(arg.value)?, sign));
                    }
                    pairs.push((a,b));
                }
                eprintln!("STUDY {} call {}", f.name, compare(state, at, vec![], pairs)?);
            }
        }
    } else { return Err(missing()) }
    Ok(())
}
