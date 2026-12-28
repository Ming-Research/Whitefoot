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
    if std::env::var_os("WF_INCONSISTENT").is_some() {
        assuming.push(Fact::Relation(impossible.clone()));
    }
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
    if kind == "loop" || kind.starts_with("loop@") {
        for (&header, plan) in &form.analysis.loops {
            if plan.binder.is_some() { continue }
            if let Some(site) = kind.strip_prefix("loop@") && site != format!("L{}",plan.id.0) { continue }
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
    } else if kind == "call" || kind == "transfer" || kind == "tree" {
        for (block, ir) in form.blocks.iter().enumerate() {
            for (index, instruction) in ir.instructions.iter().enumerate() {
                let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) = instruction else { continue };
                if kind != "transfer" && call.callee != f.id { continue }
                let at = Point::at(block, index)?;
                if kind == "tree" {
                    let Root::Parameter(n) = coordinates[0][0].0 else { return Err(missing()) };
                    let arg = &call.arguments[n as usize];
                    let actual = if arg.reference.is_some() {
                        let (root,path) = state.reference_path(arg.value)?.ok_or_else(missing)?;
                        state.value_at(at,root,&path)?.ok_or_else(missing)?
                    } else { state.class(arg.value)? };
                    let binding = f.parameters[n as usize].binding;
                    let node = state.node(actual);
                    eprintln!("ORIGIN {} {:?} {node:?}", f.name, binding);
                    let proper = retained(state, actual, binding) || prefix(state, actual, binding)?;
                    eprintln!("STUDY {} tree {proper}", f.name);
                    continue
                }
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
                let result=compare(state, at, vec![], pairs)?;
                eprintln!("STUDY {} call {}", f.name, result);
            }
        }
    } else { return Err(missing()) }
    Ok(())
}

use crate::ir::IrRootId;
use crate::semantic::model::{CheckedMode, CheckedStatement as S};
use std::fmt::Write;

fn directions(state: &mut State<'_>, at: Point, facts: &[Fact], old: ValueId, new: ValueId)
    -> Result<String, StateFailure>
{
    if old == new { return Ok("=".into()) }
    let mut one = One::new(Shortcuts::On);
    for (op, sign) in [(Written::Less, "-"), (Written::Greater, "+")] {
        let mut goal = Goal::relation(relation(&sum(&[(new,1)],0), op, &sum(&[(old,1)],0)));
        goal.assuming = facts.to_vec();
        if let Some(j) = one.judge(state, at, &goal)? {
            if matches!(j.outcome, Outcome::Proved) { return Ok(sign.into()) }
        }
    }
    Ok("?".into())
}

// Record the actual query context independently of the answer. Keep
// allocation numbers in the frame: renumbering can only lose a match.
fn paired(state: &mut State<'_>, f: &CheckedFunction, site: String, coordinate: String,
          at: Point, edge: &[Fact], old: ValueId, new: ValueId) -> Result<String, StateFailure> {
    let premises = state.facts_at(at)?.iter().cloned().collect::<Vec<_>>();
    let mut frame = format!("{at:?} {old:?} {new:?} {premises:?} {edge:?}");
    for i in 0..state.value_count() {
        let v=ValueId(i as u32);
        write!(frame," {:?}/{:?}/{:?}",state.node(v),state.type_of(v),state.range_of(v)).unwrap();
    }
    let digest=crate::spec::sha256::digest(frame.as_bytes());
    let mut token=String::new();
    for byte in digest { write!(token,"{byte:02x}").unwrap(); }
    let result=directions(state,at,edge,old,new)?;
    eprintln!("PAIR {} {site} {coordinate} {}.{} {token} {result}",key(f),at.block.0,at.index);
    Ok(result)
}

fn scalar_loop(state: &mut State<'_>, f: &CheckedFunction, head: Point, ordinal: u32,
               next: &[(IrBlockId, Option<crate::ir::IrNodeId>)]) -> Result<String, StateFailure> {
    if next.is_empty() { return Ok("0".into()) }
    let mut answers = vec![];
    let form = state.form();
    let mut inputs = vec![];
    for &(from, _) in next {
        let end = state.end(from);
        if One::new(Shortcuts::On).contradictory(state, end)? { return Ok("!".into()) }
        inputs.push((end, state.edge_facts(EdgeId { from, slot: 0 })?));
    }
    for (index, r) in form.analysis.roots.iter().enumerate() {
        let IrRootKey::Storage(CheckedPlaceRoot::Binding(id)) = r.key else { continue };
        let scalar = matches!(form.analysis.types[r.ty.index()], CheckedType::Integer(_));
        let root = IrRootId(index as u32);
        let Some(content) = state.content_at(root, head) else { continue };
        if inputs.iter().all(|(at, _)| state.content_at(root, *at) == Some(content)) { continue }
        let key = match f.parameters.iter().position(|p| p.binding == id) {
            Some(i) if f.parameters[i].mode == CheckedMode::Own => Root::Parameter(i as u32),
            Some(_) => continue,
            None => Root::Local(id),
        };
        if !scalar {
            use crate::semantic::model::CheckedMeasure::Length;
            let mut path = vec![Step::Measure(Length)];
            let suffix = if state.root_measures(root, &[Length])?.is_empty() {
                path.insert(0, Step::Deref);
                if !matches!(state.path_type(root, &[Step::Deref]), Ok(Some(CheckedType::Window { .. }))) { continue }
                ".inner.len"
            } else { ".len" };
            let Some(old) = state.value_at(head, root, &path)? else { continue };
            let mut signs = String::new();
            for (at, facts) in &inputs {
                let Some(new) = state.value_at(*at, root, &path)? else { return Err(missing()) };
                signs.push_str(&paired(state, f, format!("L{ordinal}"), format!("b{}{suffix}",id.0), *at, facts, old, new)?);
            }
            if signs.contains(['+','-']) { answers.push(format!("{}{suffix}:{signs}", id.0)); }
            continue
        }
        let Some(old) = state.value_of(head, &Read { root: key.clone(), steps: vec![],
            version: Version::AtPoint, domain: DomainSide::ProvedBefore })? else { continue };
        let mut signs = String::new();
        for (end, facts) in &inputs {
            let new = value(state, key.clone(), *end, Version::AtPoint)?;
            signs.push_str(&paired(state, f, format!("L{ordinal}"), format!("b{}",id.0), *end, facts, old, new)?);
        }
        if signs.contains(['+','-']) { answers.push(format!("{}:{signs}", id.0)); }
    }
    Ok(answers.join(","))
}

fn atomic_sites<'a>(body: &'a [S], result: &mut Vec<(&'a NodePath, Vec<&'a NodePath>, Vec<&'a NodePath>)>) {
    for stmt in body {
        match stmt {
            S::Loop { body, .. } | S::CountedRange { body, .. } => atomic_sites(body, result),
            S::Match { arms, .. } | S::ValueMatchLet { arms, .. } =>
                for arm in arms { atomic_sites(&arm.body, result); },
            S::Atomic { node_path, targets, body, .. } => result.push((node_path,
                targets.iter().map(|t| &t.node_path).collect(), body.iter().map(S::statement_path).collect())),
            _ => {}
        }
    }
}

pub(crate) fn key(f: &CheckedFunction) -> String {
    format!("{}:{:?}:{:?}:{}", f.id.0, f.module, f.declaration, f.symbol)
}

pub(super) fn record(f: &CheckedFunction, form: &IrFunction, names: &Names, inputs: &AnalysisInputs<'_>, mut replay: Option<&mut State<'_>>) {
    if std::env::var_os("WF_ROWS").is_some() {
        eprintln!("EFFECT {} {:?} {:?}",f.name, f.declared_state_reads, f.declared_state_writes);
    }
    eprintln!("BOUND {} {} {}",key(f),names.judged_at_template,
        f.parameters.iter().map(|p| format!("{:?}/{:?}",p.mode,p.ty)).collect::<Vec<_>>().join(",").replace(' ', "_"));
    let mut sites = vec![];
    if let Some(body) = &f.body { atomic_sites(body, &mut sites); }
    let location = |path: &NodePath| {
        let within = |p: &NodePath| path.components().starts_with(p.components());
        for (i, (node, targets, body)) in sites.iter().enumerate() {
            if within(node) {
                if targets.iter().any(|p| within(p)) { return format!("t{i}") }
                return format!("{}{i}", if body.iter().any(|p| within(p)) { "b" } else { "g" });
            }
        }
        "_".to_string()
    };
    let mut out = String::new();
    let mut first = HashMap::new();
    if let Some(s) = replay.as_deref_mut() {
        use super::super::state::loops::Iterations;
        for (i, r) in form.analysis.regions.iter().enumerate() {
            if !matches!(r.kind, IrRegionKind::CountedLoop(_)) { continue }
            let Ok(Iterations::Counted(c)) = s.counted_loop(IrRegionId(i as u32)) else { continue };
            if directions(s,c.entry,&[],c.upper,c.lower).as_deref() != Ok("-") { continue }
            if let IrTerminator::Match { targets, .. } = &form.blocks[c.header.index()].terminator
                && let Some(body) = targets.iter().find(|t| t.tag == 1) {
                first.insert((c.entry.block,c.header),body.block);
            }
        }
    }
    for (&header, plan) in &form.analysis.loops {
        let start = Point { block: IrBlockId(header), index: 0 };
        let node = form.analysis.regions.iter().find(|r| matches!(r.kind,
            IrRegionKind::Loop(id) | IrRegionKind::CountedLoop(id) if id == plan.id)).and_then(|r| r.node);
        let loc = node.map(|n| location(&form.analysis.nodes[n.index()])).unwrap_or_else(|| "?".into());
        let answer = if plan.binder.is_some() { "counted".into() } else {
            replay.as_deref_mut().and_then(|s| scalar_loop(s, f, start, plan.id.0, &plan.next).ok()).unwrap_or_else(|| "X".into())
        };
        let edges = plan.next.iter().map(|(b,_)| b.0.to_string()).collect::<Vec<_>>().join(",");
        write!(out, " L{}:{header}:{loc}:{edges}:{answer}", plan.id.0).unwrap();
    }
    for (b, block) in form.blocks.iter().enumerate() {
        let mut events = vec![];
        for (index, ins) in block.instructions.iter().enumerate() {
            let IrInstruction::Analysis(instruction) = ins else { continue };
            match instruction {
                IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => {
                    let path = &form.analysis.nodes[call.site.index()];
                    let class = if matches!(instruction, IrAnalysisInstruction::ContextStart { .. }) { "s" }
                        else if call.tail_transfer { "r" } else { "c" };
                    let mut proof = vec![];
                    if !names.supplied.contains(&call.callee) && let Some(state) = replay.as_deref_mut() {
                        let at = Point { block: IrBlockId(b as u32), index };
                        if One::new(Shortcuts::On).contradictory(state, at).ok() == Some(false) {
                            for (pos, (arg, param)) in call.arguments.iter().zip(&f.parameters).enumerate() {
                                if param.mode != CheckedMode::Own || !matches!(param.ty, CheckedType::Integer(_)) { continue }
                                if arg.reference.is_some() || inputs.callees.get(call.callee.0 as usize)
                                    .and_then(|c| c.parameter_types.get(pos)) != Some(&param.ty) { continue }
                                let Ok(old) = value(state, Root::Parameter(pos as u32), at, Version::Entry) else { continue };
                                let Ok(new) = state.class(arg.value) else { continue };
                                if paired(state,f,format!("call{}",call.site.0),format!("p{pos}"),at,&[],old,new).as_deref() == Ok("-") {
                                    proof.push(pos.to_string());
                                }
                            }
                        }
                    }
                    events.push(format!("{class}{}:{}:{}:{}:{}:{}", call.callee.0, location(path),
                        u8::from(call.formal_contract.is_some()), if f.waiting.calls.contains(path) {
                            if names.supplied.contains(&call.callee) { 2 } else { 1 }
                        } else { 0 },
                        call.site.0, proof.join(".")));
                }
                IrAnalysisInstruction::Hold { target: 0, .. } => events.push("a".to_string()),
                IrAnalysisInstruction::ContextAwait { .. } | IrAnalysisInstruction::ContextJoin { .. } =>
                    events.push("j".to_string()),
                _ => {}
            }
        }
        let successors = match &block.terminator {
            IrTerminator::Jump { target, .. } => vec![first.get(&(IrBlockId(b as u32),*target)).unwrap_or(target).0.to_string()],
            IrTerminator::Match { targets, .. } => targets.iter().map(|t| t.block.0.to_string()).collect(),
            IrTerminator::IntegerMatch { targets, default, .. } => targets.iter().map(|t| t.block.0)
                .chain(default.iter().map(|b| b.0)).map(|n| n.to_string()).collect(),
            IrTerminator::Return { .. } => vec!["R".into()],
            IrTerminator::Unreachable => vec![],
        };
        write!(out, " B{b}={}/{}", events.join(","), successors.join(",")).unwrap();
    }
    eprintln!("TRACE {} {} {} {} {}{}", key(f), format!("m{}", names.module), f.name, sites.len(), f.waiting.context_starts.len(), out);
}

use super::super::state::values::{Node, Step};
use crate::semantic::model::BindingId;

fn retained(state: &State<'_>, value: ValueId, binding: BindingId) -> bool {
    match state.node(value) {
        Node::Entry { root, path } => {
            state.form().analysis.roots[root.index()].key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))
                && !path.is_empty()
                && path.iter().all(|s| matches!(s, Step::Deref | Step::Field(_) | Step::Payload { .. } | Step::Index(_)))
        }
        Node::Select { arms, .. } => !arms.is_empty() && arms.iter().all(|v| retained(state,*v,binding)),
        Node::Cond { then, otherwise, .. } => retained(state,*then,binding) && retained(state,*otherwise,binding),
        _ => false,
    }
}

// A loop-carried window has an entry prefix if all initial inputs name
// the entry window and every change admitted in the loop removes its last
// element. The row hands the old last element to the caller. Check that
// result's identity as well as the set of writes.
fn prefix(state: &mut State<'_>, actual: ValueId, binding: BindingId) -> Result<bool, StateFailure> {
    let Node::Header { content, path } = state.node(actual) else { return Ok(false) };
    if !matches!(path.as_slice(), [Step::Index(_)]) { return Ok(false) }
    let content = *content;
    let root = state.content_root(content).ok_or_else(missing)?;
    let Some((block, None)) = state.definition(content) else { return Ok(false) };
    let header = IrBlockId(block as u32);
    if !state.is_header(header) { return Ok(false) }
    let base = state.arm_edges(header);
    if base.is_empty() { return Ok(false) }
    for edge in base {
        let original = state.value_at(state.end(edge.from), root, &[])?.ok_or_else(missing)?;
        if !retained(state, original, binding) { return Ok(false) }
    }
    let mut found = false;
    for (b,body) in state.form().blocks.iter().enumerate() {
        if !state.dominates(header, IrBlockId(b as u32)) { continue }
        for ins in &body.instructions {
            let IrInstruction::Analysis(op) = ins else { continue };
            if !op.new_contents().iter().any(|w| w.root == root) { continue }
            let IrAnalysisInstruction::Call { call, result } = op else { return Ok(false) };
            if state.storage_row(call)? != Some(super::super::state::StorageRow::TakeBack) { return Ok(false) }
            let Some((target, steps)) = state.reference_path(call.arguments[0].value)? else { return Ok(false) };
            if target != root || !steps.is_empty() { return Ok(false) }
            found |= state.class(*result)? == actual;
        }
    }
    Ok(found)
}
