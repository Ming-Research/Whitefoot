use std::collections::{HashMap, HashSet, VecDeque};

use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlockId, IrInstruction, IrNodeId, IrPlaceId,
    IrRegionId, IrRootId, IrRootKey, IrTerminator, IrValueId,
};
use crate::lowering::{WaitSite, WaitSiteKind, wait_sites};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::FunctionId;

use super::super::derive::{self, Outcome};
use super::super::relation::{Sum, Written, compare as relation};
use super::super::state::accesses::Accessed;
use super::super::state::compare::{Overlap, compare, may_overlap};
use super::super::state::loops::Iterations;
use super::super::state::recording::KeptForm;
use super::super::state::values::{Node, Path, ValueId};
use super::super::state::{EdgeId, Point, State, StateFailure};
use super::condition::{
    Atomic, Condition, Guard, Proof, atomics, prove_block, prove_initial, read_guard,
};
use super::prepared_state;

#[derive(Clone, Debug, Default)]
pub(super) struct Protocol {
    pub(super) conditions: Vec<Condition>,
    pub(super) signatures: HashMap<FunctionId, Signature>,
    pub(super) guards: HashMap<(FunctionId, IrNodeId), usize>,
}

impl Protocol {
    pub(super) fn checks_cancellation(&self, form: &KeptForm) -> bool {
        form.cancel_state.is_some_and(|state| {
            self.conditions
                .iter()
                .any(|condition| condition.state == state)
        })
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct Signature {
    pub(super) may_guard_or_join: bool,
    pub(super) enters: Vec<(usize, usize)>,
    pub(super) exits: Vec<(usize, usize)>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Disposition {
    Rejected,
    Undetermined,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Finding {
    pub(super) site: IrNodeId,
    pub(super) disposition: Disposition,
    pub(super) reason: String,
    pub(super) condition: Option<usize>,
    pub(super) origin: Option<IrNodeId>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Handle {
    root: IrRootId,
    path: Path,
    holder: Option<IrRootId>,
}

impl Handle {
    fn same_place(&self, other: &Self) -> bool {
        self.root == other.root && self.path == other.path
    }

    /// Whether a write of `written` may leave another handle where this one is
    /// read: a question of the value read there [STATE-3].
    fn affected(&self, written: &Self) -> bool {
        self.holder == Some(written.root)
            || (self.root == written.root
                && compare(&self.path, &written.path) != Overlap::Disjoint)
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Owed {
    handle: Handle,
    condition: usize,
    origin: IrNodeId,
}

type DebtKey = (IrRootId, Path, usize);

impl Owed {
    fn key(&self) -> DebtKey {
        (self.handle.root, self.handle.path.clone(), self.condition)
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Pending {
    owed: HashSet<Owed>,
    always_owed: HashSet<DebtKey>,
    starts: HashSet<(IrRegionId, bool)>,
}

impl Pending {
    fn incur(&mut self, owed: Owed) {
        self.always_owed.insert(owed.key());
        self.owed.insert(owed);
    }

    fn discharge(&mut self, handle: &Handle, condition: usize) {
        self.always_owed
            .remove(&(handle.root, handle.path.clone(), condition));
        self.owed
            .retain(|owed| owed.condition != condition || !owed.handle.same_place(handle));
    }

    fn merge(&mut self, input: &Self) -> bool {
        let before = (self.owed.len(), self.always_owed.len(), self.starts.len());
        self.owed.extend(input.owed.iter().cloned());
        self.always_owed
            .retain(|key| input.always_owed.contains(key));
        self.starts.extend(input.starts.iter().copied());
        before != (self.owed.len(), self.always_owed.len(), self.starts.len())
    }
}

struct BlockProofs {
    atomic: Atomic,
    handle: Option<Handle>,
    conditions: Vec<(usize, Proof)>,
}

#[derive(Default)]
struct GuardMatch {
    expressible: bool,
    matched: bool,
    forbidden: Option<&'static str>,
    unrepresented: Option<&'static str>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum GuardCheck {
    Declared(usize),
    Rejected(&'static str),
    Undetermined(&'static str),
}

/// The initial and returning arrivals at a counted header differ even when
/// the compiler represents them with one header and one exhaustion edge.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Arrival {
    block: IrBlockId,
    backedge: bool,
}

struct Counted {
    first_test: Outcome,
    backedges: HashSet<EdgeId>,
}

pub(super) fn judge(form: &KeptForm, protocol: &Protocol) -> Result<Vec<Finding>, StateFailure> {
    judge_with_guards(form, protocol).map(|(findings, _)| findings)
}

pub(super) fn judge_with_guards(
    form: &KeptForm,
    protocol: &Protocol,
) -> Result<(Vec<Finding>, HashMap<IrNodeId, GuardCheck>), StateFailure> {
    let sites = wait_sites(&form.form, &form.function)
        .map_err(|error| StateFailure(format!("{error:?}")))?;
    let mut flow = Flow {
        form,
        protocol,
        state: prepared_state(form)?,
        sites,
        atomics: Vec::new(),
        findings: Vec::new(),
        created: HashMap::new(),
        transferred: HashSet::new(),
        counted: HashMap::new(),
    };
    let guards = flow.prepare()?;
    flow.walk()?;
    flow.findings.sort();
    flow.findings.dedup();
    Ok((flow.findings, guards))
}

struct Flow<'a> {
    form: &'a KeptForm,
    protocol: &'a Protocol,
    state: State<'a>,
    sites: Vec<WaitSite>,
    atomics: Vec<BlockProofs>,
    findings: Vec<Finding>,
    created: HashMap<IrValueId, Vec<(usize, IrNodeId)>>,
    transferred: HashSet<IrValueId>,
    counted: HashMap<IrBlockId, Counted>,
}

impl Flow<'_> {
    fn prepare(&mut self) -> Result<HashMap<IrNodeId, GuardCheck>, StateFailure> {
        let mut guards = HashMap::<IrNodeId, GuardMatch>::new();
        for atomic in atomics(&mut self.state, &self.sites)? {
            let node = self.form.form.analysis.regions[atomic.region.index()]
                .node
                .ok_or_else(|| StateFailure("atomic statement lacks a source node".to_owned()))?;
            if let Some((point, _)) = atomic.guard
                && let Some(read) = read_guard(&mut self.state, &atomic)?
            {
                let guard = self.form.form.blocks[point.block.index()].origins[point.index].node;
                let matches = guards.entry(guard).or_default();
                match read {
                    Guard::Predicate(predicate) => {
                        matches.expressible = true;
                        if let Some(condition) = self
                            .protocol
                            .guards
                            .get(&(self.form.function.id, guard))
                            .and_then(|&index| self.protocol.conditions.get(index))
                            .filter(|decl| decl.state == atomic.ty)
                        {
                            matches.matched |= condition.predicate.matches_guard(
                                &predicate,
                                &mut self.state,
                                &atomic,
                            )?;
                        }
                    }
                    Guard::Forbidden(reason) => matches.forbidden = Some(reason),
                    Guard::Unrepresented(reason) => matches.unrepresented = Some(reason),
                }
            }
            let mut conditions = Vec::new();
            for (index, condition) in self
                .protocol
                .conditions
                .iter()
                .enumerate()
                .filter(|(_, decl)| decl.state == atomic.ty)
            {
                match prove_block(&mut self.state, &atomic, condition) {
                    Ok(proof) => conditions.push((index, proof)),
                    Err(error) => self.issue(node, Disposition::Undetermined, error.0),
                }
            }
            let handle = self.actual(atomic.handle)?;
            if !conditions.is_empty() && handle.is_none() {
                self.issue(
                    node,
                    Disposition::Undetermined,
                    "atomic handle does not resolve to one stable place",
                );
            }
            self.atomics.push(BlockProofs {
                atomic,
                handle,
                conditions,
            });
        }
        let mut checked_guards = HashMap::new();
        for (guard, matches) in guards {
            let selected = self
                .protocol
                .guards
                .get(&(self.form.function.id, guard))
                .copied();
            let check = if let Some(reason) = matches.forbidden {
                GuardCheck::Rejected(reason)
            } else if !matches.expressible {
                GuardCheck::Undetermined(
                    matches
                        .unrepresented
                        .expect("a guard has a representation result"),
                )
            } else if let Some(condition) = selected {
                if matches.matched {
                    GuardCheck::Declared(condition)
                } else {
                    GuardCheck::Rejected("guard does not match its selected condition")
                }
            } else {
                GuardCheck::Undetermined("guard has no selected test condition")
            };
            match check {
                GuardCheck::Declared(_) => {}
                GuardCheck::Rejected(reason) => self.issue(guard, Disposition::Rejected, reason),
                GuardCheck::Undetermined(reason) => {
                    self.issue(guard, Disposition::Undetermined, reason)
                }
            }
            checked_guards.insert(guard, check);
        }
        let form = &self.form.form;
        let bindings = form
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Write { value, .. }) => Some(*value),
                _ => None,
            })
            .collect::<HashSet<_>>();
        for (block, body) in form.blocks.iter().enumerate() {
            for (index, instruction) in body.instructions.iter().enumerate() {
                if let IrInstruction::Analysis(
                    IrAnalysisInstruction::Call { call, .. }
                    | IrAnalysisInstruction::ContextStart { call, .. },
                ) = instruction
                {
                    if let Some(signature) = self.protocol.signatures.get(&call.callee) {
                        for &(parameter, _) in &signature.enters {
                            if let Some(argument) = call.arguments.get(parameter) {
                                self.transferred.insert(argument.value);
                            }
                        }
                    }
                    if let IrInstruction::Analysis(IrAnalysisInstruction::Call { result, .. }) =
                        instruction
                        && self.supplied(call, "shared_new")
                        && let [initial] = call.arguments.as_slice()
                    {
                        let value = self.state.class(initial.value)?;
                        let initial_type = self.state.type_of(value);
                        for (condition, declaration) in self
                            .protocol
                            .conditions
                            .iter()
                            .enumerate()
                            .filter(|(_, declaration)| Some(declaration.state) == initial_type)
                        {
                            match prove_initial(
                                &mut self.state,
                                Point::at(block, index)?,
                                initial.value,
                                declaration,
                            ) {
                                Ok(true) => {}
                                Ok(false) if bindings.contains(result) => self
                                    .created
                                    .entry(*result)
                                    .or_default()
                                    .push((condition, call.site)),
                                Ok(false) => self.issue(
                                    call.site,
                                    Disposition::Undetermined,
                                    "object starts with a debt before it has a stable handle place",
                                ),
                                Err(error) => {
                                    self.issue(call.site, Disposition::Undetermined, error.0)
                                }
                            }
                        }
                    }
                }
            }
        }
        for (index, region) in form.analysis.regions.iter().enumerate() {
            if !matches!(region.kind, crate::ir::IrRegionKind::CountedLoop(_)) {
                continue;
            }
            let region = IrRegionId::from_index(index)
                .ok_or_else(|| StateFailure("too many loop regions".to_owned()))?;
            let Iterations::Counted(loop_) = self.state.counted_loop(region)? else {
                continue;
            };
            let enters = relation(
                &Sum::term(loop_.lower),
                Written::Less,
                &Sum::term(loop_.upper),
            );
            let first_test = derive::judge(&mut self.state, loop_.entry, &enters)?.outcome;
            self.counted.insert(
                loop_.header,
                Counted {
                    first_test,
                    backedges: self.state.back_edges(loop_.header).into_iter().collect(),
                },
            );
        }
        Ok(checked_guards)
    }

    fn walk(&mut self) -> Result<(), StateFailure> {
        let entry = Arrival {
            block: IrBlockId(0),
            backedge: false,
        };
        let mut initial = Pending::default();
        let function = &self.form.function;
        if let Some(signature) = self.protocol.signatures.get(&function.id) {
            for &(parameter, condition) in &signature.enters {
                let handle = self.parameter(parameter)?;
                initial.incur(Owed {
                    handle,
                    condition,
                    origin: IrNodeId(0),
                });
            }
        }
        let mut pending = HashMap::from([(entry, initial)]);
        let mut queue = VecDeque::from([entry]);
        while let Some(arrival) = queue.pop_front() {
            let mut current = pending[&arrival].clone();
            let body = &self.form.form.blocks[arrival.block.index()];
            if derive::contradictory(
                &mut self.state,
                Point {
                    block: arrival.block,
                    index: 0,
                },
            )?
            .0
            {
                continue;
            }
            for index in 0..=body.instructions.len() {
                let point = Point {
                    block: arrival.block,
                    index,
                };
                self.at_point(point, &mut current)?;
                if let Some(IrInstruction::Analysis(instruction)) = body.instructions.get(index) {
                    self.instruction(point, body.origins[index].node, instruction, &mut current)?;
                }
            }
            for (slot, target) in self.state.successors(arrival.block).into_iter().enumerate() {
                let edge = EdgeId {
                    from: arrival.block,
                    slot,
                };
                if !arrival.backedge
                    && let Some(counted) = self.counted.get(&arrival.block)
                    && let IrTerminator::Match { targets, .. } = &body.terminator
                    && ((targets[slot].tag == 0 && counted.first_test == Outcome::Proved)
                        || (targets[slot].tag == 1 && counted.first_test == Outcome::Refuted))
                {
                    continue;
                }
                let edge_facts = self.state.edge_facts(edge)?;
                let end = Point {
                    block: arrival.block,
                    index: body.instructions.len(),
                };
                if derive::contradictory_with(&mut self.state, end, &edge_facts)? {
                    continue;
                }
                let backedge = self
                    .counted
                    .get(&target)
                    .is_some_and(|counted| counted.backedges.contains(&edge));
                let next = Arrival {
                    block: target,
                    backedge,
                };
                let needs_visit = match pending.entry(next) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(current.clone());
                        true
                    }
                    std::collections::hash_map::Entry::Occupied(mut slot) => {
                        slot.get_mut().merge(&current)
                    }
                };
                if needs_visit {
                    queue.push_back(next);
                }
            }
        }
        Ok(())
    }

    fn at_point(&mut self, point: Point, pending: &mut Pending) -> Result<(), StateFailure> {
        let here = |site: &&WaitSite| site.block == point.block && site.index == point.index;
        for site in self.sites.iter().filter(here).copied().collect::<Vec<_>>() {
            if let WaitSiteKind::AtomicExit { atomic } = site.kind {
                for block in self
                    .atomics
                    .iter()
                    .filter(|block| block.atomic.region == atomic)
                {
                    let Some(handle) = &block.handle else {
                        continue;
                    };
                    for &(condition, proof) in &block.conditions {
                        if proof.establishes {
                            pending.discharge(handle, condition);
                        } else if !proof.keeps {
                            pending.incur(Owed {
                                handle: handle.clone(),
                                condition,
                                origin: site.node,
                            });
                        }
                    }
                }
            }
        }
        for site in self.sites.iter().filter(here).copied().collect::<Vec<_>>() {
            match site.kind {
                WaitSiteKind::JoinBound if pending.starts.remove(&(site.region, true)) => {
                    self.barrier(site.node, "bound context join", &pending.owed);
                }
                WaitSiteKind::JoinActivation => {
                    if !pending.starts.is_empty() {
                        self.barrier(site.node, "activation exit join", &pending.owed);
                    }
                    let promised = self
                        .protocol
                        .signatures
                        .get(&self.form.function.id)
                        .map_or(&[][..], |signature| signature.exits.as_slice());
                    let mut handles = Vec::new();
                    for &(parameter, condition) in promised {
                        handles.push((self.parameter(parameter)?, condition));
                    }
                    for owed in &pending.owed {
                        if !handles.iter().any(|(handle, condition)| {
                            owed.handle.same_place(handle) && owed.condition == *condition
                        }) {
                            self.debt(
                                site.node,
                                "activation exits while restoration is owed",
                                owed,
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn instruction(
        &mut self,
        point: Point,
        node: IrNodeId,
        instruction: &IrAnalysisInstruction,
        pending: &mut Pending,
    ) -> Result<(), StateFailure> {
        match instruction {
            IrAnalysisInstruction::Await { .. } => {
                self.barrier(node, "guarded wait", &pending.owed)
            }
            IrAnalysisInstruction::Call { call, .. }
            | IrAnalysisInstruction::ContextStart { call, .. } => {
                self.call(point, call, pending)?;
            }
            IrAnalysisInstruction::Take { place, result, .. }
                if !self.transferred.contains(result) =>
            {
                self.change(
                    point,
                    node,
                    *place,
                    pending,
                    "handle is consumed while restoration is owed",
                )?;
            }
            IrAnalysisInstruction::Release { place } => {
                self.change(
                    point,
                    node,
                    *place,
                    pending,
                    "handle leaves scope while restoration is owed",
                )?;
            }
            IrAnalysisInstruction::Write { place, value, .. } => {
                self.change(
                    point,
                    node,
                    *place,
                    pending,
                    "handle is overwritten while restoration is owed",
                )?;
                if let Some(created) = self.created.get(value).cloned() {
                    if let Some(handle) = self.place(point, *place)? {
                        for (condition, origin) in created {
                            pending.incur(Owed {
                                handle: handle.clone(),
                                condition,
                                origin,
                            });
                        }
                    } else {
                        self.issue(
                            node,
                            Disposition::Undetermined,
                            "initial debt has no stable handle place",
                        );
                    }
                }
            }
            IrAnalysisInstruction::Rebind { root, .. } => {
                for owed in &pending.owed {
                    if owed.handle.holder == Some(*root) {
                        self.debt(
                            node,
                            "handle reference is rebound while restoration is owed",
                            owed,
                        );
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn call(
        &mut self,
        point: Point,
        call: &IrAnalysisCall,
        pending: &mut Pending,
    ) -> Result<(), StateFailure> {
        let start = self
            .sites
            .iter()
            .find(|site| {
                site.block == point.block
                    && site.index == point.index
                    && matches!(site.kind, WaitSiteKind::Start { .. })
            })
            .copied();
        let signature = self.protocol.signatures.get(&call.callee);
        let mut returned = Vec::new();
        if self.protocol.checks_cancellation(self.form) {
            let reason = if self.supplied(call, "cancel_source") {
                Some(
                    "the cancellation declaration creates an unfired state behind an opaque source handle",
                )
            } else if self.supplied(call, "cancel_state") {
                Some(
                    "the cancellation view cannot be associated with its creating source or never-firing watch",
                )
            } else if self.supplied(call, "cancel_fire") {
                Some("the cancellation declaration updates an object behind an opaque handle")
            } else {
                None
            };
            if let Some(reason) = reason {
                self.issue(call.site, Disposition::Undetermined, reason);
            }
        }
        if let Some(signature) = signature {
            for &(parameter, condition) in &signature.enters {
                let argument = call
                    .arguments
                    .get(parameter)
                    .ok_or_else(|| StateFailure("no transfer argument".to_owned()))?
                    .value;
                let actual = self.actual(argument)?;
                let alias = if start.is_some() {
                    self.object_value(argument)?
                } else {
                    None
                };
                let mut transferred = Vec::new();
                for owed in &pending.owed {
                    if owed.condition != condition {
                        continue;
                    }
                    if actual
                        .as_ref()
                        .is_some_and(|actual| actual.same_place(&owed.handle))
                        || (alias.is_some()
                            && alias
                                == self.state.value_at(
                                    point,
                                    owed.handle.root,
                                    &owed.handle.path,
                                )?)
                    {
                        transferred.push(owed.clone());
                    }
                }
                if !transferred
                    .iter()
                    .any(|owed| pending.always_owed.contains(&owed.key()))
                {
                    self.issue(
                        call.site,
                        Disposition::Rejected,
                        "callee requires a restoration obligation for this handle",
                    );
                }
                for owed in transferred {
                    pending.discharge(&owed.handle, owed.condition);
                }
            }
            if start.is_none() {
                if signature.may_guard_or_join {
                    self.barrier(
                        call.site,
                        "call may reach a guarded wait or join",
                        &pending.owed,
                    );
                }
                for &(parameter, condition) in &signature.exits {
                    let argument = call
                        .arguments
                        .get(parameter)
                        .ok_or_else(|| StateFailure("no returned obligation argument".to_owned()))?
                        .value;
                    if let Some(handle) = self.actual(argument)? {
                        returned.push(Owed {
                            handle,
                            condition,
                            origin: call.site,
                        });
                    } else {
                        self.issue(
                            call.site,
                            Disposition::Undetermined,
                            "returned obligation has no stable handle",
                        );
                    }
                }
            } else if !signature.exits.is_empty() {
                self.issue(
                    call.site,
                    Disposition::Rejected,
                    "a started function must restore its conditions before exit",
                );
            }
        } else if start.is_none()
            && !pending.owed.is_empty()
            && self
                .form
                .function
                .waiting
                .calls
                .contains(&self.form.form.analysis.nodes[call.site.index()])
            && !self.form.names.supplied.contains(&call.callee)
        {
            self.issue(
                call.site,
                Disposition::Undetermined,
                "waiting callee lacks an obligation summary",
            );
        }
        if let Some(site) = start
            && let WaitSiteKind::Start { bound } = site.kind
        {
            pending.starts.insert((site.region, bound));
        }
        for argument in &call.arguments {
            if self.transferred.contains(&argument.value)
                && let Some((block, Some(index))) = self.state.definition(argument.value)
                && let IrInstruction::Analysis(IrAnalysisInstruction::Take { place, .. }) =
                    &self.form.form.blocks[block].instructions[index]
            {
                self.change(
                    Point::at(block, index)?,
                    call.site,
                    *place,
                    pending,
                    "call consumes a handle with a remaining restoration obligation",
                )?;
            }
        }
        if !pending.owed.is_empty() {
            for access in self
                .state
                .accesses(point)?
                .into_iter()
                .filter(|access| access.kind.writes())
            {
                match access.place {
                    Accessed::Places { node, ref roots } => {
                        for owed in &pending.owed {
                            let handle = &owed.handle;
                            let handled = self.state.places_mut().path(handle.root, &handle.path);
                            if handle.holder.is_some_and(|root| roots.contains(&root))
                                || may_overlap(self.state.places_mut(), handled, node)
                            {
                                self.debt(
                                    call.site,
                                    "call writes a handle while restoration is owed",
                                    owed,
                                );
                            }
                        }
                    }
                    unresolved
                        if pending.owed.iter().any(|owed| {
                            unresolved.may_reach(owed.handle.root)
                                || owed
                                    .handle
                                    .holder
                                    .is_some_and(|root| unresolved.may_reach(root))
                        }) =>
                    {
                        self.issue(
                            call.site,
                            Disposition::Undetermined,
                            "unresolved call write may reach a handle while restoration is owed",
                        )
                    }
                    _ => {}
                }
            }
        }
        for owed in returned {
            pending.incur(owed);
        }
        Ok(())
    }

    fn supplied(&self, call: &IrAnalysisCall, name: &str) -> bool {
        self.form.names.supplied.contains(&call.callee)
            && self
                .form
                .names
                .functions
                .get(&call.callee)
                .is_some_and(|function| function.rsplit("::").next() == Some(name))
    }

    fn place(&mut self, point: Point, place: IrPlaceId) -> Result<Option<Handle>, StateFailure> {
        let base = self.form.form.analysis.places[place.index()].base;
        let holder = matches!(
            self.form.form.analysis.roots[base.index()].key,
            IrRootKey::Holder(_)
        )
        .then_some(base);
        Ok(self
            .state
            .place_path(point, place, usize::MAX)?
            .map(|(root, path)| Handle { root, path, holder }))
    }

    fn actual(&mut self, value: IrValueId) -> Result<Option<Handle>, StateFailure> {
        let Some((block, Some(index))) = self.state.definition(value) else {
            return Ok(None);
        };
        let point = Point::at(block, index)?;
        let instruction = &self.form.form.blocks[block].instructions[index];
        if let IrInstruction::Analysis(
            IrAnalysisInstruction::Take { place, .. }
            | IrAnalysisInstruction::Read { place, .. }
            | IrAnalysisInstruction::Borrow { place, .. },
        ) = instruction
            && let Some(handle) = self.place(point, *place)?
        {
            return Ok(Some(handle));
        }
        Ok(self
            .state
            .reference_path(value)?
            .map(|(root, path)| Handle {
                root,
                path,
                holder: None,
            }))
    }

    fn object_value(&mut self, argument: IrValueId) -> Result<Option<ValueId>, StateFailure> {
        let value = self.state.class(argument)?;
        let Node::Opaque(result) = *self.state.node(value) else {
            return Ok(Some(value));
        };
        let Some((block, Some(index))) = self.state.definition(result) else {
            return Ok(Some(value));
        };
        if let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) =
            &self.form.form.blocks[block].instructions[index]
            && (self.supplied(call, "shared_share")
                || self.supplied(call, "shared_read")
                || self.supplied(call, "shared_read_share"))
            && let [argument] = call.arguments.as_slice()
            && let Some((root, path)) = self.state.reference_path(argument.value)?
        {
            return self.state.value_at(Point::at(block, index)?, root, &path);
        }
        Ok(Some(value))
    }

    fn parameter(&self, index: usize) -> Result<Handle, StateFailure> {
        let parameter = self
            .form
            .function
            .parameters
            .get(index)
            .ok_or_else(|| StateFailure("no parameter for obligation".to_owned()))?;
        let key = IrRootKey::Storage(CheckedPlaceRoot::Binding(parameter.binding));
        let root = self
            .form
            .form
            .analysis
            .roots
            .iter()
            .position(|root| root.key == key)
            .and_then(IrRootId::from_index)
            .ok_or_else(|| StateFailure("obligation parameter has no storage".to_owned()))?;
        Ok(Handle {
            root,
            path: Vec::new(),
            holder: None,
        })
    }

    fn change(
        &mut self,
        point: Point,
        node: IrNodeId,
        place: IrPlaceId,
        pending: &Pending,
        reason: &str,
    ) -> Result<(), StateFailure> {
        let written = self.place(point, place)?;
        let raw = &self.form.form.analysis.places[place.index()];
        for owed in &pending.owed {
            if written
                .as_ref()
                .is_some_and(|written| owed.handle.affected(written))
            {
                self.debt(node, reason, owed);
            } else if written.is_none() && raw.possible_roots.contains(&owed.handle.root) {
                self.issue(
                    node,
                    Disposition::Undetermined,
                    "cannot prove that this access leaves the obligated handle in place",
                );
            }
        }
        Ok(())
    }

    fn barrier(&mut self, site: IrNodeId, reason: &str, owed: &HashSet<Owed>) {
        if self
            .protocol
            .signatures
            .get(&self.form.function.id)
            .is_some_and(|signature| !signature.may_guard_or_join)
        {
            self.issue(
                site,
                Disposition::Rejected,
                "body can reach a guarded wait or join forbidden by its signature",
            );
        }
        for owed in owed {
            self.debt(site, reason, owed);
        }
    }

    fn debt(&mut self, site: IrNodeId, reason: &str, owed: &Owed) {
        self.findings.push(Finding {
            site,
            disposition: Disposition::Rejected,
            reason: reason.to_owned(),
            condition: Some(owed.condition),
            origin: Some(owed.origin),
        });
    }

    fn issue(&mut self, site: IrNodeId, disposition: Disposition, reason: impl Into<String>) {
        self.findings.push(Finding {
            site,
            disposition,
            reason: reason.into(),
            condition: None,
            origin: None,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::state::values::Step;
    use super::{Handle, IrRootId};

    /// [STATE-3] a handle in one variant's payload stays where it is through a
    /// write of another variant's payload, and not through a write of its own
    /// or of the whole enum.
    #[test]
    fn a_write_of_another_variants_payload_leaves_a_handle() {
        let payload = |variant| Step::Payload { variant, field: 0 };
        let at = |path: &[Step]| Handle {
            root: IrRootId(0),
            path: path.to_vec(),
            holder: None,
        };
        let owed = at(&[Step::Field(0), payload(0)]);
        assert!(!owed.affected(&at(&[Step::Field(0), payload(1)])));
        for written in [&[Step::Field(0), payload(0)][..], &[Step::Field(0)], &[]] {
            assert!(owed.affected(&at(written)), "{written:?}");
        }
    }
}
