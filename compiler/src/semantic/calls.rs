//! What the calls of a checked program show of its functions, for either
//! checker: the row a callee's signature gives, every ordinary call of a
//! body, and the components of a call graph.

use super::model::{
    CheckedExpression, CheckedMode, CheckedSetTarget, CheckedStatement, CheckedType, FunctionId,
};
use crate::NodePath;

/// The transport one call selects for one declared parameter [CALL-1,
/// CALL-2, CALL-3, CALL-5].
///
/// [CALL-5] fixes the selector: the callee's declared parameter mode and
/// type, and its declared contract, and nothing else. The argument
/// expression's shape, the callee's name, and every summary derived from the
/// callee's body are not selectors, so this value is computed once per
/// declared parameter and is the same at every call site of it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum CallTransport {
    /// [CALL-1] A reference parameter whose declared row carries no `writes`
    /// of any path rooted at it. [EFF-2]'s both-ways check then lets no
    /// `writes` occurrence project from this parameter: it contributes no
    /// write, and a fact supported by the actual dies only through another
    /// argument's projected write.
    ReadOnlyReference,
    /// [CALL-2] A value delivered at an `own` parameter. An affine or linear
    /// actual is a consuming use, which kills every fact whose support
    /// contains that actual's root [ENT-5](c); a copy actual is a duplicate
    /// and kills nothing. Either way the result carries exactly the callee's
    /// declared relations.
    Value,
    /// [CALL-3] A range reference parameter `&[T]` [REF-4]: a projected
    /// write reaches the range's storage, which for an element type with
    /// descriptor storage of its own includes that element's measures, and
    /// reaches no measure of the origin place itself nor of the range
    /// reference.
    ViewedRange,
    /// [CALL-5] No transport is selected, so a projected write kills
    /// conservatively: an ordinary descriptor-storage-overlapping [ENT-5]
    /// event [MSR-2].
    #[default]
    Conservative,
}

impl CallTransport {
    /// The transport a declared parameter selects, read from its declared
    /// reference kind and from whether its own declared row writes any path
    /// rooted at it [CALL-5].
    ///
    /// [CALL-1] is keyed on the row rather than on a mode, because v0.60 has
    /// one reference kind and no shared/unique spelling: a reference the row
    /// only reads keeps every fact, and a reference the row writes kills
    /// conservatively. `&[T]` is [CALL-3]'s range reference whatever its row
    /// carries, its own rule classifying how far such a write reaches.
    pub(crate) const fn of_declaration(mode: CheckedMode, row_writes_here: bool) -> Self {
        match mode {
            CheckedMode::Range | CheckedMode::Run => Self::ViewedRange,
            CheckedMode::Own => Self::Value,
            CheckedMode::Reference if !row_writes_here => Self::ReadOnlyReference,
            CheckedMode::Reference => Self::Conservative,
        }
    }

    /// Whether a write projected through this transport reaches element
    /// storage only, so it kills the measures of the written elements and
    /// none of the origin place's own [CALL-3, MSR-2].
    pub(crate) const fn writes_element_storage(self) -> bool {
        matches!(self, Self::ViewedRange)
    }
}

/// Kill-relevant [EFF-2] projection of one callee signature: for each
/// parameter, whether the callee's declared effect row writes the region that
/// parameter carries, so a call kills exactly the facts whose support
/// overlaps that actual's resolved place [ENT-5](b), and which transport
/// [CALL-5] selects for that parameter, which is what fixes how far such a
/// write reaches [CALL-1, CALL-2, CALL-3].
#[derive(Clone, Debug, Default)]
pub(crate) struct EntailmentCallee {
    /// Whether a call to this callee makes its caller take part in the range
    /// judgment: the callee states a range requirement or owes a range
    /// postcondition.
    pub(crate) range_boundary: bool,
    /// Whether the callee states a range requirement, which the range
    /// judgment discharges at each call to it [RANGE-3], or a requirement
    /// only the draft's formation forms, which the new checker does; a range
    /// postcondition is owed at the callee's own exits and supplies facts at
    /// the call.
    pub(crate) range_requirements: bool,
    /// The prelude storage row this callee is [OP-10, OP-11], whose Result
    /// value cell the state reads in place of the declared row.
    pub(crate) storage_row: Option<super::kernel::state::StorageRow>,
    /// What the draft says of this callee's result beyond its contract, where
    /// it is a prelude function it says so of [OP-13, STATE-2].
    pub(crate) given_result: Option<super::kernel::state::GivenResult>,
    pub(crate) parameter_declarations: Vec<crate::DeclarationId>,
    pub(crate) parameter_modes: Vec<CheckedMode>,
    /// Each parameter's type, or its referent's.
    pub(crate) parameter_types: Vec<CheckedType>,
    /// Per parameter, the `epsuffix*` of every declared `writes` entry
    /// rooted at it [EFF-1]. The steps are complete: [EFF-5] substitutes the
    /// path and [OWN-7] compares the result, so a truncated step list would
    /// under-approximate the write.
    pub(crate) parameter_writes: Vec<Vec<Vec<super::model::CheckedEffectStep>>>,
    /// Per parameter, the `epsuffix*` of every declared `reads` entry rooted
    /// at it [EFF-1], which a call's accesses substitute as its reads
    /// [EFF-5]; `None` where the row was formed without its reads.
    pub(crate) parameter_reads: Option<Vec<Vec<Vec<super::model::CheckedEffectStep>>>>,
    /// Per parameter, the `epsuffix*` of every write the body exhibits
    /// [EFF-2], which a row narrowed to the body's writes would declare;
    /// `None` for a body-less row, whose declared row is all there is.
    pub(crate) parameter_exhibited_writes: Option<Vec<Vec<Vec<super::model::CheckedEffectStep>>>>,
    pub(crate) parameter_transports: Vec<CallTransport>,
}

impl EntailmentCallee {
    /// The callee row of one signature, and the prelude storage row its name
    /// and declaration select, or what the draft gives of its result, which
    /// `is_prelude` decides only for the name of such a callee.
    pub(crate) fn of_signature<Failure>(
        parameters: impl Iterator<Item = (crate::DeclarationId, CheckedMode, CheckedType)>,
        writes: &[super::model::CheckedStatePath],
        exhibited: Option<&[super::model::CheckedStatePath]>,
        name: &str,
        is_prelude: impl Fn() -> Result<bool, Failure>,
    ) -> Result<Self, Failure> {
        let mut callee = Self::from_signature(parameters, writes, exhibited);
        callee.storage_row = super::kernel::state::StorageRow::of(name, &is_prelude)?;
        callee.given_result = super::kernel::state::GivenResult::of(name, &is_prelude)?;
        Ok(callee)
    }

    /// The row with its declared `reads` entries, rooted per parameter as
    /// its writes are.
    pub(crate) fn with_reads(mut self, reads: &[super::model::CheckedStatePath]) -> Self {
        self.parameter_reads = Some(
            self.parameter_declarations
                .iter()
                .map(|declaration| {
                    reads
                        .iter()
                        .filter(|path| path.root == *declaration)
                        .map(|path| path.steps.clone())
                        .collect()
                })
                .collect(),
        );
        self
    }

    /// Canonical prelude grow/grow_paged relocation [ENT-5].
    pub(crate) fn relocation(&self) -> bool {
        self.storage_row
            .is_some_and(super::kernel::state::StorageRow::relocates)
    }

    /// Derives the projection from one callee's parameter modes, declared
    /// types, and declared `writes` regions. A row with no `writes` kills
    /// nothing; a written region reached only through a `&uniq` actual kills
    /// through exactly that actual, and the transport that parameter's
    /// declaration selects fixes whether such a write reaches the origin's
    /// descriptor storage or only a viewed range's element storage.
    pub(crate) fn from_signature(
        parameters: impl Iterator<Item = (crate::DeclarationId, CheckedMode, CheckedType)>,
        writes: &[super::model::CheckedStatePath],
        exhibited: Option<&[super::model::CheckedStatePath]>,
    ) -> Self {
        let parameters = parameters.collect::<Vec<_>>();
        let rooted = |paths: &[super::model::CheckedStatePath]| {
            parameters
                .iter()
                .map(|(declaration, _, _)| {
                    paths
                        .iter()
                        .filter(|path| path.root == *declaration)
                        .map(|path| path.steps.clone())
                        .collect()
                })
                .collect()
        };
        Self {
            range_boundary: false,
            range_requirements: false,
            storage_row: None,
            given_result: None,
            parameter_reads: None,
            parameter_exhibited_writes: exhibited.map(rooted),
            parameter_declarations: parameters
                .iter()
                .map(|(declaration, _, _)| *declaration)
                .collect(),
            parameter_writes: parameters
                .iter()
                .map(|(declaration, _, _)| {
                    writes
                        .iter()
                        .filter(|path| path.root == *declaration)
                        .map(|path| path.steps.clone())
                        .collect()
                })
                .collect(),
            parameter_transports: parameters
                .iter()
                .map(|(declaration, mode, _)| {
                    let writes_here = writes.iter().any(|path| path.root == *declaration);
                    CallTransport::of_declaration(*mode, writes_here)
                })
                .collect(),
            parameter_types: parameters.iter().map(|(_, _, ty)| *ty).collect(),
            parameter_modes: parameters.into_iter().map(|(_, mode, _)| mode).collect(),
        }
    }
}

/// Which entries of a row are asked for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Entries {
    Reads,
    Writes,
}

impl crate::ir::IrAnalysisCall {
    /// The entries of the row the call is judged by for the argument at
    /// `position`: at a call through a function parameter the formal's
    /// [FN-5, EFF-5], and else the declared row of `callee`, whose reads are
    /// `None` where it was formed without them.
    pub(crate) fn row<'a>(
        &'a self,
        callee: &'a EntailmentCallee,
        position: usize,
        entries: Entries,
    ) -> Option<std::borrow::Cow<'a, [Vec<super::model::CheckedEffectStep>]>> {
        use std::borrow::Cow;
        if let Some(effects) = &self.formal_effects {
            let paths = match entries {
                Entries::Reads => &effects.reads,
                Entries::Writes => &effects.writes,
            };
            let root = callee.parameter_declarations.get(position)?;
            let below = paths.iter().filter(|path| path.root == *root);
            return Some(Cow::Owned(below.map(|path| path.steps.clone()).collect()));
        }
        let rows = match entries {
            Entries::Reads => callee.parameter_reads.as_ref()?,
            Entries::Writes => &callee.parameter_writes,
        };
        Some(Cow::Borrowed(rows.get(position).map_or(&[][..], Vec::as_slice)))
    }
}

/// One checked concrete ordinary-user-call occurrence collected by the same
/// structural walk that builds the FN-9 SCC graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ConcreteCallOccurrence {
    pub(crate) caller: FunctionId,
    pub(crate) node_path: NodePath,
    pub(crate) callee: FunctionId,
}

/// Collects every concrete ordinary call occurrence inside one body, in
/// source order. This is call-graph shape only: no fact, disposition, or
/// derivation is read, so consumers outside the entailment engine may use it.
pub(crate) fn collect_statement_calls(
    caller: FunctionId,
    statements: &[CheckedStatement],
    calls: &mut Vec<ConcreteCallOccurrence>,
) {
    for statement in statements {
        match statement {
            CheckedStatement::Proof(_) => {}
            CheckedStatement::Let { value, .. }
            | CheckedStatement::DestructuringLet { value, .. }
            | CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. }
            | CheckedStatement::Return { value, .. }
            | CheckedStatement::Give { value, .. } => {
                collect_expression_calls(caller, value, calls);
            }
            CheckedStatement::PropagateLet { scrutinee, .. } => {
                collect_expression_calls(caller, scrutinee, calls);
            }
            CheckedStatement::Set { target, value, .. } => {
                match target {
                    CheckedSetTarget::Place(_) => {}
                    CheckedSetTarget::RangeIndex(target) => {
                        for offset in target.offsets() {
                            collect_expression_calls(caller, offset, calls);
                        }
                    }
                    CheckedSetTarget::Storage(target) => {
                        for offset in target.offsets() {
                            collect_expression_calls(caller, offset, calls);
                        }
                    }
                }
                collect_expression_calls(caller, value, calls);
            }
            CheckedStatement::Match {
                scrutinee, arms, ..
            }
            | CheckedStatement::ValueMatchLet {
                scrutinee, arms, ..
            } => {
                collect_expression_calls(caller, scrutinee, calls);
                for arm in arms {
                    collect_statement_calls(caller, &arm.body, calls);
                }
            }
            CheckedStatement::Loop { body, .. } => {
                collect_statement_calls(caller, body, calls);
            }
            CheckedStatement::CountedRange {
                lower, upper, body, ..
            } => {
                collect_expression_calls(caller, lower, calls);
                collect_expression_calls(caller, upper, calls);
                collect_statement_calls(caller, body, calls);
            }
            CheckedStatement::Atomic {
                targets,
                guard,
                body,
                ..
            } => {
                for key in targets
                    .iter()
                    .flat_map(crate::semantic::CheckedTarget::expressions)
                {
                    collect_expression_calls(caller, key, calls);
                }
                if let Some(guard) = guard {
                    collect_expression_calls(caller, guard, calls);
                }
                collect_statement_calls(caller, body, calls);
            }
            CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } => {}
        }
    }
}

fn collect_expression_calls(
    caller: FunctionId,
    expression: &CheckedExpression,
    calls: &mut Vec<ConcreteCallOccurrence>,
) {
    if let CheckedExpression::UserCall { function, call, .. } = expression {
        calls.push(ConcreteCallOccurrence {
            caller,
            node_path: call.clone(),
            callee: *function,
        });
    }
    for child in super::model::expression_children(expression) {
        collect_expression_calls(caller, child, calls);
    }
}

pub(crate) fn strongly_connected_components(graph: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Tarjan<'graph> {
        graph: &'graph [Vec<usize>],
        next_index: usize,
        indices: Vec<Option<usize>>,
        lowlinks: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        components: Vec<Vec<usize>>,
    }

    impl Tarjan<'_> {
        fn discover(&mut self, node: usize) {
            let index = self.next_index;
            self.next_index += 1;
            self.indices[node] = Some(index);
            self.lowlinks[node] = index;
            self.stack.push(node);
            self.on_stack[node] = true;
        }

        fn visit(&mut self, root: usize) {
            self.discover(root);
            // Retain the recursive walk's successor order and postorder,
            // without tying an FN-9 call chain to the native stack depth.
            let mut pending = vec![(root, 0)];
            while let Some((node, next_successor)) = pending.last_mut() {
                let node = *node;
                if let Some(&successor) = self.graph[node].get(*next_successor) {
                    *next_successor += 1;
                    if self.indices[successor].is_none() {
                        self.discover(successor);
                        pending.push((successor, 0));
                    } else if self.on_stack[successor] {
                        self.lowlinks[node] = self.lowlinks[node].min(
                            self.indices[successor]
                                .expect("on-stack node has a Tarjan discovery index"),
                        );
                    }
                    continue;
                }

                pending.pop();
                if Some(self.lowlinks[node]) == self.indices[node] {
                    let mut component = Vec::new();
                    loop {
                        let member = self
                            .stack
                            .pop()
                            .expect("Tarjan root retains its stack member");
                        self.on_stack[member] = false;
                        component.push(member);
                        if member == node {
                            break;
                        }
                    }
                    self.components.push(component);
                }
                if let Some(&(parent, _)) = pending.last() {
                    self.lowlinks[parent] = self.lowlinks[parent].min(self.lowlinks[node]);
                }
            }
        }
    }

    let mut tarjan = Tarjan {
        graph,
        next_index: 0,
        indices: vec![None; graph.len()],
        lowlinks: vec![0; graph.len()],
        stack: Vec::new(),
        on_stack: vec![false; graph.len()],
        components: Vec::new(),
    };
    for node in 0..graph.len() {
        if tarjan.indices[node].is_none() {
            tarjan.visit(node);
        }
    }
    tarjan.components
}

/// What [`for_each_call`] visits a call with: its callee, its call node and,
/// at a call through a function parameter, the formal's contract [FN-5].
pub(crate) type CallVisitor<'v> =
    dyn FnMut(super::model::FunctionId, &crate::NodePath, Option<&super::model::CheckedCallContract>) + 'v;

/// Visits every ordinary call in `statements`.
pub(crate) fn for_each_call(statements: &[super::model::CheckedStatement], visit: &mut CallVisitor<'_>) {
    use super::model::{CheckedStatement, expression_children};
    fn expression(value: &super::model::CheckedExpression, visit: &mut CallVisitor<'_>) {
        if let super::model::CheckedExpression::UserCall { function, call, formal_contract, .. } = value {
            visit(*function, call, formal_contract.as_deref());
        }
        for child in expression_children(value) {
            expression(child, visit);
        }
    }
    for statement in statements {
        match statement {
            CheckedStatement::Let { value, .. }
            | CheckedStatement::DestructuringLet { value, .. }
            | CheckedStatement::Set { value, .. }
            | CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. }
            | CheckedStatement::Return { value, .. }
            | CheckedStatement::Give { value, .. } => expression(value, visit),
            CheckedStatement::PropagateLet { scrutinee, .. } => expression(scrutinee, visit),
            CheckedStatement::Match {
                scrutinee, arms, ..
            }
            | CheckedStatement::ValueMatchLet {
                scrutinee, arms, ..
            } => {
                expression(scrutinee, visit);
                for arm in arms {
                    for_each_call(&arm.body, visit);
                }
            }
            CheckedStatement::Loop { body, .. } => for_each_call(body, visit),
            CheckedStatement::CountedRange {
                lower, upper, body, ..
            } => {
                expression(lower, visit);
                expression(upper, visit);
                for_each_call(body, visit);
            }
            CheckedStatement::Atomic {
                targets,
                guard,
                body,
                ..
            } => {
                for target in targets
                    .iter()
                    .flat_map(crate::semantic::CheckedTarget::expressions)
                {
                    expression(target, visit);
                }
                if let Some(guard) = guard {
                    expression(guard, visit);
                }
                for_each_call(body, visit);
            }
            CheckedStatement::Proof(_)
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. } => {}
        }
    }
}

#[cfg(test)]
mod component_tests {
    use super::strongly_connected_components;

    #[test]
    fn a_deep_call_chain_and_cycle_do_not_use_the_native_stack() {
        let count = 20_000;
        let mut graph = (1..count).map(|next| vec![next]).collect::<Vec<_>>();
        graph.push(Vec::new());
        let expected = (0..count).rev().map(|node| vec![node]).collect::<Vec<_>>();
        assert_eq!(strongly_connected_components(&graph), expected);

        graph[count - 1].push(0);
        assert_eq!(
            strongly_connected_components(&graph),
            vec![(0..count).rev().collect::<Vec<_>>()]
        );
    }

    #[test]
    fn components_agree_with_mutual_reachability_for_every_three_node_graph() {
        // Reachability is an independent partition oracle, including self
        // edges, already-completed components and edges to active ancestors.
        for edges in 0..(1 << 9) {
            let graph = (0..3)
                .map(|from| {
                    (0..3)
                        .filter(|to| edges & (1 << (3 * from + to)) != 0)
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let mut reachable = [[false; 3]; 3];
            for from in 0..3 {
                reachable[from][from] = true;
                for &to in &graph[from] {
                    reachable[from][to] = true;
                }
            }
            for via in 0..3 {
                for from in 0..3 {
                    for to in 0..3 {
                        reachable[from][to] |= reachable[from][via] && reachable[via][to];
                    }
                }
            }
            let components = strongly_connected_components(&graph);
            let mut component_of = [usize::MAX; 3];
            for (index, members) in components.iter().enumerate() {
                for &member in members {
                    assert_eq!(component_of[member], usize::MAX);
                    component_of[member] = index;
                }
            }
            for from in 0..3 {
                assert_ne!(component_of[from], usize::MAX);
                for to in 0..3 {
                    assert_eq!(
                        component_of[from] == component_of[to],
                        reachable[from][to] && reachable[to][from]
                    );
                }
            }
        }
    }
}
