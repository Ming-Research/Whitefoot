//! Builds the analysis phase of the one IR from one checked function instance.
//!
//! The build is a deterministic function of the checked function and the
//! program's callee rows and constants: it reads no proof result and no
//! target, and assigns every id in source order. A root's content is tracked
//! through the statement tree: a join gets a block parameter only for a root
//! whose content differs between its incoming edges, a loop header one for
//! every root in scope, and a final pass removes every parameter whose
//! incoming arguments other than itself are one definition (Braun et al.,
//! "Simple and Efficient Construction of Static Single Assignment Form",
//! 2013). Parameters are never merged by value: two equal values computed in
//! sibling arms are two definitions, and neither dominates the join.

mod expressions;
mod joins;
mod proof;
mod roots;
pub(crate) mod self_call;
mod statements;

use std::collections::HashMap;

pub(crate) use joins::remove_parameters_of_one_definition;

use super::SemanticCompilerFailure;
use super::calls::EntailmentCallee;
use super::model::{
    CheckedConstant, CheckedFunction, CheckedLoopId, CheckedNominal, CheckedType, DerivedConst,
};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrAnalysisTables, IrBlock, IrBlockId, IrCheckedType, IrFunction,
    IrInstruction, IrNodeId, IrOrigin, IrParameterRole, IrPhase, IrRegion, IrRegionId,
    IrRegionKind, IrRootId, IrRootKey, IrTerminator, IrType, IrValueId,
};

/// The program tables a build reads beside its checked function.
pub(crate) struct AnalysisInputs<'a> {
    /// Each function's parameter modes and declared writes, by function id.
    pub(crate) callees: &'a [EntailmentCallee],
    /// The relations the formation formed for each function's contract, which the checker's
    /// sources read.
    pub(crate) contracts: &'a super::kernel::sources::contracts::ContractTable,
    /// The program's named constants, by constant id.
    pub(crate) constants: &'a [CheckedConstant],
    /// The resolved state of the standard cancellation source, for the
    /// restoration experiment.
    #[cfg(test)]
    pub(crate) cancel_state: Option<CheckedType>,
    /// The program's nominal declarations, by nominal id, and element types, by element id, which
    /// the checker's state walks its paths through.
    pub(crate) nominals: &'a [CheckedNominal],
    pub(crate) elements: &'a [CheckedType],
    /// The const expressions over const generics, by their id.
    pub(crate) derived_consts: &'a [DerivedConst],
    pub(crate) names: SourceNames<'a>,
}

/// The names a contract restated into a function may not take, by the
/// resolver's records.
#[derive(Clone, Debug, Default)]
pub(crate) struct Taken {
    /// The `define`s and `const` generics of its declarations: its definition
    /// and, where an interface declares it too, that one.
    pub(crate) values: Vec<String>,
    /// Their range clauses' names and its body's invariant names [REL-3].
    pub(crate) invariants: Vec<String>,
    /// The values declared at the top of its module that it sees [TYPE-6]:
    /// the module's named constants, and its files' aliases of constants and
    /// modules.
    pub(crate) module_values: Vec<String>,
    /// The names its results and routes give a value, which no definition of
    /// its contract may take [REL-3].
    pub(crate) result_names: Vec<String>,
    /// The variables its contract's range clauses bind, which no definition
    /// restated before them may take [TYPE-6].
    pub(crate) clause_variables: Vec<String>,
}

/// The source text the checker's obligation keys and payloads name a node, a function or a module
/// by [DIAG-1, DIAG-2], and which functions' definitions the build supplies [SCOPE-3] and which
/// instances have their written bodies judged at another.
#[derive(Clone, Copy)]
pub(crate) struct SourceNames<'a> {
    /// The source text of the node at a path.
    pub(crate) node: &'a (dyn Fn(&NodePath) -> Option<String> + Sync),
    #[cfg(test)]
    pub(crate) location: &'a (dyn Fn(&NodePath) -> Option<(String, u64)> + Sync),
    /// What a contract restated into a function instance may not take, asked
    /// only where a repair offers one.
    pub(crate) taken: &'a (dyn Fn(super::model::FunctionId) -> Taken + Sync),
    /// A function instance's name.
    pub(crate) function: &'a (dyn Fn(super::model::FunctionId) -> Option<String> + Sync),
    /// A module's source, as its package and path name it.
    pub(crate) module: &'a (dyn Fn(crate::ModuleId) -> Option<String> + Sync),
    /// Whether the build supplies a function instance's definition.
    pub(crate) supplied: &'a (dyn Fn(super::model::FunctionId) -> bool + Sync),
    /// Whether the judgments a rule makes of the written body are made at
    /// another instance of a function's declaration and not at it [FN-2].
    pub(crate) judged_at_template: &'a (dyn Fn(super::model::FunctionId) -> bool + Sync),
    /// The name each type and const generic of the unit is declared with.
    pub(crate) generics: &'a GenericNames,
}

/// Type and const generics' names, by declaration.
pub(crate) type GenericNames =
    std::sync::Arc<std::collections::HashMap<crate::DeclarationId, String>>;

/// What the checker gave of one function: its fact sources judged by the one derivation, or what
/// stopped them.
#[derive(Clone, Debug)]
pub(crate) struct JudgedRun {
    pub(crate) sources: Result<super::kernel::sources::Sources, FormStop>,
    /// The verdict of each separation certificate, by its loop [PAR-3].
    pub(crate) certificates:
        std::collections::BTreeMap<super::model::CheckedLoopId, super::kernel::permission::Apart>,
}

/// The verdict of each separation certificate of `function`, by its loop; a
/// function without one is not walked for it.
fn certificates(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> std::collections::BTreeMap<super::model::CheckedLoopId, super::kernel::permission::Apart> {
    if function
        .range_facts
        .loops
        .values()
        .all(|counted| counted.apart.is_none())
    {
        return std::collections::BTreeMap::new();
    }
    super::kernel::permission::layers::certificates(super::kernel::permission::Read {
        function,
        form,
        contracts: inputs.contracts,
        names: &super::kernel::sources::Names::of(function, form, inputs),
        callees: inputs.callees,
        types: super::kernel::state::Types {
            nominals: inputs.nominals,
            elements: inputs.elements,
            derived_consts: inputs.derived_consts,
            constants: inputs.constants,
        },
    })
}

/// Why the checker formed no fact sources of a function.
#[derive(Clone, Debug)]
pub(crate) enum FormStop {
    /// Its state did not form.
    State(SemanticCompilerFailure),
    /// A type at one of its positions carries an invariant on more paths than
    /// the limit allows, which rejects the function [INV-2].
    OverLimit(Box<super::kernel::invariant::positions::OverLimit>),
}

impl From<SemanticCompilerFailure> for FormStop {
    fn from(failure: SemanticCompilerFailure) -> Self {
        Self::State(failure)
    }
}

/// [INV-2] whether the type at each position of `function`, whose analysis
/// phase is `form`, is within the limit on carried invariants: the state of a
/// function with a type over it does not form.
fn within_limit(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<(), FormStop> {
    match super::kernel::invariant::positions::over_limit(function, form, inputs) {
        Some(over) => Err(FormStop::OverLimit(Box::new(over))),
        None => Ok(()),
    }
}

/// Builds the analysis phase of `function`, which has a body, and, in a
/// build with debug assertions, checks it against the phase's invariants.
/// Where a compiler test records, its state is formed and kept for the
/// overlap permission.
pub(crate) fn check_form(
    function: &CheckedFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<IrFunction, SemanticCompilerFailure> {
    let form = build(function, inputs)?;
    validated(function, &form)?;
    #[cfg(test)]
    super::kernel::state::recording::observe(function, &form, inputs);
    #[cfg(test)]
    super::kernel::permission::recording::observe(function, &form, inputs);
    Ok(form)
}

/// What the checker gives of `function`, which has a body, over its analysis phase, which is
/// dropped here.
pub(crate) fn judge_form(
    function: &CheckedFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<JudgedRun, SemanticCompilerFailure> {
    let form = check_form(function, inputs)?;
    if let Err(over) = within_limit(function, &form, inputs) {
        return Ok(JudgedRun {
            sources: Err(over),
            certificates: std::collections::BTreeMap::new(),
        });
    }
    let judged = super::kernel::sources::judged(
        function,
        &form,
        inputs,
        super::kernel::derive::Shortcuts::On,
        VACUITY,
    );
    Ok(JudgedRun {
        sources: judged
            .map(|(sources, _)| sources)
            .map_err(|why| FormStop::State(SemanticCompilerFailure::state(function.id, why))),
        certificates: certificates(function, &form, inputs),
    })
}

/// In a build with debug assertions, checks `form`, the analysis phase of
/// `function`, against the phase's invariants.
fn validated(function: &CheckedFunction, form: &IrFunction) -> Result<(), SemanticCompilerFailure> {
    if !cfg!(debug_assertions) {
        return Ok(());
    }
    crate::ir::validate::validate_function(form).map_err(|violation| {
        SemanticCompilerFailure::AnalysisForm {
            function: function.id.0,
            violation,
        }
    })
}

/// Whether the specification check asks, of each goal the checker proves, whether its state is
/// contradictory: only a test build keeps the report of goals that succeed only there, which the
/// pinned repairs are checked against.
#[cfg(test)]
const VACUITY: super::kernel::sources::Vacuity = super::kernel::sources::Vacuity::Asked;
#[cfg(not(test))]
const VACUITY: super::kernel::sources::Vacuity = super::kernel::sources::Vacuity::Unasked;

/// The program tables a build reads, made once from a checked program for
/// the rewrites that take each function's analysis phase to the run phase.
pub(crate) struct ProgramAnalysis<'a> {
    callees: Vec<EntailmentCallee>,
    constants: &'a [CheckedConstant],
    nominals: &'a [CheckedNominal],
    elements: &'a [CheckedType],
    derived_consts: &'a [DerivedConst],
}

impl<'a> ProgramAnalysis<'a> {
    /// Each function's callee row from its own checked signature: its
    /// parameters' declarations, modes and types and its declared writes,
    /// which are all a build reads of a row.
    pub(crate) fn of(data: &'a super::model::CheckedProgramData) -> Self {
        let callees = data
            .functions
            .iter()
            .map(|function| {
                EntailmentCallee::from_signature(
                    function
                        .parameters
                        .iter()
                        .map(|parameter| (parameter.declaration, parameter.mode, parameter.ty)),
                    &function.declared_state_writes,
                    None,
                )
            })
            .collect();
        Self {
            callees,
            constants: &data.constants,
            nominals: &data.nominals,
            elements: &data.elements,
            derived_consts: &data.derived_consts,
        }
    }

    /// Builds `function`'s analysis phase, as the checker built it before its proof analysis. The
    /// build names no source text, no supplied definition and no contract: only the checker's keys,
    /// payloads, recorded states and judgments read them, so none is given.
    pub(crate) fn build(
        &self,
        function: &CheckedFunction,
    ) -> Result<IrFunction, SemanticCompilerFailure> {
        build(
            function,
            &AnalysisInputs {
                callees: &self.callees,
                contracts: &super::kernel::sources::contracts::ContractTable::default(),
                constants: self.constants,
                #[cfg(test)]
                cancel_state: None,
                nominals: self.nominals,
                elements: self.elements,
                derived_consts: self.derived_consts,
                names: SourceNames {
                    node: &|_: &NodePath| -> Option<String> { None },
                    #[cfg(test)]
                    location: &|_: &NodePath| None,
                    taken: &|_: super::model::FunctionId| Taken::default(),
                    function: &|_: super::model::FunctionId| -> Option<String> { None },
                    module: &|_: crate::ModuleId| -> Option<String> { None },
                    supplied: &|_: super::model::FunctionId| false,
                    judged_at_template: &|_: super::model::FunctionId| false,
                    generics: &GenericNames::default(),
                },
            },
        )
    }
}

/// Builds the analysis phase of one checked function that has a body.
pub(crate) fn build(
    function: &CheckedFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<IrFunction, SemanticCompilerFailure> {
    let failure = SemanticCompilerFailure::AnalysisFormBuild {
        function: function.id.0,
    };
    let body = function.body.as_deref().ok_or(failure)?;
    let mut builder = Builder::new(function, inputs, failure);
    builder.entry()?;
    builder.statements(body)?;
    builder.finish()
}

/// The content each root holds at the current point, by root id.
type State = Vec<Option<IrValueId>>;

/// One block under construction; its terminator is set when the block ends,
/// or when the join its edge reaches is formed.
struct PendingBlock {
    parameters: Vec<(IrValueId, IrType)>,
    parameter_roles: Vec<IrParameterRole>,
    instructions: Vec<IrInstruction>,
    origins: Vec<IrOrigin>,
    terminator: Option<IrTerminator>,
}

/// One edge into a join not yet formed: the block it leaves, the contents
/// along it and the value it delivers to a value initializer.
struct Edge {
    from: IrBlockId,
    state: State,
    delivered: Option<IrValueId>,
}

/// One loop around the statement being built.
struct LoopFrame {
    id: CheckedLoopId,
    header: IrBlockId,
    /// The roots the header carries, in its parameter order.
    carried: Vec<IrRootId>,
    breaks: Vec<Edge>,
    /// A counted loop's `continue` edges, which meet its body's fallthrough
    /// at the binder's update [FN-1]; `None` for an ordinary loop, whose
    /// `continue` returns to the header.
    continues: Option<Vec<Edge>>,
}

struct Builder<'a> {
    function: &'a CheckedFunction,
    inputs: &'a AnalysisInputs<'a>,
    failure: SemanticCompilerFailure,
    values: Vec<IrType>,
    blocks: Vec<PendingBlock>,
    tables: IrAnalysisTables,
    type_ids: HashMap<CheckedType, IrCheckedType>,
    root_ids: HashMap<IrRootKey, IrRootId>,
    node_ids: HashMap<NodePath, IrNodeId>,
    binding_types: Vec<Option<CheckedType>>,
    current: Option<IrBlockId>,
    state: State,
    region: IrRegionId,
    loops: Vec<LoopFrame>,
    /// The edges each enclosing value initializer's `give`s leave on.
    initializers: Vec<Vec<Edge>>,
    /// Obligation records not yet placed, by site.
    sites: HashMap<&'a NodePath, Vec<u32>>,
    /// The judgments of places not yet placed, by site: those answered
    /// before their call or write, and those answered after their call.
    separations: [HashMap<&'a NodePath, Vec<u32>>; 2],
    /// The postcondition records, owed at every return.
    postconditions: Vec<u32>,
    /// Where in the entry block records with no body site are placed.
    entry_records: usize,
    /// The roots a path value may name, where this function's own flow
    /// shows them: a borrow's place, passed on by reads and rebinds of a
    /// reference variable and united at joins [REF-1]. A path with none here
    /// names any of its variable's origins.
    targets: HashMap<IrValueId, Vec<IrRootId>>,
}

impl<'a> Builder<'a> {
    fn new(
        function: &'a CheckedFunction,
        inputs: &'a AnalysisInputs<'a>,
        failure: SemanticCompilerFailure,
    ) -> Self {
        let (sites, postconditions) = proof::record_sites(function);
        Self {
            function,
            inputs,
            failure,
            values: Vec::new(),
            blocks: Vec::new(),
            tables: IrAnalysisTables::default(),
            type_ids: HashMap::new(),
            root_ids: HashMap::new(),
            node_ids: HashMap::new(),
            binding_types: roots::binding_types(function),
            current: None,
            state: Vec::new(),
            region: IrRegionId(0),
            loops: Vec::new(),
            initializers: Vec::new(),
            sites,
            separations: proof::separation_sites(function),
            postconditions,
            entry_records: 0,
            targets: HashMap::new(),
        }
    }

    fn checked_type(&mut self, ty: CheckedType) -> Result<IrCheckedType, SemanticCompilerFailure> {
        if let Some(id) = self.type_ids.get(&ty) {
            return Ok(*id);
        }
        let id = IrCheckedType::from_index(self.tables.types.len()).ok_or(self.failure)?;
        self.tables.types.push(ty);
        self.type_ids.insert(ty, id);
        Ok(id)
    }

    fn value(&mut self, ty: CheckedType) -> Result<IrValueId, SemanticCompilerFailure> {
        let ty = IrType::Checked(self.checked_type(ty)?);
        let id = IrValueId::from_index(self.values.len()).ok_or(self.failure)?;
        self.values.push(ty);
        Ok(id)
    }

    fn node(&mut self, path: &NodePath) -> Result<IrNodeId, SemanticCompilerFailure> {
        if let Some(id) = self.node_ids.get(path) {
            return Ok(*id);
        }
        let id = IrNodeId::from_index(self.tables.nodes.len()).ok_or(self.failure)?;
        self.tables.nodes.push(path.clone());
        self.node_ids.insert(path.clone(), id);
        Ok(id)
    }

    fn new_block(&mut self) -> Result<IrBlockId, SemanticCompilerFailure> {
        let id = IrBlockId::from_index(self.blocks.len()).ok_or(self.failure)?;
        self.blocks.push(PendingBlock {
            parameters: Vec::new(),
            parameter_roles: Vec::new(),
            instructions: Vec::new(),
            origins: Vec::new(),
            terminator: None,
        });
        Ok(id)
    }

    /// Appends one instruction to the current block. Code no path reaches
    /// adds nothing.
    fn emit(&mut self, node: IrNodeId, instruction: IrAnalysisInstruction) {
        if let Some(block) = self.current {
            let block = &mut self.blocks[block.index()];
            block
                .instructions
                .push(IrInstruction::Analysis(instruction));
            block.origins.push(IrOrigin {
                node,
                statement: self.region,
            });
        }
    }

    fn define(&mut self, node: IrNodeId, result: IrValueId, operation: crate::IrOperation) {
        if let Some(block) = self.current {
            let ty = self.values[result.index()];
            let block = &mut self.blocks[block.index()];
            block.instructions.push(IrInstruction::Define {
                result,
                ty,
                operation,
            });
            block.origins.push(IrOrigin {
                node,
                statement: self.region,
            });
        }
    }

    /// Ends the current block; nothing after it is reachable until another
    /// block is entered.
    fn terminate(&mut self, terminator: IrTerminator) {
        if let Some(block) = self.current.take() {
            self.blocks[block.index()].terminator = Some(terminator);
        }
    }

    /// Opens a statement region below the current one; the caller restores
    /// the returned region with [`Self::leave`].
    fn enter(
        &mut self,
        kind: IrRegionKind,
        node: Option<&NodePath>,
    ) -> Result<IrRegionId, SemanticCompilerFailure> {
        let node = node.map(|node| self.node(node)).transpose()?;
        let id = IrRegionId::from_index(self.tables.regions.len()).ok_or(self.failure)?;
        let start = u32::try_from(self.blocks.len()).map_err(|_| self.failure)?;
        self.tables.regions.push(IrRegion {
            kind,
            node,
            parent: (!self.tables.regions.is_empty()).then_some(self.region),
            entry: self.current.unwrap_or(IrBlockId(0)),
            blocks: start..start,
        });
        Ok(std::mem::replace(&mut self.region, id))
    }

    fn leave(&mut self, previous: IrRegionId) -> Result<(), SemanticCompilerFailure> {
        let end = u32::try_from(self.blocks.len()).map_err(|_| self.failure)?;
        self.tables.regions[self.region.index()].blocks.end = end;
        self.region = previous;
        Ok(())
    }

    /// Records `content` as `root`'s content from here on.
    fn set_content(&mut self, root: IrRootId, content: IrValueId) {
        if self.state.len() <= root.index() {
            self.state.resize(root.index() + 1, None);
        }
        self.state[root.index()] = Some(content);
    }

    /// The entry block: every incoming root's content, the requirements
    /// holding at entry, each after the records of its own reads, and the point where records with no body site go.
    fn entry(&mut self) -> Result<(), SemanticCompilerFailure> {
        let entry = self.new_block()?;
        self.current = Some(entry);
        self.enter(IrRegionKind::Body, None)?;
        let function = self.function;
        for parameter in &function.parameters {
            let node = self.node(&parameter.node_path)?;
            let mut keys = Vec::with_capacity(2);
            if self.is_holder(parameter.binding) {
                keys.push(IrRootKey::Holder(parameter.binding));
            }
            keys.push(IrRootKey::Storage(super::CheckedPlaceRoot::Binding(
                parameter.binding,
            )));
            for key in keys {
                let root = self.root(key)?;
                self.introduce(root, node);
                let content = self.content_value(root)?;
                self.emit(
                    node,
                    IrAnalysisInstruction::EntryContent {
                        result: content,
                        root,
                    },
                );
                self.set_content(root, content);
            }
        }
        for (ordinal, requirement) in function.requirements.iter().enumerate() {
            let node = self.node(&requirement.clause)?;
            let ordinal = u32::try_from(ordinal).map_err(|_| self.failure)?;
            self.emit(
                node,
                IrAnalysisInstruction::Proof(crate::IrProof::Requirement { ordinal }),
            );
        }
        self.entry_records = self.blocks[entry.index()].instructions.len();
        Ok(())
    }

    /// Ends the body: the records with no body site are placed at entry,
    /// the pending blocks become the function, and parameters of one
    /// definition are removed. Every path of a checked body ends in a
    /// return, a break or a give, so an open block is a builder defect.
    fn finish(mut self) -> Result<IrFunction, SemanticCompilerFailure> {
        if self.current.is_some() {
            return Err(self.failure);
        }
        let body = self.region;
        self.leave(body)?;
        self.place_remaining_records()?;
        let result = IrType::Checked(self.checked_type(self.function.result)?);
        let failure = self.failure;
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                Ok(IrBlock {
                    sources: Vec::new(),
                    parameters: block.parameters,
                    instructions: block.instructions,
                    terminator: block.terminator.ok_or(failure)?,
                    origins: block.origins,
                    parameter_roles: block.parameter_roles,
                })
            })
            .collect::<Result<Vec<_>, SemanticCompilerFailure>>()?;
        let mut function = IrFunction {
            name: self.function.name.clone(),
            phase: IrPhase::Analysis,
            analysis: self.tables,
            parameters: Vec::new(),
            readonly_reference_parameters: Vec::new(),
            whole_read_reference_parameters: Vec::new(),
            whole_write_reference_parameters: Vec::new(),
            box_keeping_reference_parameters: Vec::new(),
            unnamed_reference_parameters: Vec::new(),
            source_signature: None,
            source_calls: Vec::new(),
            lock_ledger: Vec::new(),
            result,
            values: self.values,
            blocks,
            counted_ranges: Vec::new(),
            overlaps: Vec::new(),
            sequential_calls: Vec::new(),
            synthesis: None,
            waits: false,
        };
        joins::remove_parameters_of_one_definition(&mut function);
        Ok(function)
    }

    /// Owes every postcondition at a return of `value`, then returns.
    fn return_value(&mut self, value: IrValueId, node: IrNodeId) {
        for record in self.postconditions.clone() {
            self.emit(
                node,
                IrAnalysisInstruction::Proof(crate::IrProof::Postcondition { record, value }),
            );
        }
        if let Some(block) = self.current {
            self.tables.returns.insert(block.0, node);
        }
        self.terminate(IrTerminator::Return {
            value,
            drops: Vec::new(),
        });
    }

    fn loop_frame(&self, id: CheckedLoopId) -> Result<usize, SemanticCompilerFailure> {
        self.loops
            .iter()
            .rposition(|frame| frame.id == id)
            .ok_or(self.failure)
    }
}
