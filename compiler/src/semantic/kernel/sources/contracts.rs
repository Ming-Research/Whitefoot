//! Contracts as fact sources and as goals [REL-3, REL-6, CALL-6]: a
//! function's requirements hold from its entry; a callee's requirements are
//! the goals its call owes, its postconditions facts after the call; a
//! function's postconditions are the goals each of its exits owes.
//!
//! A relation is formed once, over reads, by the relation formation of its
//! contract; an instance reads each of its reads through a binder: in the
//! function's own body, or at a call, where a parameter's entry reads name
//! the argument's values before the call, its exit reads the new versions
//! the call writes, and the result binder the call's result.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Bound as Endpoint;
use std::sync::Arc;

use super::obligations::{Formed, RecordKind};
use super::own::{OwnKey, OwnSlot};
use super::range_text::at_entry;
use super::{Claim, Context, Goal, Unsupported, Walk};
use crate::ir::IrValueId;
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrBlock, IrInstruction, IrProof};
use crate::semantic::RelationPlace;
use crate::semantic::kernel::certificate::written::{
    Lookups, NoFact, TypeInvariantName, WrittenCertificate,
};
use crate::semantic::kernel::certificate::{Step as CertificateStep, TypeInvariant};
use crate::semantic::kernel::invariant::limit::{CarriedSet, CarriedSets, Owner};
use crate::semantic::kernel::invariant::of_parameter;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    Bound, Formed as FormedRelation, Linear, Meaning, PayloadRead, RangeClause, Read, Relation,
    Root, Selection, Step as ReadStep, Subscript, Sum, Version, Written, compare, selections,
    written_whole,
};
use crate::semantic::kernel::state::facts::{
    ClauseName, ClauseRoot, ClauseRoots, Fact, Selected, relation_keys,
};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{
    Below, Evaluated, Point, ReadBase, State, StateFailure, SumOf, Types,
};
#[cfg(test)]
use crate::semantic::kernel::tallies::{self, Tally};
use crate::semantic::model::{BindingId, CheckedMeasure, FunctionId, MeasureCell, NominalId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::{DeclarationId, NodePath};

use super::derivation::Derivation;
use crate::semantic::kernel::derive::Outcome;

/// One relation of a function's contract, as its formation formed it.
#[derive(Clone, Debug)]
pub(crate) struct Contract {
    /// The node it is formed from: a requirement's expression or range
    /// clause, or a postcondition's block.
    pub(crate) node: NodePath,
    /// The number of the variant a routed postcondition selects.
    pub(crate) route: Option<u32>,
    /// The result ordinal the route restricts.
    pub(crate) ordinal: u32,
    /// Whether the function writes an ordered result list [REL-3].
    pub(crate) result_list: bool,
    /// The clause as written.
    pub(crate) spelling: String,
    /// Whether the clause is a range clause, formed or not [REL-3].
    pub(crate) range: bool,
    /// Whether it is a type's invariant inactive at a concrete instance of
    /// the type [REL-3]: it is owed nowhere and holds nowhere, and stays in the
    /// table for its ordinal among the type's invariants.
    pub(crate) inactive: bool,
    /// Whether the table is built for a judgment of its own, a binding's or a
    /// declaration's, whose function has no obligation records. A range
    /// clause's is never noted, since it has none anyway.
    pub(crate) unrecorded: bool,
    /// The relation, or why it was not formed.
    pub(crate) formed: Result<FormedRelation<Read>, String>,
    pub(crate) type_bound: Option<Box<Bound<Read>>>,
    /// Each place the relation reads in the present state, with its text as
    /// written.
    pub(crate) reads: Vec<(Read, String)>,
    /// Each name of the clause's scope that is no parameter's, result's or
    /// binding's, and what it stands for.
    pub(crate) names: Vec<(String, Meaning)>,
    /// Each subscript the relation's reads form.
    pub(crate) subscripts: Vec<Subscript>,
    /// Each payload selection the relation's reads write.
    pub(crate) payloads: Vec<PayloadRead>,
}

impl Contract {
    /// Whether the clause has an obligation record wherever it is owed.
    pub(crate) const fn recorded(&self) -> bool {
        !self.range && !self.unrecorded
    }

    /// Each selection the relation's reads write [REL-4].
    pub(crate) fn selections(&self) -> Vec<Selection<'_>> {
        selections(&self.subscripts, &self.payloads)
    }

    /// What each read owes where the relation is judged: a range clause's
    /// guards and conclusions owe nothing beside its own claim [REL-4].
    pub(crate) fn owed_selections(&self) -> Vec<Selection<'_>> {
        match &self.formed {
            Ok(FormedRelation::Plain(_)) => self.selections(),
            Ok(FormedRelation::Forall(_)) | Err(_) => Vec::new(),
        }
    }

    /// Whether the relation owes a read at an entry it holds from: any it
    /// selects, or in a range clause one in its ranges, whose guards and
    /// conclusions owe none [REL-4].
    pub(crate) fn owes_reads(&self) -> bool {
        match &self.formed {
            Ok(FormedRelation::Forall(clause)) => clause
                .endpoints
                .iter()
                .any(|endpoint| !endpoint.checks.is_empty()),
            _ => !self.selections().is_empty(),
        }
    }
}

/// Which clause of a contract, or which invariant of a body, a relation
/// is formed from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseKind {
    Requires,
    Ensures,
    HeaderInvariant,
    LocalInvariant,
}

/// A function parameter's or an interface member's contract at one actual
/// [FN-5], by its place in [`ContractTable::formals`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct FormalContractId(u32);

/// Whose contract is asked for: a declaration's own, or the formal's that a
/// call through a function parameter is judged by.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ContractOf {
    Function(FunctionId),
    Formal(FormalContractId),
}

impl From<FunctionId> for ContractOf {
    fn from(function: FunctionId) -> Self {
        Self::Function(function)
    }
}

impl From<FormalContractId> for ContractOf {
    fn from(formal: FormalContractId) -> Self {
        Self::Formal(formal)
    }
}

impl IrAnalysisCall {
    /// Whose contract the call is judged by [FN-5]: the formal's at a call
    /// through one, and else the callee's. `None` where no table was to hold
    /// the formal's.
    pub(crate) fn judged_by(&self) -> Option<ContractOf> {
        match &self.formal_contract {
            None => Some(self.callee.into()),
            Some(contract) => contract.formal.map(ContractOf::Formal),
        }
    }
}

/// The clauses of one declaration, taken out of the table under the id its
/// formation kept them by.
#[derive(Clone, Debug, Default)]
pub(crate) struct DeclaredContract {
    pub(crate) requires: Vec<Contract>,
    pub(crate) ensures: Vec<Contract>,
}

/// Every function's formed requirements, postconditions and loop header and
/// local invariants, and every type's declared invariants, each in source
/// order, with the certificate written after each local invariant and each
/// type invariant's name: one table per checked unit, which the relation
/// formation fills as it forms each relation, before any body's sources read
/// it.
#[derive(Clone, Debug, Default)]
pub(crate) struct ContractTable {
    requires: HashMap<FunctionId, Vec<Contract>>,
    ensures: HashMap<FunctionId, Vec<Contract>>,
    /// Each formal's contract at each of its actuals, by [`FormalContractId`].
    formals: Vec<DeclaredContract>,
    headers: HashMap<FunctionId, Vec<Contract>>,
    locals: HashMap<FunctionId, Vec<Contract>>,
    /// The node of each clause and invariant inactive at the function's
    /// concrete instance [REL-3], which none of the lists above holds.
    inactive: HashMap<FunctionId, Vec<NodePath>>,
    /// Each type's declared invariants, formed over their binder
    /// `Parameter(0)` [REL-3].
    invariants: HashMap<NominalId, Vec<Contract>>,
    /// Each declared invariant's node, with one type that declares it: every
    /// instance of a declaration has the declaration's invariants in one
    /// order, so any of them gives an invariant's ordinal.
    declaring: BTreeMap<NodePath, NominalId>,
    /// Each type's carried set [INV-2], formed from `invariants`.
    carried: CarriedSets,
    /// Each local invariant's certificate as written [PRF-1], by function.
    certificates: HashMap<FunctionId, Vec<WrittenCertificate>>,
    /// Each type invariant's name, by the struct that declares it [PRF-2].
    invariant_names: Vec<TypeInvariantName>,
    /// Whether the requirements here are the invariants of a type, over the
    /// one parameter of a function ([`Self::invariants_as_requirements`]).
    of_type: bool,
    /// Whether what the requirements here read is judged where they are
    /// declared and not in the body this table is for ([`Self::of_binding`]).
    entry_reads_elsewhere: bool,
}

impl ContractTable {
    /// Adds the relation the formation formed for one clause or invariant
    /// of `function`, unless it has one already: the first formation of a
    /// relation is kept, each function's in source order.
    pub(crate) fn add(&mut self, function: FunctionId, clause: ClauseKind, contract: Contract) {
        let contracts = match clause {
            ClauseKind::Requires => self.requires.entry(function).or_default(),
            ClauseKind::Ensures => self.ensures.entry(function).or_default(),
            ClauseKind::HeaderInvariant => self.headers.entry(function).or_default(),
            ClauseKind::LocalInvariant => self.locals.entry(function).or_default(),
        };
        keep(contracts, contract);
    }

    /// The contract of the declaration `from`, taken out of the table, for a
    /// declaration whose id is no function's of the unit.
    pub(crate) fn take_declaration(&mut self, from: FunctionId) -> DeclaredContract {
        self.inactive.remove(&from);
        DeclaredContract {
            requires: self.requires.remove(&from).unwrap_or_default(),
            ensures: self.ensures.remove(&from).unwrap_or_default(),
        }
    }

    /// A copy of the contract of `of`.
    pub(crate) fn declared(&self, of: impl Into<ContractOf>) -> DeclaredContract {
        let of = of.into();
        DeclaredContract {
            requires: self.requirements(of).to_vec(),
            ensures: self.postconditions(of).to_vec(),
        }
    }

    /// Keeps a formal's contract at one actual.
    pub(crate) fn add_formal(&mut self, contract: DeclaredContract) -> Option<FormalContractId> {
        let id = u32::try_from(self.formals.len()).ok()?;
        self.formals.push(contract);
        Some(FormalContractId(id))
    }

    /// A table that holds the contracts of `declarations` alone.
    pub(crate) fn of_declarations(
        declarations: impl IntoIterator<Item = (FunctionId, DeclaredContract)>,
    ) -> Self {
        let mut table = Self::default();
        for (function, contract) in declarations {
            table.requires.insert(function, contract.requires);
            table.ensures.insert(function, contract.ensures);
        }
        table
    }

    /// The table of the body that judges a binding, whose requirements are
    /// written at the formal's and the supplied function's declarations: each
    /// owes what its own requirements read [REL-3, REL-4].
    pub(crate) fn of_binding(
        declarations: impl IntoIterator<Item = (FunctionId, DeclaredContract)>,
    ) -> Self {
        Self {
            entry_reads_elsewhere: true,
            ..Self::of_declarations(declarations)
        }
    }

    /// Whether the entry of a function owes what its requirements here read.
    pub(crate) const fn owes_entry_reads(&self) -> bool {
        !self.entry_reads_elsewhere
    }

    /// The clauses of this table beside the invariants the types of `unit`
    /// declare.
    pub(crate) fn beside_invariants_of(self, unit: &Self) -> Self {
        Self {
            invariants: unit.invariants.clone(),
            declaring: unit.declaring.clone(),
            invariant_names: unit.invariant_names.clone(),
            ..self
        }
    }

    /// The active invariants `nominal` declares as the requirements of `to`, a
    /// function whose one parameter is their binder, where one of them owes a
    /// read [REL-3, REL-4]; `None` where none does. The table holds no type's
    /// invariants, so the parameter carries none: only the earlier ones of the
    /// type hold where one is judged.
    pub(crate) fn invariants_as_requirements(
        &self,
        nominal: NominalId,
        to: FunctionId,
    ) -> Option<Self> {
        let invariants = self
            .invariants(nominal)
            .iter()
            .filter(|invariant| !invariant.inactive);
        let mut requires = invariants.cloned().map(of_parameter).collect::<Vec<_>>();
        if !requires.iter().any(Contract::owes_reads) {
            return None;
        }
        for contract in &mut requires {
            contract.unrecorded = !contract.range;
        }
        Some(Self {
            requires: HashMap::from([(to, requires)]),
            of_type: true,
            ..Self::default()
        })
    }

    /// The place the relations kept as requirements are written in.
    pub(crate) const fn entry_place(&self) -> RelationPlace {
        if self.of_type {
            RelationPlace::TypeInvariant
        } else {
            RelationPlace::Requirement
        }
    }

    /// The name and the declaring struct of the type invariant whose relation
    /// is formed at `node`.
    pub(crate) fn declared_name(&self, node: &NodePath) -> Option<&TypeInvariantName> {
        self.invariant_names
            .iter()
            .find(|named| node.components().starts_with(named.node.components()))
    }

    /// Notes every requirement of `function` as one with no obligation
    /// record, in a table built for a judgment of its own.
    pub(crate) fn unrecord_requirements(&mut self, function: FunctionId) {
        for contract in self.requires.get_mut(&function).into_iter().flatten() {
            contract.unrecorded = !contract.range;
        }
    }

    /// Notes that the clause or invariant of `function` at `node` states
    /// nothing at this instance [REL-3]: it is owed nowhere and holds nowhere.
    pub(crate) fn add_inactive(&mut self, function: FunctionId, node: NodePath) {
        let inactive = self.inactive.entry(function).or_default();
        if !inactive.contains(&node) {
            inactive.push(node);
        }
    }

    /// Adds an invariant the type `nominal` declares, formed over its binder
    /// `Parameter(0)`, unless it has one already.
    pub(crate) fn add_invariant(&mut self, nominal: NominalId, contract: Contract) {
        self.carried.clear();
        self.declaring
            .entry(contract.node.clone())
            .or_insert(nominal);
        keep(self.invariants.entry(nominal).or_default(), contract);
    }

    /// The invariants `owner` carries, or its refusal [INV-2].
    pub(crate) fn carried(&self, owner: impl Into<Owner>, types: Types<'_>) -> Arc<CarriedSet> {
        self.carried.of(owner.into(), types, self)
    }

    /// The ordinal, among its type's invariants, of the one declared at
    /// `clause` or formed at a node below it.
    pub(crate) fn invariant_ordinal(&self, clause: &NodePath) -> Option<u32> {
        let (node, nominal) = self
            .declaring
            .range::<NodePath, _>((Endpoint::Included(clause), Endpoint::Unbounded))
            .next()
            .filter(|(node, _)| node.components().starts_with(clause.components()))?;
        let ordinal = self
            .invariants(*nominal)
            .iter()
            .position(|contract| contract.node == *node)?;
        u32::try_from(ordinal).ok()
    }

    /// Keeps the certificate written after a local invariant of `function`,
    /// unless one is kept for that invariant already.
    pub(crate) fn add_certificate(
        &mut self,
        function: FunctionId,
        certificate: WrittenCertificate,
    ) {
        let certificates = self.certificates.entry(function).or_default();
        if !certificates
            .iter()
            .any(|kept| kept.invariant == certificate.invariant)
        {
            certificates.push(certificate);
        }
    }

    /// Keeps a type invariant's name, unless it is kept already.
    pub(crate) fn add_invariant_name(&mut self, name: TypeInvariantName) {
        if !self
            .invariant_names
            .iter()
            .any(|kept| kept.declaration == name.declaration && kept.name == name.name)
        {
            self.invariant_names.push(name);
        }
    }

    /// The certificate written after the local invariant of `function` at
    /// `invariant`, its statement.
    pub(crate) fn certificate(
        &self,
        function: FunctionId,
        invariant: &NodePath,
    ) -> Option<&WrittenCertificate> {
        self.certificates
            .get(&function)?
            .iter()
            .find(|certificate| certificate.invariant == *invariant)
    }

    /// The steps of `certificate`, written in `function`, with what each
    /// named step's lookups find in this table [PRF-2].
    pub(crate) fn steps(
        &self,
        function: FunctionId,
        certificate: &WrittenCertificate,
    ) -> Vec<CertificateStep> {
        certificate.steps(&TableLookups {
            table: self,
            function,
        })
    }

    /// The invariant named `name` that the struct `declaration` declares,
    /// formed over its binder as the parameter 0, or why it is not formed;
    /// `None` where it declares none of that name [PRF-2].
    pub(crate) fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        let named = self.invariant_name(name, declaration)?;
        // [FN-2] Use the invariant substituted for the first value's type.
        Some(
            self.invariants(nominal)
                .iter()
                .find(|contract| contract.node == named.node)
                .ok_or_else(|| "the formation formed no invariant for the name".to_owned())
                .and_then(|contract| {
                    contract.formed.clone().map(|formed| TypeInvariant {
                        formed: Box::new(formed),
                        bound: contract.type_bound.clone(),
                    })
                }),
        )
    }

    fn invariant_name(&self, name: &str, declaration: DeclarationId) -> Option<&TypeInvariantName> {
        self.invariant_names
            .iter()
            .find(|named| named.declaration == declaration && named.name == name)
    }

    /// The invariants the type `nominal` declares, in declaration order, one
    /// inactive at this instance included.
    pub(crate) fn invariants(&self, nominal: NominalId) -> &[Contract] {
        self.invariants.get(&nominal).map_or(&[], Vec::as_slice)
    }

    /// The loop header invariant of `function` formed at `site`, or at a
    /// node at or below it, or at the node above it.
    pub(crate) fn header_invariant(
        &self,
        function: FunctionId,
        site: &NodePath,
    ) -> Option<&Contract> {
        at_site(self.headers.get(&function)?, site)
    }

    /// The local invariant of `function` formed at `site`, as
    /// [`Self::header_invariant`] finds one.
    pub(crate) fn local_invariant(
        &self,
        function: FunctionId,
        site: &NodePath,
    ) -> Option<&Contract> {
        at_site(self.locals.get(&function)?, site)
    }

    /// The requirements of `of`, in source order.
    pub(crate) fn requirements(&self, of: impl Into<ContractOf>) -> &[Contract] {
        match of.into() {
            ContractOf::Function(function) => {
                self.requires.get(&function).map_or(&[], Vec::as_slice)
            }
            ContractOf::Formal(formal) => self
                .formals
                .get(formal.0 as usize)
                .map_or(&[], |formal| formal.requires.as_slice()),
        }
    }

    /// The postconditions of `of`, in source order.
    pub(crate) fn postconditions(&self, of: impl Into<ContractOf>) -> &[Contract] {
        match of.into() {
            ContractOf::Function(function) => {
                self.ensures.get(&function).map_or(&[], Vec::as_slice)
            }
            ContractOf::Formal(formal) => self
                .formals
                .get(formal.0 as usize)
                .map_or(&[], |formal| formal.ensures.as_slice()),
        }
    }

    /// The text of what the table holds of `function` for the judgment of
    /// its own body, for the key of what that judgment gave [MOD-8].
    pub(crate) fn body_text(&self, function: FunctionId) -> String {
        let Self {
            requires,
            ensures,
            headers,
            locals,
            inactive,
            certificates,
            of_type,
            entry_reads_elsewhere,
            // Another entry of the table, whose text is asked for where the
            // body's own names it.
            formals: _,
            invariants: _,
            invariant_names: _,
            // Formed from the types' invariants.
            declaring: _,
            carried: _,
        } = self;
        written_whole(&(
            [requires, ensures, headers, locals].map(|clauses| clauses.get(&function)),
            inactive.get(&function),
            certificates.get(&function),
            of_type,
            entry_reads_elsewhere,
        ))
    }

    /// The text of what a call of `of` reads of its contract.
    pub(crate) fn declared_text(&self, of: impl Into<ContractOf>) -> String {
        let of = of.into();
        let inactive = match of {
            ContractOf::Function(function) => self.inactive.get(&function),
            ContractOf::Formal(_) => None,
        };
        written_whole(&(self.requirements(of), self.postconditions(of), inactive))
    }

    /// The formal's contract numbered `index`, where the table holds it.
    pub(crate) fn formal(&self, index: usize) -> Option<FormalContractId> {
        self.formals.get(index)?;
        u32::try_from(index).ok().map(FormalContractId)
    }

    /// The text of the invariants the type `nominal` declares.
    pub(crate) fn invariants_text(&self, nominal: NominalId) -> String {
        written_whole(&self.invariants(nominal))
    }

    /// The text of the invariant names the struct `declaration` declares.
    pub(crate) fn invariant_names_text(&self, declaration: DeclarationId) -> String {
        let named = |name: &&TypeInvariantName| name.declaration == declaration;
        written_whole(
            &self
                .invariant_names
                .iter()
                .filter(named)
                .collect::<Vec<_>>(),
        )
    }

    /// The requirement of `of` its `requires` clause `clause` writes.
    pub(crate) fn requirement(
        &self,
        of: impl Into<ContractOf>,
        clause: &NodePath,
    ) -> Option<&Contract> {
        self.requirements(of)
            .iter()
            .find(|contract| contract.node.components().starts_with(clause.components()))
    }

    /// The postcondition of `function` whose block is `block`.
    pub(crate) fn postcondition(
        &self,
        function: FunctionId,
        block: &NodePath,
    ) -> Option<&Contract> {
        self.postconditions(function)
            .iter()
            .find(|contract| contract.node == *block)
    }
}

/// A certificate's lookups in the contract table of the unit, for a step
/// written in `function`.
struct TableLookups<'t> {
    table: &'t ContractTable,
    function: FunctionId,
}

impl Lookups for TableLookups<'_> {
    fn range_fact(&self, node: &NodePath) -> Result<FormedRelation<Read>, NoFact> {
        if self
            .table
            .inactive
            .get(&self.function)
            .is_some_and(|nodes| nodes.contains(node))
        {
            return Err(NoFact::Refused);
        }
        self.table
            .requirements(self.function)
            .iter()
            .chain(self.table.headers.get(&self.function).into_iter().flatten())
            .find(|contract| contract.node == *node)
            .and_then(|contract| contract.formed.clone().ok())
            .ok_or(NoFact::Unformed)
    }

    fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        self.table.type_invariant(name, declaration, nominal)
    }

    fn inactive_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> bool {
        self.table
            .invariant_name(name, declaration)
            .is_some_and(|named| {
                let invariants = self.table.invariants(nominal);
                invariants
                    .iter()
                    .any(|contract| contract.inactive && contract.node == named.node)
            })
    }
}

/// Inserts `contract` in source order, unless a relation formed at its node
/// is kept already.
fn keep(contracts: &mut Vec<Contract>, contract: Contract) {
    if contracts.iter().any(|kept| kept.node == contract.node) {
        return;
    }
    let at = contracts.partition_point(|kept| kept.node.components() <= contract.node.components());
    contracts.insert(at, contract);
}

/// The invariant formed at `site`, or else at a node below it, or else at the
/// node above it: an invariant's record names its relation's node, which a
/// range invariant forms at its range clause below.
fn at_site<'c>(contracts: &'c [Contract], site: &NodePath) -> Option<&'c Contract> {
    contracts
        .iter()
        .find(|contract| contract.node == *site)
        .or_else(|| {
            contracts
                .iter()
                .find(|contract| contract.node.components().starts_with(site.components()))
        })
        .or_else(|| {
            contracts
                .iter()
                .find(|contract| site.components().starts_with(contract.node.components()))
        })
}

/// What a contract's result reads name: the value a function returns or a
/// call gives, and a result list's result at each ordinal [REL-3].
#[derive(Clone, Copy)]
pub(crate) struct Results {
    pub(crate) value: ValueId,
    pub(crate) list: bool,
}

impl Results {
    /// The results `contract` reads, of `value`.
    pub(crate) fn of(contract: &Contract, value: ValueId) -> Self {
        Self {
            value,
            list: contract.result_list,
        }
    }

    /// The result at `ordinal`; none past a single result.
    pub(crate) fn result(
        &self,
        state: &mut State<'_>,
        ordinal: u32,
    ) -> Result<Option<ValueId>, StateFailure> {
        if self.list {
            return state.sub(self.value, vec![Step::Field(ordinal)]).map(Some);
        }
        Ok((ordinal == 0).then_some(self.value))
    }

    /// The payload field `field` of the variant `variant` of the result at
    /// `ordinal`, which a route binds.
    fn routed(
        &self,
        state: &mut State<'_>,
        ordinal: u32,
        variant: u32,
        field: u32,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(result) = self.result(state, ordinal)? else {
            return Ok(None);
        };
        state
            .sub(result, vec![Step::Payload { variant, field }])
            .map(Some)
    }
}

/// Where a contract's reads are read.
#[derive(Clone, Copy)]
pub(crate) enum Binder<'a> {
    /// In the function's own body at `at`: entry reads at entry, other reads
    /// at `at`, and result reads of `results`.
    Body { at: Point, results: Option<Results> },
    /// [STATE-5] The next iteration sees b + 1 even before the shared update.
    Next {
        at: Point,
        binder: BindingId,
        value: ValueId,
    },
    /// At a call: a parameter's entry reads before the call, its exit reads
    /// after it, and result reads of `results` [CALL-6].
    Call {
        call: &'a IrAnalysisCall,
        before: Point,
        after: Point,
        results: Option<Results>,
    },
}

impl Binder<'_> {
    const fn results(&self) -> Option<Results> {
        match self {
            Self::Next { .. } => None,
            Self::Body { results, .. } | Self::Call { results, .. } => *results,
        }
    }

    /// The point the binder's reads that name no root of its own are read
    /// at: the body's point, or the state before the call.
    pub(crate) const fn at(&self) -> Point {
        match self {
            Self::Body { at, .. } | Self::Next { at, .. } => *at,
            Self::Call { before, .. } => *before,
        }
    }

    /// The value `read` names under the binder.
    pub(crate) fn resolve(
        &self,
        state: &mut State<'_>,
        read: &Read,
    ) -> Result<Option<ValueId>, StateFailure> {
        self.resolve_in(state, read, &mut Evaluated::new())
    }

    /// [`Self::resolve`], within the resolution that has `evaluated`.
    pub(super) fn resolve_in(
        &self,
        state: &mut State<'_>,
        read: &Read,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        match (&read.root, self) {
            (Root::Local(id), Self::Next { binder, value, .. }) if id == binder => Ok(Some(*value)),
            // A subscript below an exit's read may name a result, which the
            // state has no root for.
            (
                Root::Parameter(_) | Root::Local(_),
                Self::Next { at, .. }
                | Self::Body {
                    at,
                    results: Some(_),
                },
            ) => {
                let Some(subscripts) = self.subscripts(state, read, evaluated)? else {
                    return Ok(None);
                };
                state.read_binding(*at, read, &subscripts)
            }
            (Root::Parameter(_) | Root::Local(_), Self::Body { at, .. }) => {
                state.value_in(*at, read, evaluated)
            }
            (
                Root::Parameter(position),
                Self::Call {
                    call,
                    before,
                    after,
                    ..
                },
            ) => {
                let Some(subscripts) = self.subscripts(state, read, evaluated)? else {
                    return Ok(None);
                };
                let position = *position as usize;
                let Some(argument) = call.arguments.get(position) else {
                    return Ok(None);
                };
                if argument.reference.is_some() {
                    // A run reference's `len` is the argument's own, before
                    // and after the call alike [REF-4].
                    if let [ReadStep::Referent, ReadStep::Measure(measure)] = read.steps.as_slice()
                        && let Some(measure) = state.reference_measure(argument.value, *measure)?
                    {
                        return Ok(Some(measure));
                    }
                    let steps = match read.steps.first() {
                        Some(ReadStep::Referent) => &read.steps[1..],
                        _ => read.steps.as_slice(),
                    };
                    let at = if read.version == Version::Exit {
                        *after
                    } else {
                        *before
                    };
                    state.read_argument((call, position), at, steps, &subscripts)
                } else {
                    let value = state.class(argument.value)?;
                    state.read_from(ReadBase::Value(value), &read.steps, &subscripts)
                }
            }
            // [MSR-6] the symbolic instance reads a const generic as one
            // symbolic constant, the value its body's reads are too.
            (Root::ConstGeneric(declaration, ty), _) => {
                state.const_generic(*declaration, *ty).map(Some)
            }
            (Root::DerivedConst(id, ty), _) => state.derived_const(*id, *ty).map(Some),
            (Root::Float { ty, bits }, _) => state.float_constant(*ty, *bits),
            (Root::Result(_) | Root::Routed { .. }, _) => {
                let Some(results) = self.results() else {
                    return Ok(None);
                };
                let datum = match &read.root {
                    Root::Routed {
                        ordinal,
                        variant,
                        field,
                    } => results.routed(state, *ordinal, *variant, *field)?,
                    Root::Result(ordinal) => results.result(state, *ordinal)?,
                    _ => None,
                };
                let (Some(datum), Some(subscripts)) =
                    (datum, self.subscripts(state, read, evaluated)?)
                else {
                    return Ok(None);
                };
                state.read_from(ReadBase::Value(datum), &read.steps, &subscripts)
            }
            (Root::Apply(application), _) => {
                let key = (application.address(), Below::Binder);
                let applied = match evaluated.get(&key) {
                    Some(value) => *value,
                    None => {
                        let mut operands = Vec::with_capacity(application.operands.len());
                        for (position, operand) in application.operands.iter().enumerate() {
                            let of = super::operations::operand_of(&application.row, position);
                            let Some(value) = self.linear(state, operand, of, evaluated)? else {
                                return Ok(None);
                            };
                            operands.push(value);
                        }
                        let applied =
                            super::operations::application(state, &application.row, operands)?;
                        evaluated.insert(key, applied);
                        applied
                    }
                };
                let Some(applied) = applied else {
                    return Ok(None);
                };
                let Some(subscripts) = self.subscripts(state, read, evaluated)? else {
                    return Ok(None);
                };
                state.read_from(ReadBase::Value(applied), &read.steps, &subscripts)
            }
            // [CONST-2] a named const's own integers are formed as constants;
            // every other read of it is one of the version it holds.
            (Root::Const(declaration), _) => {
                let Some(subscripts) = self.subscripts(state, read, evaluated)? else {
                    return Ok(None);
                };
                let version = state.declared_constant(*declaration)?;
                state.read_from(ReadBase::Value(version), &read.steps, &subscripts)
            }
            _ => Ok(None),
        }
    }

    /// The point `read` is read at: a call's exit and result reads after it.
    fn read_at(&self, read: &Read) -> Point {
        match self {
            Self::Call { after, .. }
                if read.version == Version::Exit
                    || matches!(read.root, Root::Result(_) | Root::Routed { .. }) =>
            {
                *after
            }
            _ => self.at(),
        }
    }

    /// [STATE-2] adds what a measure's cell states at each measure among
    /// `reads`, read under the binder. A read below a payload, a route's
    /// field among them, states its bound where the variant is held.
    pub(crate) fn state_measures(
        &self,
        state: &mut State<'_>,
        reads: Vec<Read>,
    ) -> Result<(), StateFailure> {
        let mut evaluated = Evaluated::new();
        super::measures::relation_reads(
            state,
            &reads,
            |read| self.read_at(read),
            |state, read| self.resolve_in(state, read, &mut evaluated),
        )
    }

    /// The value of each subscript of `read`, in order.
    fn subscripts(
        &self,
        state: &mut State<'_>,
        read: &Read,
        evaluated: &mut Evaluated,
    ) -> Result<Option<Vec<ValueId>>, StateFailure> {
        let mut subscripts = Vec::new();
        for step in &read.steps {
            if let ReadStep::Index(offset) = step {
                let key = (offset.address(), Below::Binder);
                let value = match evaluated.get(&key) {
                    Some(value) => *value,
                    None => {
                        let value = self.linear(state, offset, SumOf::Subscript, evaluated)?;
                        evaluated.insert(key, value);
                        value
                    }
                };
                let Some(value) = value else {
                    return Ok(None);
                };
                subscripts.push(value);
            }
        }
        Ok(Some(subscripts))
    }

    /// What an affine sum of reads is under the binder, as
    /// [`State::sum_of`] gives one.
    fn linear(
        &self,
        state: &mut State<'_>,
        linear: &Linear<Read>,
        of: SumOf,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(linear.terms.len());
        for (read, coefficient) in &linear.terms {
            #[cfg(test)]
            tallies::add(Tally::Term);
            let Some(value) = self.resolve_in(state, read, evaluated)? else {
                return Ok(None);
            };
            terms.push((value, coefficient.clone()));
        }
        state.sum_of(&terms, &linear.constant, of)
    }

    /// The relation over the values its reads name under the binder.
    pub(crate) fn instance(
        &self,
        state: &mut State<'_>,
        relation: &Relation<Read>,
    ) -> Result<Result<Relation<ValueId>, Unsupported>, StateFailure> {
        self.state_measures(state, relation_measures(relation))?;
        let mut keys = Vec::new();
        relation_keys(relation, &mut keys);
        let mut values: HashMap<Read, ValueId> = HashMap::new();
        for key in keys {
            if values.contains_key(&key) {
                continue;
            }
            match self.resolve(state, &key)? {
                Some(value) => {
                    values.insert(key, value);
                }
                None => return Ok(Err(Unsupported::NoValue(format!("{key:?}")))),
            }
        }
        Ok(Ok(relation.map_keys(&mut |read| Linear::term(values[read]))))
    }
}

/// The requirement with a record that `instruction` says holds from there: a
/// type's invariants give none, as the invariants' block forms theirs.
pub(crate) fn recorded_requirement<'c>(
    context: &Context<'c>,
    instruction: &IrInstruction,
) -> Option<&'c Contract> {
    let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Requirement { ordinal })) =
        instruction
    else {
        return None;
    };
    let requirement = context.function.requirements.get(*ordinal as usize)?;
    if requirement.subject.is_some() {
        return None;
    }
    context
        .contracts
        .requirement(context.function.id, &requirement.clause)
}

/// Judges what the requirement `contract` reads at `at`, where those before it
/// hold [REL-3, REL-4], unless its own declaration owes it
/// ([`ContractTable::owes_entry_reads`]).
fn entry_reads(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    at: Point,
    contract: &Contract,
) -> Result<(), StateFailure> {
    if !walk.context.contracts.owes_entry_reads() {
        return Ok(());
    }
    let place = walk.context.contracts.entry_place();
    let binder = Binder::Body { at, results: None };
    for (read, selection) in contract.owed_selections().into_iter().enumerate() {
        let formed = selection_goal(walk, state, &binder, place, contract, selection, &[])?;
        walk.own_bound(
            state,
            derivation,
            OwnKey::read(at, &contract.node, read),
            formed,
        )?;
    }
    Ok(())
}

/// [REL-3] the function's requirement `ordinal` holds from its entry, once
/// what it reads is judged.
pub(crate) fn entry_requirement(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    ordinal: u32,
) -> Result<(), StateFailure> {
    let function = walk.context.function;
    let Some(requirement) = function.requirements.get(ordinal as usize) else {
        return Err(StateFailure(format!(
            "requirement {ordinal} is not the function's"
        )));
    };
    if requirement.subject.is_some() {
        // A type invariant's requirement: the invariants' block forms it.
        return Ok(());
    }
    let Some(contract) = walk
        .context
        .contracts
        .requirement(function.id, &requirement.clause)
    else {
        walk.unformed(Unsupported::NoContract, Some(&requirement.clause));
        return Ok(());
    };
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    entry_reads(walk, state, derivation, point, contract)?;
    match &contract.formed {
        Err(why) => walk.unformed(Unsupported::Unformed(why.clone()), Some(&contract.node)),
        Ok(FormedRelation::Plain(relation)) => {
            match (Binder::Body {
                at: point,
                results: None,
            })
            .instance(state, relation)?
            {
                Ok(relation) => state.add(after, Fact::Relation(relation)),
                Err(unsupported) => walk.unformed(unsupported, Some(&contract.node)),
            }
        }
        // A range clause has no record, and [`unrecorded_requirement`] adds
        // it.
        Ok(FormedRelation::Forall(_)) => {}
    }
    Ok(())
}

/// Each requirement of the function with no record, with the index in the
/// entry block `block` from which it holds [REL-3]: after the last recorded
/// requirement written before it, and no earlier than the parameters'
/// contents. In source order, so no index is below an earlier one.
pub(crate) fn unrecorded_requirements<'c>(
    context: &Context<'c>,
    state: &State<'_>,
    block: &IrBlock,
) -> Vec<(usize, &'c Contract)> {
    let function = context.function;
    let entered = super::payloads::entry_point(state).map_or(0, |entry| entry.index);
    let earlier = |instruction: &IrInstruction, contract: &Contract| match instruction {
        IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Requirement { ordinal })) => {
            function
                .requirements
                .get(*ordinal as usize)
                .is_some_and(|requirement| {
                    requirement.subject.is_none()
                        && requirement.clause.components() < contract.node.components()
                })
        }
        _ => false,
    };
    let contracts = context.contracts;
    contracts
        .requirements(function.id)
        .iter()
        .filter(|contract| !contract.recorded())
        .map(|contract| {
            let after = block
                .instructions
                .iter()
                .rposition(|instruction| earlier(instruction, contract))
                .map_or(0, |last| last + 1);
            (after.max(entered), contract)
        })
        .collect()
}

/// [REL-3] the function's requirement `contract`, which has no record, holds
/// from `at`, the point [`unrecorded_requirements`] gives it.
///
/// Before that, each read in a range clause's ranges, and each subscript a
/// moved requirement reads, is owed defined there, where the requirements
/// written before it hold [REL-3, REL-4], unless its own declaration owes it
/// ([`ContractTable::owes_entry_reads`]).
pub(crate) fn unrecorded_requirement(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    at: Point,
    contract: &Contract,
) -> Result<(), StateFailure> {
    let place = walk.context.contracts.entry_place();
    if place == RelationPlace::TypeInvariant {
        // Each invariant names the one value by a binder of its own.
        walk.spelled.clear();
        walk.named.clear();
    }
    let reads_owed = walk.context.contracts.owes_entry_reads();
    let fact = match &contract.formed {
        Err(why) => {
            walk.unformed(Unsupported::Unformed(why.clone()), Some(&contract.node));
            return Ok(());
        }
        Ok(FormedRelation::Forall(clause)) => {
            Binder::Body { at, results: None }.state_measures(state, clause_measures(clause))?;
            if reads_owed
                && clause
                    .endpoints
                    .iter()
                    .any(|endpoint| !endpoint.checks.is_empty())
            {
                let formed = Formed {
                    kind: RecordKind::RangeEndpoints,
                    goal: Goal {
                        claim: Claim::Clause {
                            clause: clause.ranges_alone(),
                            at,
                            roots: Vec::new(),
                        },
                        assuming: Vec::new(),
                    },
                    guarded: None,
                    site: Some(contract.node.clone()),
                    clause: Some(contract.spelling.clone()),
                    relation: Some(contract.node.clone()),
                    stated: None,
                };
                walk.judge_own(
                    state,
                    derivation,
                    OwnKey::clause(at, &contract.node),
                    formed,
                )?;
            }
            Fact::Clause {
                name: ClauseName::Lexical(contract.node.clone()),
                clause: clause.clone(),
                at,
                roots: Vec::new(),
            }
        }
        Ok(FormedRelation::Plain(relation)) => {
            entry_reads(walk, state, derivation, at, contract)?;
            match (Binder::Body { at, results: None }).instance(state, relation)? {
                Ok(relation) => Fact::Relation(relation),
                Err(unsupported) => {
                    walk.unformed(unsupported, Some(&contract.node));
                    return Ok(());
                }
            }
        }
    };
    state.add(at, fact);
    Ok(())
}

/// The first call after `point` whose arguments are all defined before it.
pub(crate) fn next_call<'f>(
    state: &State<'f>,
    point: Point,
) -> Option<(usize, IrValueId, &'f IrAnalysisCall)> {
    let form = state.form();
    let ir = form.blocks.get(point.block.index())?;
    ir.instructions
        .iter()
        .enumerate()
        .skip(point.index + 1)
        .find_map(|(index, instruction)| match instruction {
            IrInstruction::Analysis(
                IrAnalysisInstruction::Call { result, call }
                | IrAnalysisInstruction::ContextStart {
                    start: result,
                    call,
                    ..
                },
            ) if call
                .arguments
                .iter()
                .all(|argument| state.defined_before(argument.value, point)) =>
            {
                Some((index, *result, call.as_ref()))
            }
            _ => None,
        })
}

/// [REL-3] the goal of a call's requirement record: the callee's
/// requirement over the arguments' values before the call.
pub(crate) fn requirement_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let ObligationSubject::CallRequirement {
        requires_clause, ..
    } = &record.subject
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some((index, _, call)) = next_call(state, point) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some(contract) = call
        .judged_by()
        .and_then(|of| walk.context.contracts.requirement(of, requires_clause))
    else {
        return Ok(Err(Unsupported::NoContract));
    };
    let binder = Binder::Call {
        call,
        before: point,
        after: Point {
            block: point.block,
            index: index + 1,
        },
        results: None,
    };
    let formed = call_requirement(state, &binder, contract, Some(record.site.clone()))?;
    Ok(formed.map(|formed| Formed {
        guarded: Some((point.block.index(), index)),
        ..formed
    }))
}

/// The goal one requirement of a callee poses at a call. What it reads the
/// callee's own entry owes, after its earlier requirements [REL-3, REL-4].
fn call_requirement(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    contract: &Contract,
    site: Option<NodePath>,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let relation = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Forall(clause)) => {
            let roots = match clause_roots(state, binder, clause)? {
                Ok(roots) => roots,
                Err(unsupported) => return Ok(Err(unsupported)),
            };
            return Ok(Ok(Formed {
                kind: RecordKind::CallRequirement,
                goal: Goal {
                    claim: Claim::Clause {
                        clause: clause.clone(),
                        at: binder.at(),
                        roots,
                    },
                    assuming: Vec::new(),
                },
                guarded: None,
                site,
                clause: Some(contract.spelling.clone()),
                relation: Some(contract.node.clone()),
                stated: None,
            }));
        }
        Ok(FormedRelation::Plain(relation)) => relation,
    };
    let goal = match binder.instance(state, relation)? {
        Ok(goal) => goal,
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    Ok(Ok(Formed {
        kind: RecordKind::CallRequirement,
        goal: Goal::relation(goal),
        guarded: None,
        site,
        clause: Some(contract.spelling.clone()),
        relation: None,
        stated: None,
    }))
}

/// [REL-3, REL-4, REL-6] the goal of the bounds of `subscript`, which the
/// function's relation `contract` in `place` reads under `binder`, where the
/// facts `assuming` hold too.
pub(crate) fn relation_bounds(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    binder: &Binder<'_>,
    place: RelationPlace,
    contract: &Contract,
    subscript: &Subscript,
    assuming: &[Fact],
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let goal = match subscript_bound(binder, state, subscript)? {
        Ok(Some(goal)) => goal,
        Ok(None) => return Ok(Err(Unsupported::NoInstruction)),
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    let point = binder.at();
    let measured = length_read(subscript);
    if let Some(length) = (Binder::Body {
        at: point,
        results: None,
    })
    .resolve(state, &measured)?
    {
        // A requirement writes the same text where the entry names the same
        // length by it.
        if let Some(entry) = super::payloads::entry_point(state)
            .filter(|_| super::payloads::named_at_entry(walk, &measured))
            && (Binder::Body {
                at: entry,
                results: None,
            })
            .resolve(state, &measured)?
                == Some(length)
        {
            walk.spelled
                .entry((length, entry))
                .or_insert_with(|| at_entry(&length_text(subscript)));
        }
        walk.spelled
            .entry((length, point))
            .or_insert_with(|| length_text(subscript));
    }
    super::payloads::name_reads(walk, state, point, &contract.reads)?;
    // The clause's own text names a parameter's entry value the body has
    // replaced, which no name of the body does at an exit.
    if let ([(read, coefficient)], true) = (
        subscript.offset.terms.as_slice(),
        subscript.offset.constant == Num::ZERO,
    ) && *coefficient == Num::ONE
        && read.version == Version::Entry
        && let Some(offset) = binder.resolve(state, read)?
    {
        let present = Read {
            version: Version::AtPoint,
            ..read.clone()
        };
        if binder.resolve(state, &present)? != Some(offset) {
            walk.spelled
                .entry((offset, point))
                .or_insert_with(|| subscript.offset_text.clone());
        }
    }
    Ok(Ok(Formed {
        kind: RecordKind::RelationBounds(place),
        goal: Goal {
            assuming: assuming.to_vec(),
            ..Goal::relation(goal)
        },
        guarded: None,
        site: Some(subscript.node.clone()),
        clause: Some(contract.spelling.clone()),
        relation: None,
        stated: None,
    }))
}

/// The goal `selection` of the relation `contract` owes, as
/// [`relation_bounds`] gives a subscript's [REL-4].
pub(crate) fn selection_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    binder: &Binder<'_>,
    place: RelationPlace,
    contract: &Contract,
    selection: Selection<'_>,
    assuming: &[Fact],
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let payload = match selection {
        Selection::Subscript(subscript) => {
            return relation_bounds(walk, state, binder, place, contract, subscript, assuming);
        }
        Selection::Payload(payload) => payload,
    };
    let goal = match binder.instance(state, &payload.held())? {
        Ok(goal) => goal,
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    Ok(Ok(Formed {
        kind: RecordKind::RelationBounds(place),
        goal: Goal {
            assuming: assuming.to_vec(),
            ..Goal::relation(goal)
        },
        guarded: None,
        site: Some(payload.node.clone()),
        clause: Some(contract.spelling.clone()),
        relation: None,
        stated: Some(super::obligations::Stated {
            instance: payload.text(),
            rebound: false,
            by_values: false,
        }),
    }))
}

/// [OP-4, REL-4] what `subscript` owes where `binder` reads it: its offset
/// lies below the length of what it subscripts, and an offset that is no one
/// value is also at least zero. `None` where what it subscripts has no
/// length, as a map, whose key selects an entry [TYPE-12].
pub(crate) fn subscript_bound(
    binder: &Binder<'_>,
    state: &mut State<'_>,
    subscript: &Subscript,
) -> Result<Result<Option<Relation<ValueId>>, Unsupported>, StateFailure> {
    // A page selector has the count of the pages, and no value of its own.
    if !matches!(subscript.base.steps.last(), Some(ReadStep::Pages))
        && let Some(base) = binder.resolve(state, &subscript.base)?
        && let Some(ty) = state.type_of(base)
        && ty
            .measured()
            .is_none_or(|measured| CheckedMeasure::Length.cell(measured) == MeasureCell::Absent)
    {
        return Ok(Ok(None));
    }
    let (offset, length) = match subscript_values(binder, state, subscript)? {
        Ok(values) => values,
        Err(read) => return Ok(Err(Unsupported::NoValue(format!("{read:?}")))),
    };
    let below = compare(&offset, Written::Less, &Sum::term(length));
    let (terms, constant) = offset.parts();
    let one_value = terms.is_empty()
        || (terms.len() == 1 && terms.values().all(|coefficient| *coefficient == Num::ONE));
    Ok(Ok(Some(if one_value && !constant.is_negative() {
        below
    } else {
        Relation::And(vec![
            compare(&Sum::constant(Num::ZERO), Written::LessEqual, &offset),
            below,
        ])
    })))
}

/// The read of the length `subscript` is bounded by, of a page selector the
/// count of the pages.
fn length_read(subscript: &Subscript) -> Read {
    let mut measured = subscript.base.clone();
    measured
        .steps
        .push(ReadStep::Measure(CheckedMeasure::Length));
    measured
}

/// That length as written. A page selector's base text ends in `.pages`.
pub(crate) fn length_text(subscript: &Subscript) -> String {
    format!("{}.len", subscript.base_text)
}

/// The values the bound of `subscript` compares: its offset and the length
/// of what it subscripts; or the read the state forms no value of.
fn subscript_values(
    binder: &Binder<'_>,
    state: &mut State<'_>,
    subscript: &Subscript,
) -> Result<Result<(Sum<ValueId>, ValueId), Read>, StateFailure> {
    binder.state_measures(state, linear_measures(&subscript.offset))?;
    let measured = length_read(subscript);
    let Some(length) = binder.resolve(state, &measured)? else {
        return Ok(Err(measured));
    };
    let mut offset = Sum::constant(subscript.offset.constant.clone());
    for (read, coefficient) in &subscript.offset.terms {
        let Some(value) = binder.resolve(state, read)? else {
            return Ok(Err(read.clone()));
        };
        offset.add_term(value, coefficient);
    }
    Ok(Ok((offset, length)))
}

/// Whether `read` selects through `subscript`.
fn selects_through(read: &Read, subscript: &Subscript) -> bool {
    let Read {
        root,
        steps,
        version,
        domain: _,
    } = &subscript.base;
    read.root == *root
        && read.version == *version
        && read.steps.starts_with(steps)
        && matches!(read.steps.get(steps.len()), Some(ReadStep::Index(offset)) if **offset == subscript.offset)
}

/// The first of the function's requirements that reads the subscript at
/// `site`, whose record it is, and that subscript.
fn subscript_of<'c>(walk: &Walk<'c>, site: &NodePath) -> Option<(&'c Contract, &'c Subscript)> {
    walk.context
        .contracts
        .requirements(walk.context.function.id)
        .iter()
        .find_map(|contract| {
            Some((
                contract,
                contract
                    .subscripts
                    .iter()
                    .find(|subscript| subscript.node == *site)?,
            ))
        })
}

/// The subscripted place, or the payload's variant, a relation of the
/// function in `place` selects at `site`, as written.
pub(crate) fn read_place(walk: &Walk<'_>, place: RelationPlace, site: &NodePath) -> Option<String> {
    let Some(subscript) = subscript_at(walk, place, site) else {
        let mut payloads = written_in(walk, place)
            .iter()
            .flat_map(|contract| &contract.payloads);
        let payload = payloads.find(|payload| payload.node == *site)?;
        return Some(format!("{}.{}", payload.base_text, payload.name));
    };
    Some(format!(
        "{}[{}]",
        subscript.base_text, subscript.offset_text
    ))
}

/// The requirement written after the one that reads the subscript at `site`
/// that states `goal`, at `point`: moved ahead of that one, it gives the
/// bound. Its own subscripts are then judged there, so each must be one
/// already proved there: one an earlier requirement reads, or one the
/// subscripted place or the offset reads, which is judged before the
/// subscript whose failure is reported.
pub(crate) fn later_requirement(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    site: &NodePath,
    goal: &Relation<ValueId>,
) -> Result<Option<String>, StateFailure> {
    let Some((owner, failed)) = subscript_of(walk, site) else {
        return Ok(None);
    };
    let requirements = walk
        .context
        .contracts
        .requirements(walk.context.function.id);
    let binder = Binder::Body {
        at: point,
        results: None,
    };
    let mut reads = Vec::new();
    read_reads(&failed.base, &mut reads);
    linear_reads(&failed.offset, &mut reads);
    let mut proved = Vec::new();
    for contract in requirements {
        let earlier = contract.node.components() < owner.node.components();
        for subscript in &contract.subscripts {
            if (earlier
                || contract.node == owner.node
                    && reads.iter().any(|read| selects_through(read, subscript)))
                && let Ok(values) = subscript_values(&binder, state, subscript)?
            {
                proved.push(values);
            }
        }
    }
    for contract in requirements {
        let Ok(FormedRelation::Plain(relation)) = &contract.formed else {
            continue;
        };
        if contract.node.components() <= owner.node.components() {
            continue;
        }
        let Ok(stated) = binder.instance(state, relation)? else {
            continue;
        };
        if stated != *goal && !matches!(&stated, Relation::And(parts) if parts.contains(goal)) {
            continue;
        }
        let mut movable = true;
        for subscript in &contract.subscripts {
            movable &= subscript_values(&binder, state, subscript)?
                .is_ok_and(|values| proved.contains(&values));
        }
        if movable {
            return Ok(Some(contract.spelling.clone()));
        }
    }
    Ok(None)
}

/// [CALL-6] Requirements are owed when the arguments are transferred.
pub(crate) fn launch(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    let Some(of) = call.judged_by() else {
        walk.open(point, state.site(point).as_ref(), Unsupported::NoContract);
        crate::semantic::kernel::invariant::boundary::unjudged(
            walk,
            point,
            &Unsupported::NoContract,
        );
        return Ok(());
    };
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    let contracts = walk.context.contracts;
    let binder_at = |results| Binder::Call {
        call,
        before: point,
        after,
        results,
    };
    let listed = walk.sources.unformed.len();
    for contract in contracts.requirements(of) {
        let key = OwnKey::clause(point, &contract.node);
        // The shared record of any other answers it.
        if !walk.owes(&key) {
            continue;
        }
        let site = state.site(point);
        match call_requirement(state, &binder_at(None), contract, site)? {
            Ok(mut formed) => {
                formed.guarded = Some((point.block.index(), point.index));
                formed.relation = Some(contract.node.clone());
                walk.judge_own(state, derivation, key, formed)?;
            }
            Err(unsupported) => walk.open_own(&key, unsupported),
        }
    }
    // A requirement is no fact. In a member judged alone one that cannot
    // be judged matters only to what the call ensures, which [`deliver`]
    // decides, and to the member's own obligations [PAR-1].
    if walk.context.alone.is_some() {
        walk.sources.unformed.truncate(listed);
    }
    crate::semantic::kernel::invariant::boundary::launch(walk, state, derivation, point, call)
}

/// Whether every requirement of `call`, launched at `before`, is derived
/// there: each written one, and each its arguments' types carry. Where none is
/// judged and not derived, one the walk cannot form or judge leaves the answer
/// open, with why.
fn requirements_derived(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    before: Point,
    call: &IrAnalysisCall,
) -> Result<Result<bool, Unsupported>, StateFailure> {
    let binder = Binder::Call {
        call,
        before,
        after: Point {
            index: before.index + 1,
            ..before
        },
        results: None,
    };
    let (mut goals, mut unjudged) = (Vec::new(), None);
    let Some(of) = call.judged_by() else {
        return Ok(Err(Unsupported::NoContract));
    };
    for contract in walk.context.contracts.requirements(of) {
        match call_requirement(state, &binder, contract, None)? {
            Ok(formed) => goals.push(formed.goal),
            Err(unsupported) => unjudged = Some(unsupported),
        }
    }
    match crate::semantic::kernel::invariant::boundary::requirement_goals(
        walk, state, call, &binder,
    )? {
        Ok(carried) => goals.extend(carried),
        Err(unsupported) => unjudged = Some(unsupported),
    }
    for goal in goals {
        match derivation.judge(state, before, &goal)? {
            Some(judged) if judged.outcome == Outcome::Proved => {}
            Some(_) => return Ok(Ok(false)),
            None => unjudged = Some(Unsupported::RangeClause),
        }
    }
    Ok(unjudged.map_or(Ok(true), Err))
}

/// Follow the SSA use to the particular start that the await delivers.
pub(super) fn started<'f>(
    state: &State<'f>,
    start: IrValueId,
) -> Option<(Point, &'f IrAnalysisCall)> {
    let (block, Some(index)) = state.definition(start)? else {
        return None;
    };
    let IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
        call, bound: true, ..
    }) = state.form().blocks.get(block)?.instructions.get(index)?
    else {
        return None;
    };
    Some((Point::at(block, index).ok()?, call))
}

/// [CALL-6] The ordinary return or the normal await makes the guarantees
/// available. Entry reads still name the values supplied at launch. In a
/// member judged alone they are facts only where each requirement of the
/// call is derived there [PAR-1]; where that cannot be judged they are facts
/// not formed.
pub(crate) fn deliver(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    (before, point): (Point, Point),
    result: IrValueId,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    // Its launch lists such a call as not judged.
    let Some(of) = call.judged_by() else {
        return Ok(());
    };
    if walk.context.judged_alone(state, point)
        && (!walk.context.contracts.postconditions(of).is_empty()
            || crate::semantic::kernel::invariant::boundary::guarantees(walk, state, call, result)?)
    {
        match requirements_derived(walk, state, derivation, before, call)? {
            Ok(true) => {}
            Ok(false) => return Ok(()),
            Err(unsupported) => {
                walk.unformed(unsupported, state.site(before).as_ref());
                return Ok(());
            }
        }
    }
    let after = Point {
        index: point.index + 1,
        ..point
    };
    let binder_at = |results| Binder::Call {
        call,
        before,
        after,
        results,
    };
    let contracts = walk.context.contracts;
    let value = state.class(result)?;
    let mut facts = super::measures::stored(state, call, (before, after))?;
    for contract in contracts.postconditions(of) {
        let results = Results::of(contract, value);
        let binder = binder_at(Some(results));
        let fact = match &contract.formed {
            Err(why) => {
                walk.unformed(Unsupported::Unformed(why.clone()), Some(&contract.node));
                continue;
            }
            Ok(FormedRelation::Forall(clause)) => match clause_roots(state, &binder, clause)? {
                Ok(roots) => Fact::Clause {
                    name: ClauseName::Unnamed,
                    clause: clause.clone(),
                    at: after,
                    roots,
                },
                Err(unsupported) => {
                    walk.unformed(unsupported, Some(&contract.node));
                    continue;
                }
            },
            Ok(FormedRelation::Plain(relation)) => match binder.instance(state, relation)? {
                Ok(instance) => Fact::Relation(instance),
                Err(unsupported) => {
                    walk.unformed(unsupported, Some(&contract.node));
                    continue;
                }
            },
        };
        facts.push(match contract.route {
            Some(route) => {
                let Some(routed) = results.result(state, contract.ordinal)? else {
                    walk.unformed(Unsupported::NoContract, Some(&contract.node));
                    continue;
                };
                Fact::When {
                    guard: Box::new(Fact::Selection {
                        value: routed,
                        selected: Selected::Tag(route),
                    }),
                    fact: Box::new(fact),
                }
            }
            None => fact,
        });
    }
    Walk::publish(state, after, facts);
    crate::semantic::kernel::invariant::boundary::deliver(walk, state, before, point, result, call)
}

/// What each root a range clause reads stands for under `binder`, at each
/// version it is read at [CALL-6]: under a call's binder a parameter's
/// and a result's, in the function's own body a result's, the state reading
/// every other root at its own point.
pub(crate) fn clause_roots(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    clause: &RangeClause<Read>,
) -> Result<Result<ClauseRoots, Unsupported>, StateFailure> {
    binder.state_measures(state, clause_measures(clause))?;
    let mut roots: ClauseRoots = Vec::new();
    for read in clause_reads(clause) {
        let named = matches!(
            (&read.root, binder),
            (Root::Parameter(_), Binder::Call { .. }) | (Root::Result(_) | Root::Routed { .. }, _)
        ) || matches!((&read.root, binder), (Root::Local(id), Binder::Next { binder, .. }) if id == binder);
        if !named
            || roots
                .iter()
                .any(|(root, version, _)| *root == read.root && *version == read.version)
        {
            continue;
        }
        if let (
            Root::Parameter(position),
            Binder::Call {
                call,
                before,
                after,
                ..
            },
        ) = (&read.root, binder)
            && call
                .arguments
                .get(*position as usize)
                .is_some_and(|argument| argument.reference.is_some())
        {
            let argument = ClauseRoot::Argument {
                call: *before,
                position: *position as usize,
                at: if read.version == Version::Exit {
                    *after
                } else {
                    *before
                },
            };
            roots.push((read.root.clone(), read.version, argument));
            continue;
        }
        let steps = match read.steps.first() {
            Some(ReadStep::Referent) => vec![ReadStep::Referent],
            _ => Vec::new(),
        };
        let whole = Read {
            steps,
            ..read.clone()
        };
        match binder.resolve(state, &whole)? {
            Some(value) => roots.push((read.root.clone(), read.version, ClauseRoot::Value(value))),
            None => return Ok(Err(Unsupported::NoValue(format!("{whole:?}")))),
        }
    }
    Ok(Ok(roots))
}

/// Each read `clause` makes, those of its subscripts and operands among them.
pub(crate) fn clause_reads(clause: &RangeClause<Read>) -> Vec<Read> {
    let mut reads = Vec::new();
    for (start, end) in &clause.binders {
        linear_reads(start, &mut reads);
        linear_reads(end, &mut reads);
    }
    for read in clause
        .path_reads
        .iter()
        .chain(clause.endpoints.iter().flat_map(|endpoint| &endpoint.reads))
        .chain(&clause.guard_reads)
        .chain(clause.conclusion_reads.iter().flatten())
    {
        read_reads(read, &mut reads);
    }
    for relation in clause.guards.iter().chain(&clause.conclusions) {
        let mut keys = Vec::new();
        relation_keys(relation, &mut keys);
        for key in &keys {
            read_reads(key, &mut reads);
        }
    }
    reads
}

/// The measures `clause` reads outside its ranges' variables.
pub(crate) fn clause_measures(clause: &RangeClause<Read>) -> Vec<Read> {
    measures(clause_reads(clause))
}

/// The measures `relation` reads.
pub(crate) fn relation_measures(relation: &Relation<Read>) -> Vec<Read> {
    let (mut keys, mut reads, mut walked) = (Vec::new(), Vec::new(), HashSet::new());
    relation_keys(relation, &mut keys);
    for key in &keys {
        read_reads_in(key, &mut reads, &mut walked);
    }
    measures(reads)
}

/// The measures `linear` reads.
pub(crate) fn linear_measures(linear: &Linear<Read>) -> Vec<Read> {
    let mut reads = Vec::new();
    linear_reads(linear, &mut reads);
    measures(reads)
}

/// Those of `reads` that read a measure and are one read: one below a range's
/// variable or a certificate's iteration is many.
fn measures(mut reads: Vec<Read>) -> Vec<Read> {
    reads.retain(|read| {
        matches!(read.steps.last(), Some(ReadStep::Measure(_))) && {
            let mut below = Vec::new();
            read_reads(read, &mut below);
            below
                .iter()
                .all(|read| !matches!(read.root, Root::Bound(_) | Root::Iteration(_)))
        }
    });
    reads
}

/// Each read `linear` names, the reads of its subscripts and operands after
/// it, those below a shared value the first time it is met.
fn linear_reads(linear: &Linear<Read>, reads: &mut Vec<Read>) {
    linear_reads_in(linear, reads, &mut HashSet::new());
}

/// `read`, then each read one of its subscripts or its root's operands
/// names, those below a shared value the first time it is met.
pub(crate) fn read_reads(read: &Read, reads: &mut Vec<Read>) {
    read_reads_in(read, reads, &mut HashSet::new());
}

fn linear_reads_in(linear: &Linear<Read>, reads: &mut Vec<Read>, walked: &mut HashSet<usize>) {
    for (read, _) in &linear.terms {
        #[cfg(test)]
        tallies::add(Tally::Walk);
        read_reads_in(read, reads, walked);
    }
}

fn read_reads_in(read: &Read, reads: &mut Vec<Read>, walked: &mut HashSet<usize>) {
    reads.push(read.clone());
    if let Root::Apply(application) = &read.root
        && walked.insert(application.address())
    {
        for operand in &application.operands {
            linear_reads_in(operand, reads, walked);
        }
    }
    for step in &read.steps {
        if let ReadStep::Index(offset) = step
            && walked.insert(offset.address())
        {
            linear_reads_in(offset, reads, walked);
        }
    }
}

/// Whether `offset` is the local `binding` alone.
pub(crate) fn is_local(offset: &Linear<Read>, binding: BindingId) -> bool {
    offset.constant.is_zero()
        && matches!(
            offset.terms.as_slice(),
            [(read, coefficient)]
                if *coefficient == Num::ONE && read.root == Root::Local(binding) && read.steps.is_empty()
        )
}

/// Whether `read` reads the local `binding`, in a subscript or an operand of
/// its own too.
pub(crate) fn reads_local(read: &Read, binding: BindingId) -> bool {
    let mut reads = Vec::new();
    read_reads(read, &mut reads);
    reads.iter().any(|read| read.root == Root::Local(binding))
}

/// Whether the value `value` returned at `point` may hold the variant
/// `tag`: it is not built as another, no fact there selects another, and
/// where a join gives it, some input may hold `tag` where that input ends.
pub(crate) fn may_hold(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
) -> Result<bool, StateFailure> {
    may_hold_in(state, point, value, tag, &mut HashSet::new())
}

/// [`may_hold`], where `seen` holds the values with inputs asked about so
/// far, each with its point, whose facts bear on the answer: each is asked
/// about once, since the first asking answers for its inputs.
fn may_hold_in(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
    seen: &mut HashSet<(ValueId, Point)>,
) -> Result<bool, StateFailure> {
    if selects_another(state, point, value, tag)? {
        return Ok(false);
    }
    let node = state.node(value).clone();
    if matches!(node, Node::Select { .. } | Node::Cond { .. }) && !seen.insert((value, point)) {
        return Ok(false);
    }
    match node {
        Node::Construct {
            variant: Some(variant),
            ..
        } => Ok(variant == tag),
        Node::Select { join, arms } => {
            for (arm, source) in arms.into_iter().zip(state.arm_sources(join)) {
                let end = state.end(source);
                if may_hold_in(state, end, arm, tag, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Node::ReadBack { written, .. } => may_hold_in(state, point, written, tag, seen),
        Node::Cond {
            then, otherwise, ..
        } => Ok(may_hold_in(state, point, then, tag, seen)?
            || may_hold_in(state, point, otherwise, tag, seen)?),
        _ => Ok(true),
    }
}

/// Whether a fact at `point` selects a variant of `value` other than `tag`.
fn selects_another(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
) -> Result<bool, StateFailure> {
    Ok(state.facts_at(point)?.iter().any(|fact| {
        matches!(fact, Fact::Selection { value: held, selected: Selected::Tag(other) } if *held == value && *other != tag)
    }))
}

/// What a postcondition owes at one exit that selects it.
pub(crate) struct OwedAtExit {
    /// The bounds of each selection the clause reads, by its place among the
    /// clause's reads, each after those of the
    /// subscripts its base and offset read [REL-4]; [`Unsupported::NoInstruction`]
    /// for a map's key, which selects an entry and owes no bound [TYPE-12].
    pub(crate) reads: Vec<(usize, Result<Formed, Unsupported>)>,
    /// The clause's instance [REL-6].
    pub(crate) instance: Result<Formed, Unsupported>,
}

/// [REL-3, REL-4, REL-6] what the postcondition of `record` owes at the exit
/// `point`, which returns `value`: `None` where the exit returns a variant
/// other than the clause's route.
pub(crate) fn clause_at_exit(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: u32,
    value: IrValueId,
) -> Result<Result<Option<OwedAtExit>, Unsupported>, StateFailure> {
    let function = walk.context.function;
    let Some(postcondition) = super::obligations::postcondition(function, record) else {
        return Err(StateFailure(format!(
            "record {record} owes no postcondition of the function"
        )));
    };
    let selector = &postcondition.selector;
    let Some(contract) = walk
        .context
        .contracts
        .postcondition(function.id, &selector.block)
    else {
        return Ok(Err(Unsupported::NoContract));
    };
    contract_at_exit(walk, state, point, contract, value)
}

/// [REL-3, REL-4, REL-6] what the written postcondition `contract` owes at
/// the exit `point`, which returns `value`: `None` where the exit returns a
/// variant other than the clause's route.
fn contract_at_exit(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    contract: &Contract,
    value: IrValueId,
) -> Result<Result<Option<OwedAtExit>, Unsupported>, StateFailure> {
    let returned = state.class(value)?;
    let results = Results::of(contract, returned);
    let Some(result) = results.result(state, contract.ordinal)? else {
        return Ok(Err(Unsupported::NoContract));
    };
    let assuming = match contract.route {
        Some(route) => {
            if !may_hold(state, point, result, route)? {
                return Ok(Ok(None));
            }
            let mut assuming = vec![Fact::Selection {
                value: result,
                selected: Selected::Tag(route),
            }];
            assuming.extend(super::branches::where_variant(state, point, result, route)?);
            assuming
        }
        None => Vec::new(),
    };
    let binder = Binder::Body {
        at: point,
        results: Some(results),
    };
    let mut reads = Vec::new();
    let claim = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Plain(relation)) => {
            for (read, selection) in contract.selections().into_iter().enumerate() {
                let formed = selection_goal(
                    walk,
                    state,
                    &binder,
                    RelationPlace::Postcondition,
                    contract,
                    selection,
                    &assuming,
                )?;
                reads.push((read, formed));
            }
            super::payloads::name_reads(walk, state, point, &contract.reads)?;
            binder.instance(state, relation)?.map(Claim::Relation)
        }
        Ok(FormedRelation::Forall(clause)) => {
            clause_roots(state, &binder, clause)?.map(|roots| Claim::Clause {
                clause: clause.clone(),
                at: point,
                roots,
            })
        }
    };
    // The construct that owes the instance is the exit [REL-3], which the
    // repair names; the rejection stays at the record's site.
    let site = super::obligations::exit_statement(state, point)
        .unwrap_or(&contract.node)
        .clone();
    Ok(Ok(Some(OwedAtExit {
        reads,
        instance: claim.map(|claim| Formed {
            kind: RecordKind::Postcondition,
            goal: Goal { claim, assuming },
            guarded: None,
            site: Some(site),
            clause: Some(contract.spelling.clone()),
            relation: None,
            stated: None,
        }),
    })))
}

/// [REL-3, REL-4, REL-6] each postcondition of the function with no record
/// whose route the exit `end`, which returns `value`, selects is a goal
/// there, after those of the subscripts it reads: a range clause has none, nor
/// has any clause where a binding is judged. One that is not formed is
/// reported where an exit selects it.
pub(crate) fn unrecorded_exits(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    end: Point,
    value: IrValueId,
) -> Result<(), StateFailure> {
    for contract in walk
        .context
        .contracts
        .postconditions(walk.context.function.id)
    {
        if contract.recorded() {
            continue;
        }
        let owed = match contract_at_exit(walk, state, end, contract, value)? {
            Ok(None) => {
                walk.settle(end, &contract.node, &OwnSlot::NotSelected);
                continue;
            }
            Ok(Some(owed)) => owed,
            Err(unsupported) => {
                walk.selected_clauses.insert(contract.node.clone());
                walk.settle(
                    end,
                    &contract.node,
                    &OwnSlot::Unanswered(unsupported.clone()),
                );
                walk.open(end, Some(&contract.node), unsupported);
                continue;
            }
        };
        walk.selected_clauses.insert(contract.node.clone());
        for (read, formed) in owed.reads {
            walk.own_bound(
                state,
                derivation,
                OwnKey::read(end, &contract.node, read),
                formed,
            )?;
        }
        let key = OwnKey::clause(end, &contract.node);
        match owed.instance {
            Ok(formed) => {
                let formed = Formed {
                    relation: Some(contract.node.clone()),
                    ..formed
                };
                walk.judge_own(state, derivation, key, formed)?;
            }
            Err(unsupported) => walk.open_own(&key, unsupported),
        }
    }
    Ok(())
}

/// Whether `subscript` of a postcondition reads at `point` a value its names
/// no longer hold there: a parameter's value at entry [MSR-3] that the body
/// has replaced.
pub(crate) fn reads_replaced_entry(
    state: &mut State<'_>,
    point: Point,
    subscript: &Subscript,
) -> Result<bool, StateFailure> {
    let binder = Binder::Body {
        at: point,
        results: None,
    };
    let length = length_read(subscript);
    for read in std::iter::once(&length).chain(subscript.offset.terms.iter().map(|(read, _)| read))
    {
        if read.version != Version::Entry {
            continue;
        }
        let present = Read {
            version: Version::AtPoint,
            ..read.clone()
        };
        if binder.resolve(state, read)? != binder.resolve(state, &present)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The subscript at `site` of a relation of the function in `place`.
pub(crate) fn subscript_at<'c>(
    walk: &Walk<'c>,
    place: RelationPlace,
    site: &NodePath,
) -> Option<&'c Subscript> {
    written_in(walk, place)
        .iter()
        .flat_map(|contract| &contract.subscripts)
        .find(|subscript| subscript.node == *site)
}

/// The relations of the function in `place`.
fn written_in<'c>(walk: &Walk<'c>, place: RelationPlace) -> &'c [Contract] {
    let (contracts, function) = (walk.context.contracts, walk.context.function.id);
    match place {
        // A type's invariants are judged as requirements.
        RelationPlace::Requirement | RelationPlace::TypeInvariant => {
            contracts.requirements(function)
        }
        RelationPlace::Postcondition => contracts.postconditions(function),
        RelationPlace::LoopHeaderInvariant => contracts
            .headers
            .get(&function)
            .map_or(&[][..], Vec::as_slice),
        RelationPlace::LocalInvariant => contracts
            .locals
            .get(&function)
            .map_or(&[][..], Vec::as_slice),
    }
}
