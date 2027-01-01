//! What the analyses of one function inventory read beside its functions and
//! callee rows: its contracts, the names its keys and payloads spell things
//! by, and what each function's declared boundary reaches.

use std::sync::{Arc, OnceLock};

use super::generics::GenericParameter;
use super::taken_names::TakenNames;
use super::{CheckStop, CheckedFunctionInventory, TypeContext};
use crate::semantic::analysis_form::{AnalysisInputs, GenericNames, SourceNames, Taken};
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::kernel::sources::contracts::ContractTable;
use crate::semantic::kernel::state::Types;
use crate::semantic::model::FunctionId;
use crate::semantic::tree::TreeView;

/// What one inventory's analyses share.
pub(super) struct Shared {
    /// Every contract the inventory's calls read, formed before its first
    /// analysis: the signatures' in their own pass, the bodies' in their
    /// checks.
    pub(super) contracts: Arc<ContractTable>,
    /// Whether the build supplies each function instance's definition, by its id or where a test
    /// records states, and empty elsewhere.
    pub(super) supplied: Vec<bool>,
    /// Whether the judgments of each function's written body are made at it
    /// and not at another instance of its declaration, by its id [OP-5,
    /// FN-2].
    pub(super) judge_conditions: Vec<bool>,
    generics: GenericNames,
    #[cfg(test)]
    cancel_state: Option<crate::semantic::model::CheckedType>,
}

impl TypeContext<'_> {
    pub(super) fn shared_inputs(&self, judge_conditions: Vec<bool>) -> Result<Shared, CheckStop> {
        let supplied = self
            .signatures
            .iter()
            .map(|signature| self.supplied_definition(signature))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Shared {
            contracts: Arc::new(
                self.contracts
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .clone(),
            ),
            supplied,
            judge_conditions,
            generics: self.generic_names(),
            #[cfg(test)]
            cancel_state: if records_states() {
                standard_cancel_state(self)
            } else {
                None
            },
        })
    }

    /// Runs `run` with the inputs of the analyses of `functions`.
    pub(super) fn with_inputs<R>(
        &self,
        functions: &[CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        shared: &Shared,
        run: impl FnOnce(&AnalysisInputs<'_>) -> R,
    ) -> R {
        let names = CheckerNames::new(self, functions, &shared.supplied);
        run(&AnalysisInputs {
            callees,
            contracts: &shared.contracts,
            constants: &self.checked_constants,
            #[cfg(test)]
            cancel_state: shared.cancel_state,
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            names: SourceNames {
                node: &|path: &crate::NodePath| names.node(path),
                #[cfg(test)]
                location: &|path: &crate::NodePath| names.tree.source_line(path).ok(),
                taken: &|id: FunctionId| names.taken(id),
                function: &|id: FunctionId| names.function(id),
                module: &|id: crate::ModuleId| names.module(id),
                supplied: &|id: FunctionId| names.supplied(id),
                judged_at_template: &|id: FunctionId| {
                    !shared
                        .judge_conditions
                        .get(id.0 as usize)
                        .copied()
                        .unwrap_or(true)
                },
                generics: &shared.generics,
            },
        })
    }

    /// The types and const items of the unit, as the checker's state reads them.
    pub(super) fn state_types(&self) -> Types<'_> {
        Types {
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            constants: &self.checked_constants,
        }
    }

    /// Opens the checker's permission group of this inventory where a compiler test records: its
    /// callee rows, types and each function's boundary.
    #[cfg(test)]
    pub(super) fn open_permission_group(
        &self,
        functions: &[CheckedFunctionInventory],
        callees: &[EntailmentCallee],
    ) {
        use crate::semantic::kernel::permission::{Boundary, recording};
        if !recording::active() {
            return;
        }
        let boundaries = functions
            .iter()
            .map(|checked| Boundary {
                one_word: self.one_word_boundary(checked.function.id).unwrap_or(true),
            })
            .collect();
        recording::open_group(
            callees,
            self.state_types(),
            boundaries,
            self.nominals_holding_handles(),
        );
    }

    /// The name each type and const generic of the unit is declared with.
    pub(super) fn generic_names(&self) -> GenericNames {
        GenericNames::new(
            self.generic_parameters()
                .filter_map(|parameter| match parameter {
                    GenericParameter::Type { declaration, .. }
                    | GenericParameter::Const { declaration, .. } => Some((
                        *declaration,
                        self.declarations.declaration_spelling(*declaration).ok()?,
                    )),
                    GenericParameter::Function { .. } => None,
                })
                .collect(),
        )
    }
}

/// The source text of a node, a function's name and a module's source, which the checker's keys and
/// payloads a compiler test forms name them by.
pub(super) struct CheckerNames<'t> {
    pub(super) tree: &'t TreeView<'t>,
    bundle: &'t crate::source::SourceBundle,
    functions: &'t [CheckedFunctionInventory],
    /// [`Shared::supplied`], read before the analyses because the declaration
    /// inventory is not shared between the threads they run on.
    supplied: &'t [bool],
    /// The unit's declarations, and their index by the names a restated
    /// contract may not take, which the first rejection that asks for one
    /// collects.
    resolved: &'t crate::ResolvedSyntaxUnit,
    taken: &'t OnceLock<TakenNames>,
}

impl<'t> CheckerNames<'t> {
    pub(super) fn new(
        types: &'t TypeContext<'_>,
        functions: &'t [CheckedFunctionInventory],
        supplied: &'t [bool],
    ) -> Self {
        Self {
            tree: &types.declarations.tree,
            bundle: types
                .declarations
                .resolved
                .syntax()
                .classified_bundle()
                .source_bundle(),
            functions,
            supplied,
            resolved: types.declarations.resolved,
            taken: &types.taken_names,
        }
    }

    pub(super) fn node(&self, path: &crate::NodePath) -> Option<String> {
        self.tree
            .source_spelling(self.tree.node_with_path(path)?)
            .ok()
    }

    fn taken(&self, function: FunctionId) -> Taken {
        self.functions
            .get(function.0 as usize)
            .map_or_else(Taken::default, |checked| self.taken_by(&checked.function))
    }

    pub(super) fn taken_by(&self, function: &crate::semantic::model::CheckedFunction) -> Taken {
        self.taken
            .get_or_init(|| TakenNames::collect(self.resolved, self.tree))
            .of(self.resolved, self.tree, function)
    }

    fn function(&self, function: FunctionId) -> Option<String> {
        self.functions
            .get(function.0 as usize)
            .map(|checked| checked.function.name.clone())
    }

    pub(super) fn module(&self, module: crate::ModuleId) -> Option<String> {
        let record = self.bundle.module(module)?;
        Some(format!(
            "{}{}",
            record.record_prefix(),
            record.path().join("/")
        ))
    }

    /// Whether the build supplies the definition of `function` [SCOPE-3].
    fn supplied(&self, function: FunctionId) -> bool {
        self.supplied
            .get(function.0 as usize)
            .copied()
            .unwrap_or(false)
    }
}

/// Whether a compiler test records the checker's states on this thread, whose fact sources read
/// which definitions the build supplies, as they do.
#[cfg(test)]
fn records_states() -> bool {
    crate::semantic::kernel::state::recording::current().is_some()
}

/// Resolves the cancellation state declaration in the standard time module
/// for the wait restoration experiments.
#[cfg(test)]
fn standard_cancel_state(types: &TypeContext<'_>) -> Option<crate::semantic::model::CheckedType> {
    use crate::semantic::model::CheckedType;
    let bundle = types
        .declarations
        .resolved
        .syntax()
        .classified_bundle()
        .source_bundle();
    types
        .nominals
        .iter()
        .filter(|nominal| nominal.name == "CancelState")
        .find_map(|nominal| {
            let module = bundle.module(types.nominal_module(nominal.id)?)?;
            (module.package() == crate::Package::Standard && module.path() == ["time"])
                .then_some(CheckedType::Nominal(nominal.id))
        })
}

#[cfg(test)]
impl TypeContext<'_> {
    /// Gives the permission recording the source text of each node it names.
    pub(super) fn spell_permission_nodes(&self) {
        use crate::semantic::kernel::permission::recording::{Spelling, module_of, spell};
        let tree = &self.declarations.tree;
        spell(|node| {
            let text = tree.path_spelling(node).ok()?;
            let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
            let (display_path, line) = tree.source_line(node).ok()?;
            Some(Spelling {
                module: module_of(&display_path),
                text: format!("`{text}` (line {line})"),
            })
        });
    }
}
