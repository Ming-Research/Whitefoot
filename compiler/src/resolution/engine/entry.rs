//! A program's entries, judged from the written headers and the resolved
//! names alone: the function each names in the resolution stage [MOD-9], and
//! its process signature in the signature closure stage [PROG-3, DIAG-4].

use crate::syntax::NodeId;
use crate::syntax::terminal::FixedTerminal;
use crate::syntax::views::{SyntaxView, SyntaxViewFailure};
use crate::{CanonicalSyntaxUnit, EntryRequest, EntrySource, Production};

use super::super::{
    DeclarationRecord, EntryFunctionIssue, LexicalUseRecord, LexicalUseRole,
    ResolutionCompilerFailure, ResolutionIssue, ResolutionIssueKind, ResolutionRule,
    ResolvedTarget,
};
use super::{DeclarationIndex, DeclarationMeta, EventKey, FunctionForm, ScopeBuild};

const REQUIRED: &str =
    "nongeneric, () or (input: std::process::Inputs) -> status: std::process::ExitStatus";

fn malformed(_: SyntaxViewFailure) -> ResolutionCompilerFailure {
    ResolutionCompilerFailure::InvalidCanonicalTree
}

fn function_node(meta: &DeclarationMeta) -> Result<NodeId, ResolutionCompilerFailure> {
    meta.owner
        .ok_or(ResolutionCompilerFailure::InvalidRoleShape)
}

fn is_generic(tree: &SyntaxView<'_>, function: NodeId) -> Result<bool, ResolutionCompilerFailure> {
    Ok(tree
        .first_child_with(function, Production::Generics)
        .map_err(malformed)?
        .is_some())
}

pub(super) struct Entries<'a> {
    pub(super) syntax: &'a CanonicalSyntaxUnit,
    pub(super) scopes: &'a ScopeBuild,
    pub(super) declarations: &'a [DeclarationRecord],
    pub(super) metas: &'a [DeclarationMeta],
    pub(super) index: &'a DeclarationIndex,
    pub(super) uses: &'a [LexicalUseRecord],
}

impl Entries<'_> {
    /// [MOD-9] the first entry that names no function it may run, by its
    /// position. A source bundle may declare no `main`, and the function an
    /// unnamed entry selects may be private.
    pub(super) fn misnamed(
        &self,
        entries: &[EntryRequest<'_>],
    ) -> Result<Option<(usize, EntryFunctionIssue)>, ResolutionCompilerFailure> {
        if entries.is_empty() {
            return Ok(None);
        }
        let tree = SyntaxView::new(self.syntax).map_err(malformed)?;
        for (position, entry) in entries.iter().enumerate() {
            let issue = match (entry.source, self.declaration(entry)) {
                (EntrySource::Bundle, _) | (EntrySource::Build, Some(_)) => None,
                (_, None) => Some(EntryFunctionIssue::Missing),
                (EntrySource::Graph(_), Some(meta)) if !meta.public => {
                    Some(EntryFunctionIssue::Private)
                }
                (EntrySource::Graph(_), Some(meta)) => {
                    is_generic(&tree, function_node(meta)?)?.then_some(EntryFunctionIssue::Generic)
                }
            };
            if let Some(issue) = issue {
                return Ok(Some((position, issue)));
            }
        }
        Ok(None)
    }

    /// The first entry in source order whose signature does not fit.
    pub(super) fn check(
        &self,
        entries: &[EntryRequest<'_>],
    ) -> Result<Option<ResolutionIssue>, ResolutionCompilerFailure> {
        if entries.is_empty() {
            return Ok(None);
        }
        let tree = SyntaxView::new(self.syntax).map_err(malformed)?;
        let mut issues = Vec::new();
        for entry in entries {
            issues.extend(self.check_entry(&tree, entry)?);
        }
        issues.sort_by_key(|issue| EventKey::from_origin(issue.origin()));
        Ok(issues.into_iter().next())
    }

    /// The function's declaration: the interface's where it has one, whose
    /// implementation record then writes the definition [MOD-15].
    fn declaration(&self, entry: &EntryRequest<'_>) -> Option<&DeclarationMeta> {
        let functions = self
            .index
            .with_spelling(entry.name)
            .iter()
            .filter_map(|index| self.metas.get(*index))
            .filter(|meta| {
                meta.module == Some(entry.module) && meta.function_form != FunctionForm::None
            })
            .collect::<Vec<_>>();
        functions
            .iter()
            .find(|meta| matches!(meta.function_form, FunctionForm::Declaration { .. }))
            .or(functions.first())
            .copied()
    }

    fn check_entry(
        &self,
        tree: &SyntaxView<'_>,
        entry: &EntryRequest<'_>,
    ) -> Result<Option<ResolutionIssue>, ResolutionCompilerFailure> {
        let Some(meta) = self.declaration(entry) else {
            return Ok(None);
        };
        let function = function_node(meta)?;
        let generic = is_generic(tree, function)?;
        let parameters = match tree
            .first_child_with(function, Production::ParamList)
            .map_err(malformed)?
        {
            Some(list) => tree
                .children_with(list, Production::Param)
                .map_err(malformed)?,
            None => Vec::new(),
        };
        let parameters_fit = match parameters.as_slice() {
            [] => true,
            [parameter] => {
                !tree
                    .has_fixed(*parameter, FixedTerminal::Ampersand)
                    .map_err(malformed)?
                    && self.writes_process_type(tree, *parameter, "Inputs")?
            }
            _ => false,
        };
        let results = tree
            .children_with(function, Production::ResultBinding)
            .map_err(malformed)?;
        let result_fits = match results.as_slice() {
            [result] => {
                let written = tree
                    .first_child_with(*result, Production::Rtype)
                    .map_err(malformed)?
                    .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
                self.writes_process_type(tree, written, "ExitStatus")?
            }
            _ => false,
        };
        let Some(mechanical_fix) = crate::diagnostic_repairs::entry_signature_repair(
            !generic,
            parameters_fit,
            result_fits,
        ) else {
            return Ok(None);
        };
        Ok(Some(ResolutionIssue {
            rule: ResolutionRule::Prog3,
            origin: self.declarations[meta.record_index].origin().clone(),
            kind: ResolutionIssueKind::InvalidEntrySignature {
                signature: self.signature(tree, function)?,
                required_signature: REQUIRED,
                mechanical_fix,
            },
            unformed: None,
        }))
    }

    /// Whether the type this parameter or result writes names the declaration
    /// `name` of `std::process`, directly or through an alias.
    fn writes_process_type(
        &self,
        tree: &SyntaxView<'_>,
        owner: NodeId,
        name: &str,
    ) -> Result<bool, ResolutionCompilerFailure> {
        let node = tree
            .first_child_with(owner, Production::Type)
            .map_err(malformed)?
            .ok_or(ResolutionCompilerFailure::InvalidCanonicalTree)?;
        if !tree.names_nominal(node).map_err(malformed)? {
            return Ok(false);
        }
        let path = self.scopes.path(node)?;
        let usage = self
            .uses
            .iter()
            .find(|usage| {
                matches!(
                    usage.role(),
                    LexicalUseRole::Type | LexicalUseRole::TypeArgument
                ) && usage.origin().node() == path
            })
            .ok_or(ResolutionCompilerFailure::InvalidRoleShape)?;
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return Ok(false);
        };
        let bundle = self.syntax.classified_bundle().source_bundle();
        Ok(self
            .declarations
            .get(declaration.index())
            .is_some_and(|declared| {
                declared.spelling() == name
                    && declared
                        .module()
                        .and_then(|module| bundle.module(module))
                        .is_some_and(|module| {
                            module.package() == crate::Package::Standard
                                && module.path() == ["process"]
                        })
            }))
    }

    /// The header as written, through its effect row.
    fn signature(
        &self,
        tree: &SyntaxView<'_>,
        function: NodeId,
    ) -> Result<String, ResolutionCompilerFailure> {
        let invalid = ResolutionCompilerFailure::InvalidCanonicalTree;
        let effects = tree
            .first_child_with(function, Production::Effects)
            .map_err(malformed)?
            .ok_or(invalid)?;
        let written = tree.coordinate(function).map_err(malformed)?;
        let start = written.start().value() as usize;
        let end = tree.coordinate(effects).map_err(malformed)?.end().value() as usize;
        self.syntax
            .classified_bundle()
            .source_bundle()
            .file(written.source())
            .and_then(|file| file.bytes().get(start..end))
            .and_then(|bytes| std::str::from_utf8(bytes).ok())
            .map(str::to_owned)
            .ok_or(invalid)
    }
}
