//! One ordinary active-specification compilation pipeline.
//!
//! The driver keeps source failures, unsupported compiler capabilities,
//! resource failures, invariant failures, lowering failures, and backend
//! failures distinct while returning owned LLVM assembly to callers.

use core::fmt;
use std::collections::{BTreeMap, BTreeSet};

mod cache;
mod diagnostic;
mod draft_rules;
mod entry_records;
mod lowering_comparison;
mod module_syntax;
mod packages;
mod reads;
pub(crate) mod redundant_deletion;
mod segments;

pub(crate) mod launcher;
pub use launcher::require_executable_runner;
/// The repair pairs that pin repairs with the programs they produce.
#[cfg(test)]
mod pinned_repairs;
/// The probe corpus that pins every diagnostic sentence by its rendered text.
#[cfg(test)]
mod pinned_sentences;

use cache::Fields;
pub use cache::{BuildCache, content_digest, running_compiler_identity};
use draft_rules::FrontEnd;
pub use draft_rules::{check_module_entry_under, check_module_program_under, check_under};
pub use lowering_comparison::{
    build_module_entry_with_lowering_comparison, compile_with_lowering_comparison,
};
pub(crate) use diagnostic::Place;
use diagnostic::{Anchor, Head, Record};
pub use diagnostic::{
    DiagnosticFormat, rejection_kinds, render_driver_failure, render_driver_note,
};
pub use packages::{
    FormattedFile, ModuleProgramFailure, form_module_program_graph, format_module_program,
};

use crate::backend::emitter::{LlvmModule, emit_prepared_llvm, prepare_dispatch_layout};
use crate::semantic::ProofReceipts;
use crate::target::TargetLayout;
use crate::{
    ACTIVE_KERNEL_SPEC_HASH, BackendFailure, CanonicalLimits, CanonicalOutcome,
    CanonicalSyntaxUnit, CheckedProgram, EntryRejection, EntryRequest, FinalizeLimits,
    FinalizeOutcome, LexLimits, LexOutcome, LoweringFailure, ParseLimits, ParseOutcome,
    RenderOutcome, RenderedSource, ResolutionOutcome, ResolvedSyntaxUnit, SemanticOutcome,
    SourceBundle, SourceInput, SourceLimits, TerminalLimits, TerminalOutcome, audit_canonical,
    check_semantics, classify_terminals, finalize, lex, parse, parse_graph, render_canonical,
    resolve,
};

/// Host-compiler optimization arguments for every Whitefoot executable.
///
/// One definition serves the driver executable and every test that links an
/// emitted module, so no path can silently link an unoptimized binary while
/// another links an optimized one. There is no writer-facing switch: the
/// optimization level cannot change which programs are accepted, discharge a
/// static source obligation, or insert a runtime proof fallback,
/// so no writer decision exists and the default shape is the only shape. The
/// level is provisional and may move once a measurement asks for it.
///
/// `-falign-functions=64` starts every function of the compiler-owned C
/// runtime on a 64-byte boundary, as the emitter's own definitions do, so a
/// change elsewhere in the image cannot move the runtime's code within those
/// lines (design/compiler/code-alignment.md). Clang ignores it for the emitted
/// module, which is LLVM input and carries its alignment in its own text.
pub const HOST_OPTIMIZATION_ARGUMENTS: &[&str] = &["-O2", "-falign-functions=64"];

/// The host libraries a link of an emitted module names, for the same
/// one-definition reason.
///
/// A Whitefoot module reaches libm without asking for it: the backend lowers a
/// rounding to `roundevenf` and a fused multiply-add to `fma`, and the host
/// optimizer is free to turn ordinary float arithmetic into another of that
/// library's entry points. Darwin serves those from the same library as
/// `write` and needs nothing said; an ELF host keeps them in `libm` and the
/// link fails with an undefined symbol. Naming the library on both hosts is
/// one link path instead of a per-target one, and on Darwin it resolves to a
/// stub that is already linked.
///
/// Every link that builds an executable from an emitted module belongs on this
/// constant rather than on its own library list — the shipped driver's, the
/// backend's linked-executable helper, the program-corpus harness, and the
/// conformance adapter all take it from here. A link that builds only
/// compiler-owned C units, such as the exhaustion floor fixture, reaches no
/// entry point the emitter chose and does not need it. A link that should have
/// named it and did not fails loudly with an undefined symbol on an ELF host;
/// it never changes a verdict or an outcome, which is why the shipped path is
/// the one this constant has to reach.
///
/// Found by running the program corpus on an x86-64 Linux runner in batch
/// 0090: `grayscale_pixels` and `feedback_controller` compile there and did
/// not link, in the shipped driver's own link path.
pub const HOST_LINK_LIBRARIES: &[&str] = &["-lm"];

/// Explicit implementation ceilings for one compiler invocation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompilerLimits {
    /// Ordered source-envelope limits.
    pub source: SourceLimits,
    /// Lossless lexical limits.
    pub lexer: LexLimits,
    /// Terminal-classification limits.
    pub terminals: TerminalLimits,
    /// Predictive parser limits.
    pub parser: ParseLimits,
    /// Finalized-tree limits.
    pub finalizer: FinalizeLimits,
    /// Canonical-source audit limits.
    pub canonical: CanonicalLimits,
}

impl Default for CompilerLimits {
    fn default() -> Self {
        Self {
            source: SourceLimits {
                max_sources: 1_024,
                max_logical_path_bytes: 4_096,
                max_source_bytes: 16 * 1_024 * 1_024,
                max_total_source_bytes: 64 * 1_024 * 1_024,
                max_binding_bytes: 128 * 1_024 * 1_024,
            },
            lexer: LexLimits {
                max_sources: 1_024,
                max_source_bytes: 16 * 1_024 * 1_024,
                max_total_source_bytes: 64 * 1_024 * 1_024,
                max_token_bytes: 1_024 * 1_024,
                max_tokens: 8 * 1_024 * 1_024,
                max_lexemes: 16 * 1_024 * 1_024,
            },
            terminals: TerminalLimits {
                max_tokens: 8 * 1_024 * 1_024,
            },
            parser: ParseLimits {
                max_work: 256 * 1_024 * 1_024,
                max_tasks: 8 * 1_024 * 1_024,
                max_frames: 65_536,
                max_elements: 16 * 1_024 * 1_024,
            },
            finalizer: FinalizeLimits {
                max_work: 256 * 1_024 * 1_024,
                max_roots: 8 * 1_024 * 1_024,
                max_shape_tasks: 8 * 1_024 * 1_024,
                max_nodes: 8 * 1_024 * 1_024,
                max_child_edges: 8 * 1_024 * 1_024,
                max_terminals: 8 * 1_024 * 1_024,
                max_sources: 1_024,
            },
            canonical: CanonicalLimits {
                max_work: 256 * 1_024 * 1_024,
                max_source_bytes: 16 * 1_024 * 1_024,
                max_total_source_bytes: 64 * 1_024 * 1_024,
                max_gaps: 8 * 1_024 * 1_024,
                max_path_components: 65_536,
            },
        }
    }
}

/// Compiler stage at which one invocation stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompilationStage {
    /// PROG-2 source envelope.
    SourceEnvelope,
    /// Module graph formation and entry selection [MOD-1, MOD-9].
    ModuleGraph,
    /// Raw lossless lexing.
    Lexing,
    /// Context-free terminal membership.
    TerminalClassification,
    /// Strong-LL(2) grammar derivation.
    Parsing,
    /// Finalized production topology.
    Finalization,
    /// Exact FORM-2 source audit.
    CanonicalSource,
    /// Declaration and lexical-use resolution.
    Resolution,
    /// Target-independent semantic checking.
    Semantics,
    /// Checked-program to typed IR lowering, including optional loop shapes.
    Lowering,
    /// Selected-target representability and target-domain discharge.
    TargetLayout,
    /// Conservative textual LLVM emission.
    Backend,
}

/// Category of compiler stop, independent of the stage that reported it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompilationFailureKind {
    /// A numbered source-language rule was violated.
    Source,
    /// Valid source requires an unimplemented compiler capability.
    Unsupported,
    /// An explicit implementation ceiling or host storage stopped work.
    Resource,
    /// The caller supplied an invalid compilation envelope or stage identity.
    Invocation,
    /// A trusted compiler invariant failed.
    Compiler,
    /// Checked-program to IR lowering failed internally.
    Lowering,
    /// A statically materialized object is not representable on the selected target.
    TargetLayout,
    /// LLVM emission failed internally.
    Backend,
    /// The selected native toolchain or its probe environment failed.
    Toolchain,
}

/// One compiler stop, containing the ordered segment rejections or the single
/// rejection or toolchain failure selected by a later stage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompilationFailure {
    stage: CompilationStage,
    kind: CompilationFailureKind,
    rule_id: Option<&'static str>,
    /// Boxed so a successful compilation's `Result` stays small.
    record: Box<Record>,
    coordinate: Option<crate::SyntaxCoordinate>,
    additional: Vec<Self>,
}

/// One source rejection's structured evidence, retained in recorded verdicts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceDiagnostic {
    rule: String,
    coordinate: Option<crate::SyntaxCoordinate>,
    expected: Option<Vec<String>>,
}

impl SourceDiagnostic {
    /// Returns the numbered rule this rejection cites.
    #[must_use]
    pub fn rule(&self) -> &str {
        &self.rule
    }

    /// Returns the original source ordinal and byte interval, when source-local.
    #[must_use]
    pub const fn source_coordinate(&self) -> Option<crate::SyntaxCoordinate> {
        self.coordinate
    }

    /// Returns grammar-ordered expected terminal labels for a grammar failure.
    #[must_use]
    pub fn expected(&self) -> Option<&[String]> {
        self.expected.as_deref()
    }
}

/// Where a rejection is written: a record's display path and the one-based
/// line and column there, the column counting characters as a rendered
/// record's summary line does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceLocation {
    path: String,
    line: u64,
    column: u64,
}

impl SourceLocation {
    /// Returns the record's display path.
    #[must_use]
    pub fn path(&self) -> &str {
        &self.path
    }

    /// Returns the one-based line.
    #[must_use]
    pub const fn line(&self) -> u64 {
        self.line
    }

    /// Returns the one-based column, in characters.
    #[must_use]
    pub const fn column(&self) -> u64 {
        self.column
    }
}

impl fmt::Display for SourceLocation {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}:{}:{}", self.path, self.line, self.column)
    }
}

impl CompilationFailure {
    fn toolchain(message: String) -> Self {
        Self::new(
            CompilationStage::Backend,
            CompilationFailureKind::Toolchain,
            message,
        )
    }

    fn source_envelope(failure: crate::SourceBundleError) -> Self {
        use crate::{LogicalPathError, SourceBundleError};

        let kind = match &failure {
            SourceBundleError::LimitExceeded { .. }
            | SourceBundleError::StorageUnavailable { .. }
            | SourceBundleError::ArithmeticOverflow
            | SourceBundleError::LogicalPath(
                LogicalPathError::LengthOverflow | LogicalPathError::StorageUnavailable { .. },
            ) => CompilationFailureKind::Resource,
            SourceBundleError::EmptySourceSequence
            | SourceBundleError::LogicalPath(
                LogicalPathError::Empty
                | LogicalPathError::Absolute
                | LogicalPathError::EmptyComponent
                | LogicalPathError::DotComponent
                | LogicalPathError::InvalidByte { .. },
            )
            | SourceBundleError::DuplicateLogicalPath { .. }
            | SourceBundleError::UnknownModule => CompilationFailureKind::Invocation,
        };
        Self::new(CompilationStage::SourceEnvelope, kind, failure)
    }

    /// A stop whose payload is a compiler-facing stage value with no writer
    /// repair; the record carries that value's `Debug` text.
    fn new(stage: CompilationStage, kind: CompilationFailureKind, detail: impl fmt::Debug) -> Self {
        Self {
            stage,
            kind,
            rule_id: None,
            record: Box::new(Record::opaque(&detail)),
            coordinate: None,
            additional: Vec::new(),
        }
    }

    fn lowering(failure: LoweringFailure) -> Self {
        let (stage, kind) = match failure {
            LoweringFailure::TargetLayout(_) => (
                CompilationStage::TargetLayout,
                CompilationFailureKind::TargetLayout,
            ),
            // An unavailable compiler-owned body, or a map the draft's rules
            // place where this lowering builds none, is a capability stop
            // after semantic acceptance, never a source verdict.
            LoweringFailure::UnimplementedPreludeRow(_) | LoweringFailure::MapValue(_) => (
                CompilationStage::Lowering,
                CompilationFailureKind::Unsupported,
            ),
            LoweringFailure::InvalidCheckedProgram | LoweringFailure::CounterOverflow => {
                (CompilationStage::Lowering, CompilationFailureKind::Lowering)
            }
        };
        Self::new(stage, kind, failure)
    }

    fn target_layout(
        failure: crate::target::TargetLayoutFailure,
        program: &crate::IrProgram,
        resolved: &ResolvedSyntaxUnit,
    ) -> Self {
        let crate::target::TargetLayoutFailure::Allocation {
            function,
            result,
            ty,
            size,
            alignment,
            limit,
        } = failure
        else {
            return Self::new(
                CompilationStage::TargetLayout,
                CompilationFailureKind::TargetLayout,
                failure,
            );
        };
        let coordinate = crate::syntax::views::SyntaxView::new(resolved.syntax())
            .ok()
            .and_then(|view| {
                let bundle = resolved.syntax().classified_bundle().source_bundle();
                let origin = |call: &crate::IrSourceCall| {
                    let node = view.node_with_path(&call.origin)?;
                    if view.is_prelude_node(node).ok()? {
                        return None;
                    }
                    let coordinate = view.coordinate(node).ok()?;
                    let module = bundle.module(bundle.file(coordinate.source())?.module())?;
                    Some((coordinate, module.package() == crate::Package::Standard))
                };
                let mut fallback = None;
                if let Some((coordinate, standard)) = program
                    .functions()
                    .get(function)
                    .and_then(|function| {
                        function
                            .source_calls()
                            .iter()
                            .find(|call| call.result() == result)
                    })
                    .and_then(origin)
                {
                    if !standard {
                        return Some(coordinate);
                    }
                    fallback = Some(coordinate);
                }
                // Walk retained call edges, never source spelling or filename
                // heuristics. Standard-package frames lead to the caller that
                // requests the allocation; their own first position is kept
                // when the composition has no caller outside that package.
                let mut pending = std::collections::VecDeque::from([function]);
                let mut visited = BTreeSet::new();
                while let Some(callee_index) = pending.pop_front() {
                    if !visited.insert(callee_index) {
                        continue;
                    }
                    for (caller_index, caller) in program.functions().iter().enumerate() {
                        for block in caller.blocks() {
                            for instruction in block.instructions() {
                                let crate::IrInstruction::Define {
                                    result,
                                    operation:
                                        crate::IrOperation::Call {
                                            function: callee, ..
                                        },
                                    ..
                                } = instruction
                                else {
                                    continue;
                                };
                                if *callee as usize != callee_index {
                                    continue;
                                }
                                if let Some((coordinate, standard)) = caller
                                    .source_calls()
                                    .iter()
                                    .find(|call| call.result() == *result)
                                    .and_then(origin)
                                {
                                    if !standard {
                                        return Some(coordinate);
                                    }
                                    fallback.get_or_insert(coordinate);
                                }
                                pending.push_back(caller_index);
                            }
                        }
                    }
                }
                fallback
            });
        fn type_name(program: &crate::IrProgram, ty: crate::IrType) -> String {
            let element_name = |element| program.element(element).map(|ty| type_name(program, ty));
            match ty {
                crate::IrType::Nominal(id) => program.nominal(id).map_or_else(
                    || format!("{ty:?}"),
                    |nominal| {
                        nominal
                            .stable_spelling()
                            .unwrap_or(&nominal.name)
                            .to_owned()
                    },
                ),
                crate::IrType::Unit => "unit".to_owned(),
                crate::IrType::Bool => "Bool".to_owned(),
                crate::IrType::Integer { width, signed } => {
                    format!("{}{width}", if signed { "i" } else { "u" })
                }
                crate::IrType::Float { width } => format!("f{width}"),
                crate::IrType::Array { element, length } => element_name(element)
                    .map(|element| format!("Array<{element}, {length}>"))
                    .unwrap_or_else(|| format!("{ty:?}")),
                crate::IrType::Buffer { element } => element_name(element)
                    .map(|element| format!("Array<{element}>"))
                    .unwrap_or_else(|| format!("{ty:?}")),
                crate::IrType::Segments { element } => element_name(element)
                    .map(|element| format!("Segments<{element}>"))
                    .unwrap_or_else(|| format!("{ty:?}")),
                crate::IrType::Window {
                    shape,
                    element,
                    capacity,
                } => element_name(element)
                    .map(|element| {
                        let shape = match shape {
                            crate::IrWindowShape::Slots => "Slots",
                            crate::IrWindowShape::Ring => "Ring",
                            crate::IrWindowShape::Paged => "Paged",
                        };
                        match capacity {
                            Some(capacity) => format!("{shape}<{element}, {capacity}>"),
                            None => format!("{shape}<{element}>"),
                        }
                    })
                    .unwrap_or_else(|| format!("{ty:?}")),
                _ => format!("{ty:?}"),
            }
        }
        let name = type_name(program, ty);
        let layout = match (size, alignment) {
            (Some(size), Some(alignment)) => {
                format!("size {size} bytes, alignment {alignment} bytes")
            }
            _ => "size or alignment exceeds the u64 layout arithmetic domain".to_owned(),
        };
        let violated = match limit {
            crate::target::AllocationLimit::Alignment { maximum } => format!(
                "required allocation alignment exceeds the selected target allocation alignment limit {maximum} bytes"
            ),
            crate::target::AllocationLimit::AllocationSize { maximum } => format!(
                "complete allocation including its descriptor and padding exceeds the selected target allocation byte limit {maximum}"
            ),
            crate::target::AllocationLimit::AddressDomain { maximum } => format!(
                "element representation exceeds the selected target address-index byte limit {maximum}"
            ),
            crate::target::AllocationLimit::LayoutCeiling(ceiling) => {
                let magnitude = |value| match value {
                    crate::IrLayoutMagnitude::Finite(value) => value.to_string(),
                    crate::IrLayoutMagnitude::AboveU64 => "above u64".to_owned(),
                };
                format!(
                    "element layout exceeds its ceiling: size at most {} bytes, alignment at most {} bytes, stride at most {} bytes",
                    magnitude(ceiling.size),
                    ceiling.align,
                    magnitude(ceiling.stride)
                )
            }
        };
        let reason = format!("type {name} (payload {layout}): {violated}");
        Self {
            stage: CompilationStage::TargetLayout,
            kind: CompilationFailureKind::TargetLayout,
            rule_id: None,
            record: Box::new(Record::target_layout(
                reason,
                resolved.syntax().classified_bundle().source_bundle(),
                coordinate,
            )),
            coordinate: None,
            additional: Vec::new(),
        }
    }

    /// A composition rejection [MOD-8, MOD-9, STOR-8] located at a place
    /// another record already resolved, such as a graph entry's line, or at
    /// none when nothing written names it.
    fn composition(
        rule: &'static str,
        issue: &CompositionIssue,
        bundle: &SourceBundle,
        at: Option<Place>,
    ) -> Self {
        Self {
            stage: CompilationStage::Semantics,
            kind: CompilationFailureKind::Source,
            rule_id: Some(rule),
            record: Box::new(Record::placed(issue, bundle, at)),
            coordinate: None,
            additional: Vec::new(),
        }
    }

    /// One source-language rejection carrying the rule its stage attributed,
    /// or, when the offending bytes belong to a compiler-supplied prelude
    /// declaration, the pipeline defect that is instead.
    ///
    /// Every stage that can reject source already selects exactly one numbered
    /// rule under DIAG-1; this constructor only publishes that selection, so a
    /// caller comparing cited rules sees the same attribution at every stage.
    /// The record is located at the coordinate that rule selected.
    fn at_source<Issue: diagnostic::Report + ?Sized>(
        stage: CompilationStage,
        rule: &'static str,
        issue: &Issue,
        bundle: &SourceBundle,
        coordinate: crate::SyntaxCoordinate,
        anchor: Anchor,
    ) -> Self {
        let record = Box::new(Record::located(issue, bundle, coordinate, anchor));
        if bundle
            .file(coordinate.source())
            .is_some_and(|file| file.prelude().is_some())
        {
            Self {
                stage,
                kind: CompilationFailureKind::Compiler,
                rule_id: None,
                record,
                coordinate: Some(coordinate),
                additional: Vec::new(),
            }
        } else {
            Self {
                stage,
                kind: CompilationFailureKind::Source,
                rule_id: Some(rule),
                record,
                coordinate: Some(coordinate),
                additional: Vec::new(),
            }
        }
    }

    /// Returns the stage of the first reported rejection.
    #[must_use]
    pub const fn stage(&self) -> CompilationStage {
        self.stage
    }

    /// Returns the source/unsupported/resource/invocation/internal category.
    #[must_use]
    pub const fn kind(&self) -> CompilationFailureKind {
        self.kind
    }

    /// Returns the payload fields as the text rendering prints them, one
    /// `label: value` per line: the kind-specific fields of a rejection, or
    /// the `payload` of a stop that carries a compiler-facing stage value.
    #[must_use]
    pub fn detail(&self) -> String {
        self.record.detail_text()
    }

    /// Renders the record in the selected format.
    ///
    /// The text form is lean: a summary line in the `file:line:column:
    /// error[RULE]: Kind` shape -- `whitefootc: compiler failure in Stage:
    /// Kind` for a stop that is not a source rejection -- the marked source
    /// line, then one indented `label: value` line per payload field. The JSON
    /// form is one complete object per rejection on its own line with the same
    /// payload field names. Both are deterministic for one compiler executable.
    #[must_use]
    pub fn render(&self, format: DiagnosticFormat) -> String {
        self.diagnostics()
            .map(|diagnostic| diagnostic.render_diagnostic(format))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// Returns each rejection in source order; later stages return one record.
    pub fn diagnostics(&self) -> impl Iterator<Item = &Self> {
        core::iter::once(self).chain(self.additional.iter())
    }

    /// Returns the source coordinate of this record, when it has one.
    #[must_use]
    pub const fn source_coordinate(&self) -> Option<crate::SyntaxCoordinate> {
        self.coordinate
    }

    fn source_diagnostics(&self) -> Vec<SourceDiagnostic> {
        self.diagnostics()
            .filter_map(|diagnostic| {
                diagnostic.rule_id().map(|rule| SourceDiagnostic {
                    rule: rule.to_owned(),
                    coordinate: diagnostic.coordinate,
                    expected: diagnostic.record.expected_terminals().map(<[String]>::to_vec),
                })
            })
            .collect()
    }

    /// Renders this individual record, without the other segment rejections.
    #[must_use]
    pub fn render_diagnostic(&self, format: DiagnosticFormat) -> String {
        let category = format!("{:?}", self.kind);
        let stage = format!("{:?}", self.stage);
        // A source rejection is always in the source stages, so its rule is
        // what a writer acts on; every other stop names its stage, because
        // the stage is where the capability, limit or defect lives.
        let verdict = match (self.kind, self.rule_id) {
            (CompilationFailureKind::Source, Some(rule)) => format!("error[{rule}]"),
            (CompilationFailureKind::Unsupported, _) => {
                format!("unsupported capability in {stage}")
            }
            (CompilationFailureKind::TargetLayout, _) => {
                format!("target layout failure in {stage}")
            }
            (kind, _) => format!(
                "{} failure in {stage}",
                format!("{kind:?}").to_ascii_lowercase()
            ),
        };
        let head = Head {
            verdict,
            category: &category,
            stage: &stage,
            rule: self.rule_id,
        };
        match format {
            DiagnosticFormat::Text => self.record.text(&head),
            DiagnosticFormat::Json => self.record.json(&head),
        }
    }

    /// Returns where a source rejection, or a stop located at a written
    /// construct such as a target-layout stop at an allocation [STOR-6], is
    /// written: the file, line and column its summary line prints.
    #[must_use]
    pub fn location(&self) -> Option<SourceLocation> {
        self.record.location()
    }

    /// Returns the kind name this record's summary line prints, such as
    /// `UndischargedBoundsObligation`: absent for a stop that prints none.
    #[must_use]
    pub fn kind_name(&self) -> Option<&str> {
        self.record.kind()
    }

    /// Returns what is wrong with the words of this record, one sentence per
    /// defect and none when its payload text is sound: a `?` standing for a
    /// value the text does not write, and a stretch the text marks as source
    /// with backticks that is not source text. The writer's own source bytes
    /// the record quotes are not read.
    #[must_use]
    pub fn text_defects(&self) -> Vec<String> {
        self.record.text_defects()
    }

    /// Returns the exact numbered source rule the first rejection cites.
    ///
    /// Present for every [`CompilationFailureKind::Source`] stop, at whichever
    /// stage selected it, and absent for every stop that is not a
    /// source-language rejection and therefore cites no language rule
    /// [DIAG-1].
    #[must_use]
    pub const fn rule_id(&self) -> Option<&'static str> {
        self.rule_id
    }
}

/// The default text rendering, [`CompilationFailure::render`] with
/// [`DiagnosticFormat::Text`].
impl fmt::Display for CompilationFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.render(DiagnosticFormat::Text))
    }
}

impl std::error::Error for CompilationFailure {}

/// Compiles one ordered closed source bundle to conservative textual LLVM.
///
/// Calls run sequentially by default; ordinary call outlining is opt-in through
/// [`compile_with_overlap`] and `whitefootc --par`.
pub fn compile(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
) -> Result<LlvmModule, CompilationFailure> {
    compile_with_overlap(inputs, limits, crate::OverlapLowering::Off)
}

/// Checks one ordered closed source bundle through complete target-independent
/// semantic acceptance and monomorphization.
///
/// This is the source-verdict projection of the same front-end path [`compile`]
/// uses. It stops before lowering, selected-target layout qualification, and
/// executable-caller construction, so a later target or backend failure cannot
/// become a source rejection or erase successful source acceptance [STOR-6].
pub fn check(inputs: &[SourceInput<'_>], limits: CompilerLimits) -> Result<(), CompilationFailure> {
    check_under(inputs, limits, crate::RuleSet::Active)
}

/// [`compile`] with the [PAR-1 candidate] overlap lowering named explicitly.
///
/// [`crate::OverlapLowering::Off`] emits the module a compiler without this
/// path emits; [`crate::OverlapLowering::On`] hands every eligible group the
/// lowering can carry to a worker lane. The judgment runs either way — it is
/// pure, it changes no accepted program, and its ledger is identical — so this
/// selects an emitted lowering and nothing else.
pub fn compile_with_overlap(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<LlvmModule, CompilationFailure> {
    compile_reporting(inputs, limits, overlap, false).map(|reported| reported.module)
}

/// [`check`] reusing and recording proof receipts in `cache` [MOD-8]: a
/// function whose analysis would read exactly what a recorded accepted
/// analysis read is not analyzed again. The verdict is the one [`check`]
/// reaches.
///
/// # Errors
///
/// Returns the check's failure, which no cache record ever stands in for.
pub fn check_with_cache(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Result<(), CompilationFailure> {
    check_with_proof_receipts(inputs, limits, cache)
}

fn check_with_proof_receipts(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    receipts: &dyn ProofReceipts,
) -> Result<(), CompilationFailure> {
    with_program_receipts(
        inputs,
        None,
        limits,
        crate::RuleSet::Active,
        Some(receipts),
        |_, _| Ok(()),
    )
}

/// Checks each single-source input as its own program for the receipt corpus
/// test. The caller keeps the cache free of outside writes until this returns.
/// A batch that would publish receipts runs in input order on the writable
/// cache, so each input can read what the preceding inputs recorded.
#[doc(hidden)]
pub fn check_receipt_batch(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Vec<Result<(), CompilationFailure>> {
    check_receipt_batch_using(inputs, limits, cache, || {})
}

fn check_receipt_batch_using(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
    mut retry_progress: impl FnMut(),
) -> Vec<Result<(), CompilationFailure>> {
    if let Some(results) = cache.try_without_receipt_publication(|receipts| {
        crate::in_parallel(inputs, |input| {
            check_with_proof_receipts(std::slice::from_ref(input), limits, receipts)
        })
    }) {
        return results;
    }
    retry_progress();
    inputs
        .iter()
        .map(|input| {
            let result = check_with_cache(std::slice::from_ref(input), limits, cache);
            retry_progress();
            result
        })
        .collect()
}

/// [`compile_with_overlap`] reusing and recording proof receipts in `cache`
/// [MOD-8], whatever the overlap lowering: a receipt retains the permission
/// evidence the permission table is judged from.
///
/// # Errors
///
/// Returns the compilation's failure, which no cache record ever stands in
/// for.
pub fn compile_with_cache(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    cache: &BuildCache,
) -> Result<LlvmModule, CompilationFailure> {
    compile_for_emission(inputs, limits, overlap, Some(cache), false).map(|(module, _)| module)
}

/// Compiles a source bundle for one whole LLVM module or link fragments.
/// Fragment emission disables program-private enum handler words before
/// layout selection. The returned ledger is the ordinary permission ledger.
///
/// # Errors
/// Returns the same compilation failures as [`compile_with_overlap`].
pub fn compile_for_emission(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    cache: Option<&BuildCache>,
    fragments: bool,
) -> Result<(LlvmModule, Vec<String>), CompilationFailure> {
    compile_selected(
        inputs,
        None,
        limits,
        overlap,
        &Selection {
            module: crate::ModuleId::BUNDLE_ROOT,
            name: "main",
            no_heap: false,
            public: false,
            written: None,
            fragments,
            report_comparison: false,
        },
        FrontEnd::Active(cache),
    )
    .map(|reported| (reported.module, reported.ledger))
}

/// [`compile_with_overlap`] plus the non-normative permission ledger for the
/// same compilation.
///
/// The ledger reports, one line per analyzed sibling-call site, whether the
/// permission judgment allows overlapping the two statements and whether a
/// permitted overlap is actualizable. It is developer output on the caller's
/// own channel: it participates in no mandatory record, changes no accepted
/// program, and selects no lowering. Permission verdicts are independent of
/// the actualization policy; additional actualization lines describe that
/// policy's choices, including call offers omitted by the call grain. The compiler's
/// `--par-ledger` switch is its caller outside tests.
pub fn compile_with_permission_ledger(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<(LlvmModule, Vec<String>), CompilationFailure> {
    compile_reporting(inputs, limits, overlap, false).map(|reported| (reported.module, reported.ledger))
}

/// What one module program invocation runs [MOD-9, PROG-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModuleEntry<'a> {
    /// A named entry of the graph, with its requirements.
    Named(&'a str),
    /// Any ordinary function of a registered module, run as an unnamed entry
    /// with no requirement: `module` is `pkg` or `pkg::a::b`.
    Function {
        /// The module's qualified name.
        module: &'a str,
        /// The function's name.
        function: &'a str,
    },
}

/// Forms the module graph one `modules.wfg` record writes [MOD-1].
///
/// The record passes the ordinary syntax stages under the `graph_file` start
/// and then graph formation; any rejection cites its rule at the record. A
/// record that binds packages needs their directories, so it is an
/// invocation failure here: [`form_module_program_graph`] reads them
/// [MOD-11].
pub fn form_module_graph(
    graph: SourceInput<'_>,
    limits: CompilerLimits,
) -> Result<crate::ModuleGraph, CompilationFailure> {
    form_graph_record(
        graph,
        limits,
        crate::Package::Program,
        Some(&crate::ModuleGraph::library()),
    )
}

/// Forms the graph one graph record writes for `package`, its `std`
/// dependencies naming modules of `library` [MOD-1, MOD-10].
fn form_graph_record(
    graph: SourceInput<'_>,
    limits: CompilerLimits,
    package: crate::Package,
    library: Option<&crate::ModuleGraph>,
) -> Result<crate::ModuleGraph, CompilationFailure> {
    let bundle = SourceBundle::with_limits(&[graph], limits.source)
        .map_err(CompilationFailure::source_envelope)?;
    let canonical = canonical_syntax(&bundle, limits, true)?;
    let binds = crate::graph::graph_bindings(&canonical)
        .map_err(|failure| {
            CompilationFailure::new(
                CompilationStage::ModuleGraph,
                CompilationFailureKind::Compiler,
                failure,
            )
        })?
        .map_or(true, |bindings| !bindings.is_empty());
    if binds {
        return Err(CompilationFailure::new(
            CompilationStage::ModuleGraph,
            CompilationFailureKind::Invocation,
            "a graph that binds packages is formed from its directory, which this call does not read",
        ));
    }
    match crate::graph::form_graph(&canonical, package, library) {
        Ok(Ok(mut graph)) => {
            graph.locate_entries(|coordinate| Place::resolve(&bundle, coordinate, Anchor::Start));
            Ok(graph)
        }
        Ok(Err(issue)) => Err(CompilationFailure::at_source(
            CompilationStage::ModuleGraph,
            issue.rule_id(),
            &issue,
            &bundle,
            issue.coordinate(),
            Anchor::Start,
        )),
        Err(failure) => Err(CompilationFailure::new(
            CompilationStage::ModuleGraph,
            CompilationFailureKind::Compiler,
            failure,
        )),
    }
}

/// `inputs` followed by the records of `graph`'s standard library modules,
/// which the compiler carries [MOD-10]. A check reads a library record only
/// when its module is in the check's closure, as it reads every record. An
/// entry point that another one calls receives the records already, so a
/// record `inputs` holds is not added again.
fn with_library_records<'input>(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'input>],
) -> Vec<SourceInput<'input>> {
    let mut all = inputs.to_vec();
    all.extend(
        crate::library::records(graph.modules(), |_| true)
            .into_iter()
            .filter(|record| {
                !inputs
                    .iter()
                    .any(|input| input.logical_path() == record.logical_path())
            }),
    );
    all
}

/// Checks every module of a module program's own package and of the
/// packages it binds against its dependencies' interfaces, in package and
/// row order, without selecting an entry. DIAG-1 first reports every source
/// segment rejection together; later stages return the first rejected module's
/// failure [MOD-8, MOD-11]. Standard library modules are checked
/// with the library.
///
/// `inputs` are the modules' interface and implementation records, each
/// placed with [`SourceInput::in_module`].
pub fn check_module_program(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
) -> Result<(), CompilationFailure> {
    check_module_program_under(graph, inputs, limits, crate::RuleSet::Active)
}

/// Checks a module program through the same DIAG-1 program-wide syntax gate
/// and MOD-8 module verdicts as [`check_module_program`], retaining accepted
/// module verdicts and proof receipts in `cache`.
///
/// # Errors
///
/// Returns every independent syntax-segment rejection together, or the first
/// failure of a later stage, exactly as the uncached program check does.
pub fn check_module_program_with_cache(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Result<(), CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let modules = graph.program_modules().collect::<Vec<_>>();
    require_module_verdicts(graph, inputs, &modules, limits, FrontEnd::Active(Some(cache)))
}

/// Checks one module against the interfaces it may name [MOD-8]: the
/// module's own interface and implementation records, and the interface
/// records of every module in its dependency closure. No other module's
/// implementation record is read, so the verdict holds while a dependency's
/// implementation is absent, incomplete or failing, and an edit to another
/// module's implementation cannot change it. With `interface_only`, the
/// module's own implementation records are left out as well, which checks
/// the interface an architect writes before any body exists.
pub fn check_module(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    module: &str,
    interface_only: bool,
    limits: CompilerLimits,
) -> Result<(), CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let target = registered_module(graph, module)?;
    let selected = module_check_inputs(graph, inputs, target, interface_only);
    with_checked_program(&selected, Some(graph.modules()), limits, |_, _| Ok(()))
}

/// [MOD-6, MOD-8] renders one module's resolved public interface after
/// checking its interface records against its dependencies' interfaces, the
/// same input the interface check reads. Equal renderings of two revisions
/// mean equal public names, signatures, contracts and complete reached
/// representations, so comparing them is a conservative interface
/// comparison.
///
/// # Errors
///
/// Returns the interface check's failure, or an unregistered module.
pub fn render_module_interface(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    module: &str,
    limits: CompilerLimits,
) -> Result<String, CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let target = registered_module(graph, module)?;
    let selected = module_check_inputs(graph, inputs, target, true);
    with_checked_program(&selected, Some(graph.modules()), limits, |_, resolved| {
        resolved.render_interface(target).map_err(|failure| {
            CompilationFailure::new(
                CompilationStage::Resolution,
                CompilationFailureKind::Compiler,
                failure,
            )
        })
    })
}

/// [MOD-8] the records one module's check reads: the module's own records,
/// or its interface alone, and the interface records of its dependency
/// closure. No other module's implementation record enters.
fn module_check_inputs<'input>(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'input>],
    target: crate::ModuleId,
    interface_only: bool,
) -> Vec<SourceInput<'input>> {
    let closure = graph.dependency_closure(target);
    inputs
        .iter()
        .copied()
        .filter(|input| {
            if input.module() == target {
                !interface_only || input.role() == crate::SourceRole::Interface
            } else {
                input.role() == crate::SourceRole::Interface && closure.contains(&input.module())
            }
        })
        .collect()
}

/// The module a qualified name registers, or the invocation failure naming it.
fn registered_module(
    graph: &crate::ModuleGraph,
    module: &str,
) -> Result<crate::ModuleId, CompilationFailure> {
    graph.module_named(module).ok_or_else(|| {
        CompilationFailure::new(
            CompilationStage::ModuleGraph,
            CompilationFailureKind::Invocation,
            format!("the graph registers no module `{module}`"),
        )
    })
}

/// One module's source verdict or one entry's composition verdict, as the
/// module check, the composition check and the impact report publish it
/// [MOD-8].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckVerdict {
    subject: String,
    outcome: CheckOutcome,
    reused: bool,
}

/// What one check concluded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckOutcome {
    /// Every judgment the check makes holds. For a module, the named
    /// interface declarations have no definition among its implementation
    /// records yet, which blocks composition and nothing else [MOD-8]; a
    /// composition has none.
    Accepted {
        /// The pending interface function declarations, in source order.
        pending: Vec<String>,
    },
    /// The check's source rejection report and the failing tasks an impact
    /// report lists [MOD-8]. Syntax reports contain every rejected segment.
    Rejected {
        /// The numbered rule the first rejection cites.
        rule: Option<String>,
        /// The rejection as a fresh check renders it.
        failure: String,
        /// Structured records in the same order as the rejection report.
        diagnostics: Vec<SourceDiagnostic>,
        /// One task per failing definition, body or declaration.
        tasks: Vec<ImpactTask>,
        /// Whether the tasks name every failure of the check; a list that
        /// stopped at a failure it could not step past is not known to.
        complete: bool,
    },
}

/// What an impact report asks of one failure [MOD-8].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskKind {
    /// A definition that no longer repeats its interface declaration
    /// [MOD-7].
    Definition,
    /// A function body, such as one whose call a changed declaration no
    /// longer admits.
    Body,
    /// A declaration: an interface declaration, type or constant, of the
    /// module or of an interface it reads.
    Declaration,
}

impl TaskKind {
    /// The kind's name in the report.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Definition => "definition",
            Self::Body => "body",
            Self::Declaration => "declaration",
        }
    }

    fn named(name: &[u8]) -> Option<Self> {
        match name {
            b"definition" => Some(Self::Definition),
            b"body" => Some(Self::Body),
            b"declaration" => Some(Self::Declaration),
            _ => None,
        }
    }
}

/// One failing task of an impact report [MOD-8].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImpactTask {
    kind: TaskKind,
    function: Option<String>,
    rule: Option<String>,
    location: Option<SourceLocation>,
    failure: String,
}

impl ImpactTask {
    /// Returns what the task asks for.
    #[must_use]
    pub const fn kind(&self) -> TaskKind {
        self.kind
    }

    /// Returns the function whose definition or body fails, when one does.
    #[must_use]
    pub fn function(&self) -> Option<&str> {
        self.function.as_deref()
    }

    /// Returns the numbered rule the failure cites.
    #[must_use]
    pub fn rule(&self) -> Option<&str> {
        self.rule.as_deref()
    }

    /// Returns where the failure is written.
    #[must_use]
    pub const fn location(&self) -> Option<&SourceLocation> {
        self.location.as_ref()
    }

    /// Returns the failure as a check renders it.
    #[must_use]
    pub fn failure(&self) -> &str {
        &self.failure
    }
}

impl CheckVerdict {
    /// What was checked: a module's qualified name, `pkg` or `pkg::a::b`, or
    /// an entry's name.
    #[must_use]
    pub fn subject(&self) -> &str {
        &self.subject
    }

    /// What the check concluded.
    #[must_use]
    pub const fn outcome(&self) -> &CheckOutcome {
        &self.outcome
    }

    /// Whether a verdict recorded for exactly these inputs was reused rather
    /// than recomputed.
    #[must_use]
    pub const fn reused(&self) -> bool {
        self.reused
    }
}

/// The cache family of module verdicts.
const MODULE_VERDICTS: &str = "module-verdicts";

/// [MOD-8] checks one registered module against its dependencies'
/// interfaces alone, or its interface records alone, and reports its verdict.
///
/// With a cache, a verdict recorded for exactly the same inputs is reused:
/// the module's selected records by module, role, logical path and bytes,
/// the interface records of its dependency closure, the closure's edges, the
/// registered modules one path component below a closure module, and the
/// compiler itself. The host paths the invocation names the records by are no
/// part of that identity. An edit to another module's implementation records
/// changes none of these, so it never recomputes this verdict, and an edit to
/// an interface this module reads always does. A rejection is reused only
/// while the order in which the check reads its records, the whole set of
/// registered modules and the host paths its diagnostic prints are unchanged
/// as well, since the first two select which of several defects it reports
/// and the last is what it prints.
///
/// # Errors
///
/// Returns a failure that is not a source rejection: an unregistered module,
/// an exhausted limit or a compiler invariant. Such a failure is never
/// recorded.
pub fn module_verdict(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    module: &str,
    interface_only: bool,
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
) -> Result<CheckVerdict, CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let target = registered_module(graph, module)?;
    let check = ModuleCheck::new(graph, inputs, target, interface_only);
    module_verdict_using(graph, inputs, module, &check, limits, cache, None)
}

fn module_verdict_using(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    module: &str,
    check: &ModuleCheck<'_>,
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
    prepared: Option<CanonicalSyntaxUnit>,
) -> Result<CheckVerdict, CompilationFailure> {
    if let Some(cache) = cache
        && let Some(pending) = validated_acceptance(graph, inputs, check, limits, cache)?
    {
        return Ok(CheckVerdict {
            subject: module.to_owned(),
            outcome: CheckOutcome::Accepted { pending },
            reused: true,
        });
    }
    let mut judged = Vec::new();
    let verdict = recorded_verdict(
        module,
        cache,
        MODULE_VERDICTS,
        (&check.material, &check.reading),
        || match check.run_using(graph, limits, FrontEnd::Active(cache), prepared) {
            Ok(checked) => {
                judged = checked;
                let pending = judged
                    .first()
                    .map(|judged| judged.pending.clone())
                    .unwrap_or_default();
                Ok(CheckOutcome::Accepted { pending })
            }
            Err(failure) if failure.kind() == CompilationFailureKind::Source => {
                module_rejection(graph, check, &failure, limits, cache)
            }
            Err(failure) => Err(failure),
        },
    )?;
    if let Some(cache) = cache
        && !judged.is_empty()
    {
        record_acceptances(graph, inputs, check, &judged, limits, cache);
    }
    Ok(verdict)
}

/// [MOD-8] a rejected module's impact report: one task per failing
/// definition, body or declaration, found by checking the module again with
/// each failing function set aside. A definition whose function the
/// interface declares is removed, leaving that declaration pending as a
/// missing definition's is; a private function's header moves into the
/// interface as a pending private declaration. Callers keep using the
/// written boundary, so the next check reports the next failure. A failure
/// in no function, or a private header the interface cannot state, ends the
/// list, which is then not known to be complete. A syntax rejection already
/// lists every failed segment; those tasks are retained together and no
/// semantic impact walk begins before syntax admission.
fn module_rejection(
    graph: &crate::ModuleGraph,
    check: &ModuleCheck<'_>,
    first: &CompilationFailure,
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
) -> Result<CheckOutcome, CompilationFailure> {
    if matches!(
        first.stage(),
        CompilationStage::Lexing
            | CompilationStage::TerminalClassification
            | CompilationStage::Parsing
    ) {
        return outcome_of(Err(first.clone()), &check.selected);
    }
    let mut texts = check
        .selected
        .iter()
        .map(|input| input.bytes().to_vec())
        .collect::<Vec<_>>();
    let interface = check.selected.iter().position(|input| {
        input.module() == check.target && input.role() == crate::SourceRole::Interface
    });
    // Each current line's line in the record as written, zero for a line
    // this report added: a later failure is reported where the writer sees
    // it, and one in an added declaration is the report's, not the module's.
    let mut origins = texts
        .iter()
        .map(|text| (1..=line_count(text)).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut tasks = Vec::new();
    let mut failure = first.clone();
    let complete = loop {
        let item = failing_item(&failure, &check.selected, &texts);
        let task = impact_task(&failure, &check.selected, item.as_ref());
        tasks.push(as_written(task, &check.selected, &origins));
        let Some((record, range, function)) = item.filter(|(record, _, function)| {
            function.is_some()
                && check.selected[*record].module() == check.target
                && check.selected[*record].role() == crate::SourceRole::Implementation
        }) else {
            break false;
        };
        let (Some(function), Some(interface)) = (function, interface) else {
            break false;
        };
        if !declares_function(&texts[interface], &function) {
            let Some(declaration) =
                pending_declaration(&String::from_utf8_lossy(&texts[record][range.clone()]))
            else {
                break false;
            };
            let text = &mut texts[interface];
            let mut added = line_count(declaration.as_bytes());
            if !text.is_empty() {
                text.push(b'\n');
                added += 1;
            }
            text.extend_from_slice(declaration.as_bytes());
            origins[interface].extend((0..added).map(|_| 0));
        }
        let removal = item_removal(&texts[record], range);
        let first_line =
            usize::try_from(line_count(&texts[record][..removal.start])).unwrap_or(usize::MAX);
        let lines =
            usize::try_from(line_count(&texts[record][removal.clone()])).unwrap_or(usize::MAX);
        let lines = first_line..first_line.saturating_add(lines).min(origins[record].len());
        origins[record].drain(lines);
        texts[record].drain(removal);
        let rechecked = check
            .selected
            .iter()
            .zip(&texts)
            .map(|(input, text)| input.with_bytes(text))
            .collect::<Vec<_>>();
        match with_checked_program_using(
            &rechecked,
            Some(graph.modules()),
            limits,
            FrontEnd::Active(cache),
            |_, _| Ok(()),
        ) {
            Ok(()) => break true,
            Err(next) if next.kind() == CompilationFailureKind::Source => {
                if written_line(next.location().as_ref(), &check.selected, &origins) == Some(0) {
                    break false;
                }
                failure = next;
            }
            Err(next) => return Err(next),
        }
    };
    Ok(CheckOutcome::Rejected {
        rule: first.rule_id().map(str::to_owned),
        failure: first.to_string(),
        diagnostics: first.source_diagnostics(),
        tasks,
        complete,
    })
}

/// The record and top-level item a failure is written in, and the item's
/// function when it is one: in canonical form a top-level item is a run of
/// nonempty lines between empty ones [FORM-2].
fn failing_item(
    failure: &CompilationFailure,
    records: &[SourceInput<'_>],
    texts: &[Vec<u8>],
) -> Option<(usize, core::ops::Range<usize>, Option<String>)> {
    let location = failure.location()?;
    let record = records
        .iter()
        .position(|input| input.display_path() == location.path())?;
    let text = texts.get(record)?;
    let mut starts = vec![0_usize];
    starts.extend(
        text.iter()
            .enumerate()
            .filter(|(_, byte)| **byte == b'\n')
            .map(|(index, _)| index + 1),
    );
    let line = usize::try_from(location.line()).ok()?.checked_sub(1)?;
    let empty = |line: usize| {
        let (Some(&start), end) = (starts.get(line), starts.get(line + 1)) else {
            return true;
        };
        end.map_or(start >= text.len(), |end| end - start <= 1)
    };
    if empty(line) {
        return None;
    }
    let mut first = line;
    while first > 0 && !empty(first - 1) {
        first -= 1;
    }
    let mut last = line;
    while !empty(last + 1) {
        last += 1;
    }
    let start = starts[first];
    let end = starts.get(last + 1).copied().unwrap_or(text.len());
    let header = String::from_utf8_lossy(&text[start..end]);
    let header = header.lines().next().unwrap_or_default();
    let function = header
        .strip_prefix("public ")
        .unwrap_or(header)
        .strip_prefix("fn ")
        .and_then(|rest| rest.split(['(', '<']).next())
        .map(str::to_owned);
    Some((record, start..end, function))
}

/// A location's line in its record as written, from the current line's
/// origin; zero for a line an impact report added.
fn written_line(
    location: Option<&SourceLocation>,
    records: &[SourceInput<'_>],
    origins: &[Vec<u64>],
) -> Option<u64> {
    let location = location?;
    let record = records
        .iter()
        .position(|input| input.display_path() == location.path())?;
    let line = usize::try_from(location.line()).ok()?.checked_sub(1)?;
    origins.get(record)?.get(line).copied()
}

/// A task located where the writer sees it: a check of a record with earlier
/// failing items set aside reports lines of that shorter text.
fn as_written(
    mut task: ImpactTask,
    records: &[SourceInput<'_>],
    origins: &[Vec<u64>],
) -> ImpactTask {
    if let Some(line) = written_line(task.location.as_ref(), records, origins)
        && let Some(location) = &mut task.location
        && line != location.line
    {
        // The rendered record's summary line begins with the location.
        let current = format!("{location}: ");
        location.line = line;
        if let Some(rest) = task.failure.strip_prefix(&current) {
            task.failure = format!("{location}: {rest}");
        }
    }
    task
}

/// The task one failure asks for.
fn impact_task(
    failure: &CompilationFailure,
    records: &[SourceInput<'_>],
    item: Option<&(usize, core::ops::Range<usize>, Option<String>)>,
) -> ImpactTask {
    let function = item.and_then(|(_, _, function)| function.clone());
    let implementation = item
        .is_some_and(|(record, _, _)| records[*record].role() == crate::SourceRole::Implementation);
    let kind = match (implementation, &function) {
        (true, Some(_)) if failure.rule_id() == Some("MOD-7") => TaskKind::Definition,
        (true, Some(_)) => TaskKind::Body,
        _ => TaskKind::Declaration,
    };
    ImpactTask {
        kind,
        function,
        rule: failure.rule_id().map(str::to_owned),
        location: failure.location(),
        failure: failure.render_diagnostic(DiagnosticFormat::Text),
    }
}

/// Whether an interface record declares a function of this name.
fn declares_function(interface: &[u8], function: &str) -> bool {
    String::from_utf8_lossy(interface).lines().any(|line| {
        line.strip_prefix("public ")
            .unwrap_or(line)
            .strip_prefix("fn ")
            .and_then(|rest| rest.strip_prefix(function))
            .is_some_and(|rest| rest.starts_with(['(', '<']))
    })
}

/// A private definition's pending interface declaration: its header and
/// contract, which end at its body, followed by a `doc` entry, in canonical
/// form [FORM-2, MOD-7].
fn pending_declaration(definition: &str) -> Option<String> {
    const DOC: &str = "doc \"Set aside by the impact report while its body fails.\";";
    let mut lines = definition.lines();
    let first = lines.next()?;
    if first.strip_suffix(" contract {").is_some() {
        let mut declaration = format!("{first}\n");
        for line in lines {
            if line == "} {" {
                declaration.push_str(&format!("}} {DOC}\n"));
                return Some(declaration);
            }
            declaration.push_str(line);
            declaration.push('\n');
        }
        return None;
    }
    let header = first.strip_suffix(" {")?;
    Some(format!("{header} {DOC}\n"))
}

/// The number of lines a canonical text holds.
fn line_count(text: &[u8]) -> u64 {
    text.iter().filter(|byte| **byte == b'\n').count() as u64
}

/// The bytes that remove one top-level item with one of the empty lines that
/// separate it from its neighbours, keeping the record canonical: a record
/// left without items is one LF [FORM-2].
fn item_removal(text: &[u8], item: core::ops::Range<usize>) -> core::ops::Range<usize> {
    if item.end < text.len() {
        item.start..item.end + 1
    } else if item.start > 0 {
        item.start - 1..item.end
    } else {
        item.start..item.end.saturating_sub(1)
    }
}

/// One module's check against the interfaces it may name [MOD-8]: the
/// records it reads and the key material of its verdict.
struct ModuleCheck<'input> {
    target: crate::ModuleId,
    selected: Vec<SourceInput<'input>>,
    /// What the verdict depends on, whatever it concludes: every record it
    /// reads, exactly.
    material: Vec<u8>,
    /// What an acceptance depends on beyond its read set: the module's own
    /// records and the graph facts its check reads [MOD-8].
    own: Vec<u8>,
    /// What a rejection depends on beyond `material`.
    reading: Vec<u8>,
}

impl<'input> ModuleCheck<'input> {
    fn new(
        graph: &crate::ModuleGraph,
        inputs: &[SourceInput<'input>],
        target: crate::ModuleId,
        interface_only: bool,
    ) -> Self {
        let selected = module_check_inputs(graph, inputs, target, interface_only);
        let mut modules = graph.dependency_closure(target);
        modules.push(target);
        modules.sort();
        // What every record of this check shares: the check's kind, its
        // module and the graph facts it reads.
        let mut facts = if interface_only {
            b"interface-only\n".to_vec()
        } else {
            b"complete\n".to_vec()
        };
        push_module_line(&mut facts, "module", graph, target);
        push_graph_facts(&mut facts, graph, &modules);
        let mut material = b"module-verdict 2\n".to_vec();
        material.extend_from_slice(&facts);
        push_records(&mut material, graph, &selected);
        let mut own = b"module-acceptance 1\n".to_vec();
        own.extend_from_slice(&facts);
        let own_records = selected
            .iter()
            .copied()
            .filter(|input| input.module() == target)
            .collect::<Vec<_>>();
        push_records(&mut own, graph, &own_records);
        let reading = rejection_reading(graph, &selected);
        Self {
            target,
            selected,
            material,
            own,
            reading,
        }
    }

    /// The pending declarations of an accepted module and what its check
    /// read of other modules, then the same for the interface of every
    /// module of its dependency closure, whose judgments the accepted check
    /// also made; or the check's failure.
    fn run_using(
        &self,
        graph: &crate::ModuleGraph,
        limits: CompilerLimits,
        front: FrontEnd<'_>,
        prepared: Option<CanonicalSyntaxUnit>,
    ) -> Result<Vec<Judged>, CompilationFailure> {
        let continuation = |_: CheckedProgram, resolved: &ResolvedSyntaxUnit| {
            let reads = reads::DeclarationReads::new(resolved);
            Ok(std::iter::once(self.target)
                .chain(graph.dependency_closure(self.target))
                .map(|module| Judged {
                    module,
                    pending: pending_declarations(resolved, module),
                    read: reads
                        .as_ref()
                        .and_then(|reads| reads.read_declarations(module)),
                })
                .collect())
        };
        match prepared {
            Some(canonical) => with_canonical_program_using(
                canonical,
                front.cache().map(|cache| cache as &dyn ProofReceipts),
                continuation,
            ),
            None => with_checked_program_using(
                &self.selected,
                Some(graph.modules()),
                limits,
                front,
                continuation,
            ),
        }
    }

    /// Records an acceptance under the module's own records and graph facts,
    /// with what the check read of other modules: the digest of every
    /// closure module's interface record, and the digest of every
    /// declaration it reached [MOD-8]. Without a read set, or when a
    /// reached declaration has no digest, only the exact record stands.
    fn record_acceptance(
        &self,
        graph: &crate::ModuleGraph,
        pending: &[String],
        read: Option<&ReadSet>,
        limits: CompilerLimits,
        cache: &BuildCache,
    ) {
        let Some(read) = read else {
            return;
        };
        let mut interfaces = Vec::new();
        for module in graph.dependency_closure(self.target) {
            let Some(bytes) = interface_record(&self.selected, module) else {
                return;
            };
            interfaces.push((module_name(graph, module), content_digest(bytes)));
        }
        let mut digests = BTreeMap::new();
        let mut reads = Vec::new();
        for (module, item) in read {
            let parsed = digests.entry(*module).or_insert_with(|| {
                interface_record(&self.selected, *module)
                    .and_then(|bytes| reads::declaration_digests(bytes, limits))
            });
            let Some(digest) = parsed.as_ref().and_then(|parsed| parsed.get(item)) else {
                return;
            };
            reads.push((module_name(graph, *module), item.clone(), *digest));
        }
        let acceptance = Acceptance {
            pending: pending.to_vec(),
            interfaces,
            reads,
        };
        // A failed publication costs only a later recomputation.
        let _ = cache.store(MODULE_VERDICTS, &self.own, &acceptance.encode());
    }
}

/// What one check read of other modules: each reached declaration by its
/// module, role and spelling [MOD-8].
type ReadSet = BTreeSet<(crate::ModuleId, reads::ItemName)>;

/// One module whose records an accepted check judged: its pending
/// declarations and what its records read of other modules.
struct Judged {
    module: crate::ModuleId,
    pending: Vec<String>,
    read: Option<ReadSet>,
}

/// [MOD-8] records the acceptances one accepted check establishes: the
/// checked module's own, and the interface verdict of every module of its
/// closure, since the check judged each of those interfaces against the
/// interfaces of that module's own closure, exactly as its interface check
/// does. A later check whose dependency changed then finds the interface
/// verdicts it needs recorded instead of checking every interface again.
fn record_acceptances(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    check: &ModuleCheck<'_>,
    judged: &[Judged],
    limits: CompilerLimits,
    cache: &BuildCache,
) {
    for (index, judged) in judged.iter().enumerate() {
        let owner;
        let check = if index == 0 {
            check
        } else {
            owner = ModuleCheck::new(graph, inputs, judged.module, true);
            &owner
        };
        check.record_acceptance(graph, &judged.pending, judged.read.as_ref(), limits, cache);
    }
}

/// The interface record of `module` among `inputs`.
fn interface_record<'input>(
    inputs: &[SourceInput<'input>],
    module: crate::ModuleId,
) -> Option<&'input [u8]> {
    inputs
        .iter()
        .find(|input| input.module() == module && input.role() == crate::SourceRole::Interface)
        .map(|input| input.bytes())
}

/// A registered module's qualified name.
fn module_name(graph: &crate::ModuleGraph, module: crate::ModuleId) -> String {
    graph
        .modules()
        .get(module.index())
        .map_or_else(String::new, crate::ModuleRecord::qualified_name)
}

/// A module acceptance recorded with its read set [MOD-8].
struct Acceptance {
    pending: Vec<String>,
    /// Each closure module's interface record digest, when it was read.
    interfaces: Vec<(String, [u8; 32])>,
    /// Each reached declaration: its module, role and spelling, and digest.
    reads: Vec<(String, reads::ItemName, [u8; 32])>,
}

impl Acceptance {
    fn encode(&self) -> Vec<u8> {
        let mut fields = Fields::default();
        fields.push(b"acceptance 1");
        fields.push(self.pending.len().to_string().as_bytes());
        for name in &self.pending {
            fields.push(name.as_bytes());
        }
        fields.push(self.interfaces.len().to_string().as_bytes());
        for (module, digest) in &self.interfaces {
            fields.push(module.as_bytes()).push(digest);
        }
        fields.push(self.reads.len().to_string().as_bytes());
        for (module, (role, spelling), digest) in &self.reads {
            fields
                .push(module.as_bytes())
                .push(role.as_bytes())
                .push(spelling.as_bytes())
                .push(digest);
        }
        fields.into_bytes()
    }

    fn decode(payload: &[u8]) -> Option<Self> {
        let fields = Fields::parse(payload)?;
        let mut fields = fields.into_iter();
        if fields.next()? != b"acceptance 1" {
            return None;
        }
        let count = |fields: &mut std::vec::IntoIter<&[u8]>| -> Option<usize> {
            std::str::from_utf8(fields.next()?).ok()?.parse().ok()
        };
        let text = |field: &[u8]| std::str::from_utf8(field).ok().map(str::to_owned);
        let digest = |field: &[u8]| <[u8; 32]>::try_from(field).ok();
        let mut pending = Vec::new();
        for _ in 0..count(&mut fields)? {
            pending.push(text(fields.next()?)?);
        }
        let mut interfaces = Vec::new();
        for _ in 0..count(&mut fields)? {
            interfaces.push((text(fields.next()?)?, digest(fields.next()?)?));
        }
        let mut reads = Vec::new();
        for _ in 0..count(&mut fields)? {
            let module = text(fields.next()?)?;
            let role = text(fields.next()?)?;
            let spelling = text(fields.next()?)?;
            reads.push((module, (role, spelling), digest(fields.next()?)?));
        }
        fields.next().is_none().then_some(Self {
            pending,
            interfaces,
            reads,
        })
    }
}

/// [MOD-8] the pending declarations of an acceptance a cache recorded for
/// `check`'s own records and graph facts, when it still holds: every
/// closure module's interface record still holds its own judgments, and
/// every declaration the recorded check reached still has the digest it
/// read. Only an interface record whose bytes changed is parsed again, and
/// only a module whose interface or dependency closure changed is checked
/// again, through its own interface verdict.
fn validated_acceptance(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    check: &ModuleCheck<'_>,
    limits: CompilerLimits,
    cache: &BuildCache,
) -> Result<Option<Vec<String>>, CompilationFailure> {
    let Some(recorded) = cache
        .load(MODULE_VERDICTS, &check.own)
        .and_then(|payload| Acceptance::decode(&payload))
    else {
        return Ok(None);
    };
    let closure = graph.dependency_closure(check.target);
    if recorded.interfaces.len() != closure.len() {
        return Ok(None);
    }
    let mut changed = BTreeSet::new();
    for module in &closure {
        let name = module_name(graph, *module);
        let digest = interface_record(&check.selected, *module).map(content_digest);
        let unchanged = recorded
            .interfaces
            .iter()
            .any(|(recorded, recorded_digest)| {
                *recorded == name && Some(*recorded_digest) == digest
            });
        if !unchanged {
            changed.insert(*module);
        }
    }
    if changed.is_empty() {
        return Ok(Some(recorded.pending));
    }
    for module in &closure {
        let affected = changed.contains(module)
            || graph
                .dependency_closure(*module)
                .iter()
                .any(|dependency| changed.contains(dependency));
        if !affected {
            continue;
        }
        let interface = ModuleCheck::new(graph, inputs, *module, true);
        let accepted = if let Some(accepted) = cache.settled(&interface.material) {
            accepted
        } else {
            let verdict = module_verdict(
                graph,
                inputs,
                &module_name(graph, *module),
                true,
                limits,
                Some(cache),
            )?;
            let accepted = matches!(verdict.outcome, CheckOutcome::Accepted { .. });
            cache.settle(&interface.material, accepted);
            accepted
        };
        if !accepted {
            return Ok(None);
        }
    }
    let mut digests = BTreeMap::new();
    for (name, item, digest) in &recorded.reads {
        let Some(module) = graph.module_named(name) else {
            return Ok(None);
        };
        if !changed.contains(&module) {
            continue;
        }
        let parsed = digests.entry(module).or_insert_with(|| {
            interface_record(&check.selected, module)
                .and_then(|bytes| reads::declaration_digests(bytes, limits))
        });
        if parsed.as_ref().and_then(|parsed| parsed.get(item)) != Some(digest) {
            return Ok(None);
        }
    }
    Ok(Some(recorded.pending))
}

/// [MOD-8] a composition holds only while every selected module's own
/// verdict does. Each module is checked against its dependencies' interfaces
/// alone, in row order, reusing an acceptance a cache recorded for exactly
/// its inputs. DIAG-1 admits syntax across all selected records first; the
/// first subsequent rejected module's failure is the composition's.
fn require_module_verdicts(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    modules: &[crate::ModuleId],
    limits: CompilerLimits,
    front: FrontEnd<'_>,
) -> Result<(), CompilationFailure> {
    let cache = front.cache();
    let checks = modules
        .iter()
        .map(|module| ModuleCheck::new(graph, inputs, *module, false))
        .collect::<Vec<_>>();
    let prepared = module_syntax::prepare(graph, inputs, &checks, limits, front)?;
    for (check, canonical) in checks.iter().zip(prepared) {
        if let Some(cache) = cache
            && validated_acceptance(graph, inputs, check, limits, cache)?.is_some()
        {
            continue;
        }
        let reading = content_digest(&check.reading);
        let recorded = cache
            .and_then(|cache| cache.load(MODULE_VERDICTS, &check.material))
            .and_then(|payload| decode_outcome(&payload, &reading));
        if matches!(recorded, Some(CheckOutcome::Accepted { .. })) {
            continue;
        }
        // A rejection is left to a module check, which records it with its
        // impact report; a build needs only its first failure.
        let judged = check.run_using(graph, limits, front, canonical)?;
        if let Some(cache) = cache {
            record_acceptances(graph, inputs, check, &judged, limits, cache);
            let pending = judged
                .first()
                .map(|judged| judged.pending.clone())
                .unwrap_or_default();
            // A failed publication costs only a later recomputation.
            let _ = cache.store(
                MODULE_VERDICTS,
                &check.material,
                &encode_outcome(&CheckOutcome::Accepted { pending }, &reading),
            );
        }
    }
    Ok(())
}

/// A composition check's result as a verdict records it: an acceptance, or a
/// source rejection with one task per diagnostic. Any other failure returns as it is
/// and is never recorded.
fn outcome_of(
    result: Result<Vec<String>, CompilationFailure>,
    records: &[SourceInput<'_>],
) -> Result<CheckOutcome, CompilationFailure> {
    match result {
        Ok(pending) => Ok(CheckOutcome::Accepted { pending }),
        Err(failure) if failure.kind() == CompilationFailureKind::Source => {
            let texts = records
                .iter()
                .map(|input| input.bytes().to_vec())
                .collect::<Vec<_>>();
            let tasks = failure
                .diagnostics()
                .map(|diagnostic| {
                    let item = if matches!(
                        diagnostic.stage(),
                        CompilationStage::Lexing
                            | CompilationStage::TerminalClassification
                            | CompilationStage::Parsing
                    ) {
                        None
                    } else {
                        failing_item(diagnostic, records, &texts)
                    };
                    impact_task(diagnostic, records, item.as_ref())
                })
                .collect();
            Ok(CheckOutcome::Rejected {
                rule: failure.rule_id().map(str::to_owned),
                failure: failure.to_string(),
                diagnostics: failure.source_diagnostics(),
                tasks,
                complete: false,
            })
        }
        Err(failure) => Err(failure),
    }
}

/// The verdict recorded for exactly `material`, or the one `check` computes,
/// which is then recorded. A recorded rejection also needs its exact
/// `reading`.
fn recorded_verdict(
    subject: &str,
    cache: Option<&BuildCache>,
    family: &str,
    (material, reading): (&[u8], &[u8]),
    check: impl FnOnce() -> Result<CheckOutcome, CompilationFailure>,
) -> Result<CheckVerdict, CompilationFailure> {
    let reading = content_digest(reading);
    let recorded = cache
        .and_then(|cache| cache.load(family, material))
        .and_then(|payload| decode_outcome(&payload, &reading));
    if let Some(outcome) = recorded {
        return Ok(CheckVerdict {
            subject: subject.to_owned(),
            outcome,
            reused: true,
        });
    }
    let outcome = check()?;
    if let Some(cache) = cache {
        // A failed publication costs only a later recomputation.
        let _ = cache.store(family, material, &encode_outcome(&outcome, &reading));
    }
    Ok(CheckVerdict {
        subject: subject.to_owned(),
        outcome,
        reused: false,
    })
}

/// [MOD-9] the records an entry's composition reads: every record of its
/// module and of that module's dependency closure. A registered module the
/// entry's module does not depend on is no part of it.
fn composition_inputs<'input>(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'input>],
    module: crate::ModuleId,
) -> (Vec<crate::ModuleId>, Vec<SourceInput<'input>>) {
    let mut modules = graph.dependency_closure(module);
    modules.push(module);
    modules.sort();
    let selected = inputs
        .iter()
        .copied()
        .filter(|input| modules.contains(&input.module()))
        .collect();
    (modules, selected)
}

/// The key material of one entry's composition verdict: the selection and its
/// requirement, the graph facts its modules read, and every record of them,
/// sorted.
fn composition_material(
    family: &str,
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    (modules, selected): (&[crate::ModuleId], &[SourceInput<'_>]),
) -> Vec<u8> {
    let mut material = format!("{family} 2\n").into_bytes();
    push_selection(&mut material, graph, selection);
    push_graph_facts(&mut material, graph, modules);
    push_records(&mut material, graph, selected);
    material
}

/// The lines that name which entry a composition builds.
fn push_selection(material: &mut Vec<u8>, graph: &crate::ModuleGraph, selection: &Selection<'_>) {
    push_module_line(material, "entry-module", graph, selection.module);
    material.extend_from_slice(
        format!(
            "function {}\nno_heap {}\nnamed {}\n",
            selection.name, selection.no_heap, selection.public
        )
        .as_bytes(),
    );
}

/// The lowering options a module is emitted under.
fn push_emission_options(
    material: &mut Vec<u8>,
    overlap: crate::OverlapLowering,
    selection: &Selection<'_>,
) {
    material.extend_from_slice(
        format!("overlap {overlap:?}\nfragments {}\n", selection.fragments).as_bytes(),
    );
}

/// The host toolchain's forms the emitted text depends on.
fn push_toolchain_forms(material: &mut Vec<u8>, toolchain: &crate::toolchain::ToolchainFacts) {
    material.extend_from_slice(
        format!(
            "preserve-none {}\nno-capture {}\ncoro-end {}\ndarwin-stack-probe-helper {}\n",
            toolchain.preserve_none,
            toolchain.no_capture_attribute,
            toolchain.coro_end_result,
            toolchain.darwin_stack_probe_helper,
        )
        .as_bytes(),
    );
}

/// Which program a build of one entry produces, apart from its sources and
/// its host: the entry and the lowering options. The graph's path is no part
/// of it, so one program is the same wherever its graph is read from.
fn entry_program_material(
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    overlap: crate::OverlapLowering,
) -> Vec<u8> {
    let mut material = b"entry-program 1\n".to_vec();
    push_selection(&mut material, graph, selection);
    push_emission_options(&mut material, overlap, selection);
    material
}

/// The identity of the program a module build produces, for the cache slots
/// of its whole-program output and objects: the same for every edit of its
/// sources, and different for another entry or other lowering options.
///
/// # Errors
///
/// Returns the failure [`build_module_entry`] gives for an entry the graph
/// does not have.
pub fn module_program_identity(
    graph: &crate::ModuleGraph,
    entry: ModuleEntry<'_>,
    overlap: crate::OverlapLowering,
    fragments: bool,
) -> Result<[u8; 32], CompilationFailure> {
    let mut selection = entry_selection(graph, entry)?;
    selection.fragments = fragments;
    Ok(content_digest(&entry_program_material(
        graph, &selection, overlap,
    )))
}

/// The identity of the program a source bundle build produces, as
/// [`module_program_identity`] gives it for a module program: the bundle's
/// logical source names and the lowering options.
#[must_use]
pub fn source_bundle_identity(
    logical_paths: &[&str],
    overlap: crate::OverlapLowering,
    fragments: bool,
) -> [u8; 32] {
    let mut material = b"bundle-program 1\n".to_vec();
    for path in logical_paths {
        material.extend_from_slice(path.as_bytes());
        material.push(b'\n');
    }
    material.extend_from_slice(format!("overlap {overlap:?}\nfragments {fragments}\n").as_bytes());
    content_digest(&material)
}

/// The cache family of entry composition verdicts.
const COMPOSITION_VERDICTS: &str = "composition-verdicts";

/// The cache family of entry builds' emitted modules, one record to a slot.
const ENTRY_MODULES: &str = "entry-modules";

/// [MOD-8, MOD-9] checks one entry's composition, stopping before lowering,
/// and reports its verdict: every module of the entry's closure must hold its
/// own verdict, in row order, and then the composition must hold its
/// definitions, instances and the entry's own requirements. With a cache, a
/// verdict recorded for exactly the same composition is reused, and so is
/// each module's. `known` holds complete module verdicts this caller has
/// already computed, which are not computed again.
///
/// # Errors
///
/// Returns a failure that is not a source rejection: an entry naming no
/// graph entry or module, an exhausted limit or a compiler invariant.
pub fn entry_verdict(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    cache: Option<&BuildCache>,
    known: &[CheckVerdict],
) -> Result<CheckVerdict, CompilationFailure> {
    let inputs = &with_library_records(graph, inputs);
    let subject = match entry {
        ModuleEntry::Named(name) => name.to_owned(),
        ModuleEntry::Function { module, function } => format!("{module}::{function}"),
    };
    let selection = entry_selection(graph, entry)?;
    let (modules, selected) = composition_inputs(graph, inputs, selection.module);
    let material = composition_material(
        COMPOSITION_VERDICTS,
        graph,
        &selection,
        (&modules, &selected),
    );
    // Program-wide syntax diagnostics retain the input unit's source ordinals,
    // so even records outside this entry fix their mapping in a cached rejection.
    let mut reading = rejection_reading(graph, inputs);
    // A named entry's rejection quotes where the graph writes it.
    if let Some(place) = selection.written {
        let mut fields = Fields::default();
        fields.push(&place.reading());
        reading.extend_from_slice(b"written ");
        reading.extend_from_slice(&fields.into_bytes());
        reading.push(b'\n');
    }
    // [MOD-8] an acceptance stands while every implementation record is
    // unchanged and every interface record means what it meant: an edited
    // `doc` string decides nothing a composition concludes.
    let acceptance = composition_acceptance(graph, &selection, (&modules, &selected), limits);
    if let Some(cache) = cache
        && cache.load(COMPOSITION_VERDICTS, &acceptance).is_some()
    {
        return Ok(CheckVerdict {
            subject,
            outcome: CheckOutcome::Accepted {
                pending: Vec::new(),
            },
            reused: true,
        });
    }
    let verdict = recorded_verdict(
        &subject,
        cache,
        COMPOSITION_VERDICTS,
        (&material, &reading),
        || {
            // Each module's verdict reads only its own records and its
            // dependencies' interfaces, so the verdicts are independent and
            // run concurrently after program-wide syntax admission. The first
            // later-stage rejection or failure in module order is reported.
            // Every module is checked even after an earlier one rejects,
            // and a panic in any of them propagates.
            let checks = modules
                .iter()
                .map(|module| ModuleCheck::new(graph, inputs, *module, false))
                .collect::<Vec<_>>();
            let prepared = match module_syntax::prepare(
                graph,
                inputs,
                &checks,
                limits,
                FrontEnd::Active(cache),
            ) {
                Ok(prepared) => prepared,
                Err(failure) => return outcome_of(Err(failure), inputs),
            };
            let work = checks
                .iter()
                .zip(prepared.into_iter().map(std::sync::Mutex::new))
                .collect::<Vec<_>>();
            let verdicts = crate::in_parallel(&work, |(check, prepared)| {
                let name = module_name(graph, check.target);
                match known.iter().find(|verdict| verdict.subject == name) {
                    Some(verdict) => Ok(verdict.clone()),
                    None => module_verdict_using(
                        graph,
                        inputs,
                        &name,
                        check,
                        limits,
                        cache,
                        prepared.lock().expect("one owner per prepared module").take(),
                    ),
                }
            });
            for verdict in verdicts {
                let verdict = verdict?;
                if let CheckOutcome::Rejected { .. } = verdict.outcome {
                    return Ok(verdict.outcome);
                }
            }
            outcome_of(
                with_checked_program_using(
                    &selected,
                    Some(graph.modules()),
                    limits,
                    FrontEnd::Active(cache),
                    |checked, resolved| admit_entry(&checked, resolved, &selection),
                )
                .map(|()| Vec::new()),
                &selected,
            )
        },
    )?;
    if let Some(cache) = cache
        && matches!(verdict.outcome, CheckOutcome::Accepted { .. })
    {
        // A failed publication costs only a later recomputation.
        let _ = cache.store(COMPOSITION_VERDICTS, &acceptance, b"accepted");
    }
    Ok(verdict)
}

/// [MOD-8] the key material of an accepted composition: the selection and
/// its requirement, the graph facts its modules read, every implementation
/// record exactly, and every interface record by its text with each `doc`
/// string emptied, which only a reworded `doc` string leaves unchanged. An
/// interface record the syntax stages refuse enters exactly.
fn composition_acceptance(
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    (modules, selected): (&[crate::ModuleId], &[SourceInput<'_>]),
    limits: CompilerLimits,
) -> Vec<u8> {
    let mut material = b"composition-acceptance 2\n".to_vec();
    push_module_line(&mut material, "entry-module", graph, selection.module);
    material.extend_from_slice(
        format!(
            "function {}\nno_heap {}\nnamed {}\n",
            selection.name, selection.no_heap, selection.public
        )
        .as_bytes(),
    );
    push_graph_facts(&mut material, graph, modules);
    let mut records = selected
        .iter()
        .map(|input| {
            let mut fields = Fields::default();
            fields
                .push(module_name(graph, input.module()).as_bytes())
                .push(input.logical_path().as_bytes());
            let meaning = (input.role() == crate::SourceRole::Interface)
                .then(|| reads::record_meaning(input.bytes(), limits))
                .flatten();
            match meaning {
                Some(meaning) => {
                    fields.push(b"interface").push(&meaning);
                }
                None => {
                    fields.push(b"exact").push(input.bytes());
                }
            }
            fields.into_bytes()
        })
        .collect::<Vec<_>>();
    records.sort();
    for record in records {
        material.extend_from_slice(b"record ");
        material.extend_from_slice(&record);
        material.push(b'\n');
    }
    material
}

/// [MOD-8] the interface function declarations of `module` that no
/// implementation record of it defines, in source order.
fn pending_declarations(resolved: &ResolvedSyntaxUnit, module: crate::ModuleId) -> Vec<String> {
    resolved
        .interface_functions()
        .iter()
        .filter(|function| function.definition().is_none())
        .filter_map(|function| resolved.declaration(function.declaration()))
        .filter(|declaration| declaration.module() == Some(module))
        .map(|declaration| declaration.spelling().to_owned())
        .collect()
}

fn push_module_line(
    material: &mut Vec<u8>,
    label: &str,
    graph: &crate::ModuleGraph,
    module: crate::ModuleId,
) {
    let name = graph
        .modules()
        .get(module.index())
        .map_or_else(String::new, crate::ModuleRecord::qualified_name);
    material.extend_from_slice(format!("{label} {name}\n").as_bytes());
}

/// The graph facts a check over `modules` reads whatever it concludes,
/// independent of row and edge order [MOD-1]: each of those modules' direct
/// dependencies, which name permission compares with [MOD-5], and every
/// registered module one path component below one of them, whose last
/// component a top-level declaration of that module may not take [MOD-3],
/// and the bindings of their packages, through which their records name
/// other packages [MOD-11]. An accepted check names only modules among these; which other modules
/// are registered changes only which rejection a check reports, and a
/// rejection's reading covers it. Entries, comments and spacing of the graph
/// file are not among them.
fn push_graph_facts(
    material: &mut Vec<u8>,
    graph: &crate::ModuleGraph,
    modules: &[crate::ModuleId],
) {
    let records = graph.modules();
    let name = |module: &crate::ModuleId| {
        records
            .get(module.index())
            .map_or_else(String::new, crate::ModuleRecord::qualified_name)
    };
    let mut edges = modules
        .iter()
        .map(|module| {
            let mut dependencies = records
                .get(module.index())
                .map_or(&[][..], crate::ModuleRecord::dependencies)
                .iter()
                .map(name)
                .collect::<Vec<_>>();
            dependencies.sort();
            (name(module), dependencies)
        })
        .collect::<Vec<_>>();
    edges.sort();
    for (module, dependencies) in &edges {
        material.extend_from_slice(format!("edges {module}:").as_bytes());
        for dependency in dependencies {
            material.push(b' ');
            material.extend_from_slice(dependency.as_bytes());
        }
        material.push(b'\n');
    }
    // A child is registered in its parent's package: a program module never
    // sits below a standard library module, nor one below a program module
    // [MOD-10].
    let mut children = records
        .iter()
        .filter(|record| {
            record.path().split_last().is_some_and(|(_, parent)| {
                modules.iter().any(|module| {
                    records
                        .get(module.index())
                        .is_some_and(|candidate| candidate.is_at(record.package(), parent))
                })
            })
        })
        .map(crate::ModuleRecord::qualified_name)
        .collect::<Vec<_>>();
    children.sort();
    material.extend_from_slice(b"children");
    for child in &children {
        material.push(b' ');
        material.extend_from_slice(child.as_bytes());
    }
    material.push(b'\n');
    // [MOD-11] a module's records name packages through its package's
    // bindings, so a renamed or retargeted binding changes what they mean
    // even when no edge or record byte changes.
    let qualifier = |package: crate::Package| {
        records
            .iter()
            .find(|record| record.package() == package)
            .map_or_else(String::new, |record| record.qualifier().to_owned())
    };
    let mut bindings = modules
        .iter()
        .filter_map(|module| records.get(module.index()))
        .filter(|record| !record.bindings().is_empty())
        .map(|record| {
            let mut line = format!("bindings {}:", record.qualified_name());
            for (name, package) in record.bindings() {
                line.push_str(&format!(" {name}={}", qualifier(*package)));
            }
            line
        })
        .collect::<Vec<_>>();
    bindings.sort();
    for line in &bindings {
        material.extend_from_slice(line.as_bytes());
        material.push(b'\n');
    }
}

/// What a rejection depends on beyond the key material: every registered
/// module in row order, the order in which the check reads its records,
/// which selects the first of several defects it reports [DIAG-1], and the
/// name each record is shown by, which the rejection prints. An acceptance
/// prints nothing, so a graph built under another spelling of its paths
/// reuses it, and a rejection is checked again so that its diagnostic names
/// the paths this invocation wrote.
fn rejection_reading(graph: &crate::ModuleGraph, inputs: &[SourceInput<'_>]) -> Vec<u8> {
    let mut reading = b"registered".to_vec();
    for module in graph.modules() {
        reading.push(b' ');
        reading.extend_from_slice(module.qualified_name().as_bytes());
    }
    reading.push(b'\n');
    for input in inputs {
        let module = graph
            .modules()
            .get(input.module().index())
            .map_or_else(String::new, crate::ModuleRecord::qualified_name);
        let mut fields = Fields::default();
        fields
            .push(module.as_bytes())
            .push(input.logical_path().as_bytes())
            .push(input.display_path().as_bytes());
        reading.extend_from_slice(&fields.into_bytes());
        reading.push(b'\n');
    }
    reading
}

/// Each record a check reads, sorted by its encoding, which a read order
/// changes only through a rejection's reading: its module, role, logical name
/// and bytes. The name a diagnostic prints for a record follows the
/// invocation's spelling of its path, so it is no part of a record's
/// identity; a rejection's reading carries it [`rejection_reading`].
fn push_records(material: &mut Vec<u8>, graph: &crate::ModuleGraph, inputs: &[SourceInput<'_>]) {
    let mut records = inputs
        .iter()
        .map(|input| {
            let module = graph
                .modules()
                .get(input.module().index())
                .map_or_else(String::new, crate::ModuleRecord::qualified_name);
            let role = match input.role() {
                crate::SourceRole::Interface => "interface",
                crate::SourceRole::Implementation => "implementation",
            };
            let mut fields = Fields::default();
            fields
                .push(module.as_bytes())
                .push(role.as_bytes())
                .push(input.logical_path().as_bytes())
                .push(input.bytes());
            fields.into_bytes()
        })
        .collect::<Vec<_>>();
    records.sort();
    for record in records {
        material.extend_from_slice(b"record ");
        material.extend_from_slice(&record);
        material.push(b'\n');
    }
}

/// A recorded outcome; a rejection carries the digest of its reading.
fn encode_outcome(outcome: &CheckOutcome, reading: &[u8]) -> Vec<u8> {
    let mut fields = Fields::default();
    match outcome {
        CheckOutcome::Accepted { pending } => {
            fields.push(b"accepted");
            for name in pending {
                fields.push(name.as_bytes());
            }
        }
        CheckOutcome::Rejected {
            rule,
            failure,
            diagnostics,
            tasks,
            complete,
        } => {
            fields
                .push(b"rejected-diagnostics")
                .push(rule.as_deref().unwrap_or_default().as_bytes())
                .push(failure.as_bytes())
                .push(reading)
                .push(if *complete { b"complete" } else { b"partial" })
                .push(&encode_diagnostics(diagnostics));
            for task in tasks {
                let (path, line, column) = task.location.as_ref().map_or_else(
                    || (String::new(), String::new(), String::new()),
                    |location| {
                        (
                            location.path.clone(),
                            location.line.to_string(),
                            location.column.to_string(),
                        )
                    },
                );
                fields
                    .push(task.kind.name().as_bytes())
                    .push(task.function.as_deref().unwrap_or_default().as_bytes())
                    .push(task.rule.as_deref().unwrap_or_default().as_bytes())
                    .push(path.as_bytes())
                    .push(line.as_bytes())
                    .push(column.as_bytes())
                    .push(task.failure.as_bytes());
            }
        }
    }
    fields.into_bytes()
}

/// Nested length-prefixed fields retain each diagnostic independently of prose.
fn encode_diagnostics(diagnostics: &[SourceDiagnostic]) -> Vec<u8> {
    let mut records = Fields::default();
    for diagnostic in diagnostics {
        let mut fields = Fields::default();
        fields.push(diagnostic.rule.as_bytes());
        let mut coordinate = Fields::default();
        if let Some(at) = diagnostic.coordinate {
            coordinate
                .push(at.source().ordinal().to_string().as_bytes())
                .push(at.start().value().to_string().as_bytes())
                .push(at.end().value().to_string().as_bytes());
        }
        fields.push(&coordinate.into_bytes());
        match &diagnostic.expected {
            None => {
                fields.push(b"none");
            }
            Some(expected) => {
                fields.push(b"expected");
                for terminal in expected {
                    fields.push(terminal.as_bytes());
                }
            }
        }
        records.push(&fields.into_bytes());
    }
    records.into_bytes()
}

fn decode_diagnostics(payload: &[u8]) -> Option<Vec<SourceDiagnostic>> {
    let records = Fields::parse(payload)?;
    if records.is_empty() {
        return None;
    }
    records
        .iter()
        .map(|record| {
            let fields = Fields::parse(record)?;
            let [rule, coordinate, expectation, terminals @ ..] = fields.as_slice() else {
                return None;
            };
            let rule = std::str::from_utf8(rule).ok()?.to_owned();
            if rule.is_empty() {
                return None;
            }
            let coordinates = Fields::parse(coordinate)?;
            let coordinate = match coordinates.as_slice() {
                [] => None,
                [source, start, end] => {
                    let source = std::str::from_utf8(source).ok()?.parse().ok()?;
                    let start = std::str::from_utf8(start).ok()?.parse().ok()?;
                    let end = std::str::from_utf8(end).ok()?.parse().ok()?;
                    if start > end {
                        return None;
                    }
                    Some(crate::SyntaxCoordinate::new(
                        crate::SourceId::from_ordinal(source),
                        crate::ByteOffset::new(start),
                        crate::ByteOffset::new(end),
                    ))
                }
                _ => return None,
            };
            let expected = match *expectation {
                b"none" if terminals.is_empty() => None,
                b"expected" => Some(
                    terminals
                        .iter()
                        .map(|terminal| std::str::from_utf8(terminal).ok().map(str::to_owned))
                        .collect::<Option<Vec<_>>>()?,
                ),
                _ => return None,
            };
            Some(SourceDiagnostic {
                rule,
                coordinate,
                expected,
            })
        })
        .collect()
}

/// A recorded outcome, or `None` when the payload is malformed or records a
/// rejection read in another way than `reading`.
fn decode_outcome(payload: &[u8], reading: &[u8]) -> Option<CheckOutcome> {
    let fields = Fields::parse(payload)?;
    let text = |field: &[u8]| String::from_utf8(field.to_vec()).ok();
    match fields.as_slice() {
        [b"accepted", pending @ ..] => Some(CheckOutcome::Accepted {
            pending: pending
                .iter()
                .map(|name| text(name))
                .collect::<Option<Vec<_>>>()?,
        }),
        [b"rejected-diagnostics", rule, failure, recorded, complete, diagnostics, tasks @ ..]
            if *recorded == reading && tasks.len() % 7 == 0 =>
        {
            let optional = |field: &[u8]| (!field.is_empty()).then(|| text(field)).flatten();
            let tasks = tasks
                .chunks(7)
                .map(|task| {
                    let [kind, function, rule, path, line, column, failure] = task else {
                        return None;
                    };
                    let location = if path.is_empty() {
                        None
                    } else {
                        Some(SourceLocation {
                            path: text(path)?,
                            line: text(line)?.parse().ok()?,
                            column: text(column)?.parse().ok()?,
                        })
                    };
                    Some(ImpactTask {
                        kind: TaskKind::named(kind)?,
                        function: optional(function),
                        rule: optional(rule),
                        location,
                        failure: text(failure)?,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(CheckOutcome::Rejected {
                rule: optional(rule),
                failure: text(failure)?,
                diagnostics: decode_diagnostics(diagnostics)?,
                tasks,
                complete: *complete == b"complete",
            })
        }
        _ => None,
    }
}

/// [MOD-8, MOD-9] checks one entry's composition, stopping before lowering:
/// every module of the entry's closure holds its own verdict, in row order,
/// and then the composition admits the entry.
pub fn check_module_entry(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
) -> Result<(), CompilationFailure> {
    check_module_entry_under(graph, inputs, entry, limits, crate::RuleSet::Active)
}

/// The function a module program entry names [MOD-9].
fn entry_selection<'graph>(
    graph: &'graph crate::ModuleGraph,
    entry: ModuleEntry<'graph>,
) -> Result<Selection<'graph>, CompilationFailure> {
    let invocation = |detail: String| {
        CompilationFailure::new(
            CompilationStage::ModuleGraph,
            CompilationFailureKind::Invocation,
            detail,
        )
    };
    Ok(match entry {
        ModuleEntry::Named(name) => {
            let entry = graph
                .entry(name)
                .ok_or_else(|| invocation(format!("the graph has no entry named `{name}`")))?;
            Selection {
                module: entry.module(),
                name: entry.function(),
                no_heap: entry.no_heap(),
                public: true,
                written: entry.written(),
                fragments: false,
                report_comparison: false,
            }
        }
        ModuleEntry::Function { module, function } => Selection {
            module: graph
                .module_named(module)
                .ok_or_else(|| invocation(format!("the graph registers no module `{module}`")))?,
            name: function,
            no_heap: false,
            public: false,
            written: None,
            fragments: false,
            report_comparison: false,
        },
    })
}

/// Compiles a module program for one named or unnamed entry to textual LLVM
/// [MOD-9, PROG-3].
pub fn compile_module_program(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<LlvmModule, CompilationFailure> {
    build_module_entry(graph, inputs, entry, limits, overlap, None).map(|(module, _)| module)
}

/// [`compile_module_program`] plus the permission ledger of that entry's
/// compilation, as [`compile_with_permission_ledger`] reports it for a source
/// bundle. The ledger is developer output: this path reads and writes no
/// build cache, so every line comes from this compilation.
pub fn compile_module_program_with_permission_ledger(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
) -> Result<(LlvmModule, Vec<String>), CompilationFailure> {
    build_module_entry_for_emission(graph, inputs, entry, limits, overlap, None, false)
        .map(|(module, ledger, _)| (module, ledger))
}

/// Compiles one entry's composition to textual LLVM [MOD-9, PROG-3], reusing
/// the module a cache recorded for exactly the same composition, lowering
/// options, host toolchain forms and compiler, and reporting whether it did.
/// Only a successful build is recorded.
///
/// # Errors
///
/// Returns the build's failure, which no cache record ever stands in for.
pub fn build_module_entry(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    cache: Option<&BuildCache>,
) -> Result<(LlvmModule, bool), CompilationFailure> {
    build_module_entry_for_emission(graph, inputs, entry, limits, overlap, cache, false)
        .map(|(module, _, reused)| (module, reused))
}

/// Builds one composition with the emission mode selected before layout.
/// Fragment builds use tag-and-table dispatch; the mode enters the module key.
///
/// A recorded module is reused when every record of the composition is the
/// record it was built from, byte for byte, and then no module verdict runs:
/// only a build that composed is recorded. A record whose bytes differ keeps
/// the module only after every module verdict holds and the record means what
/// the recorded one meant, which is its text with every `doc` string emptied
/// [`entry_records`]; a reworded `doc` string leaves the emitted module as it
/// was, since lowering reads no documentation and a documentation entry ends
/// its line [FORM-2].
///
/// # Errors
/// Returns the same compilation failures as [`build_module_entry`].
pub fn build_module_entry_for_emission(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    cache: Option<&BuildCache>,
    fragments: bool,
) -> Result<(LlvmModule, Vec<String>, bool), CompilationFailure> {
    build_module_entry_reporting(graph, inputs, entry, limits, overlap, cache, fragments, false)
        .map(|(reported, reused)| (reported.module, reported.ledger, reused))
}

/// [`build_module_entry_for_emission`] with everything the build reported;
/// a reused module reports nothing. With `report_comparison`, the build
/// reports how the rewrites compare with the lowering where they disagree
/// instead of stopping there.
#[allow(clippy::too_many_arguments)]
fn build_module_entry_reporting(
    graph: &crate::ModuleGraph,
    inputs: &[SourceInput<'_>],
    entry: ModuleEntry<'_>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    cache: Option<&BuildCache>,
    fragments: bool,
    report_comparison: bool,
) -> Result<(Reported, bool), CompilationFailure> {
    let reused = |module| Reported {
        module,
        ledger: Vec::new(),
        commented: false,
        comparison: Vec::new(),
    };
    let inputs = &with_library_records(graph, inputs);
    let mut selection = entry_selection(graph, entry)?;
    selection.fragments = fragments;
    selection.report_comparison = report_comparison;
    let (modules, selected) = composition_inputs(graph, inputs, selection.module);
    crate::toolchain::prepare_toolchain().map_err(CompilationFailure::toolchain)?;
    let material = entry_module_material(
        graph,
        &selection,
        &modules,
        overlap,
        crate::toolchain::facts(),
    );
    let slot = entry_module_slot(graph, &selection, overlap, crate::toolchain::facts());
    let current = entry_records::read(graph, &selected);
    let recorded = cache
        .and_then(|cache| cache.load_slot(ENTRY_MODULES, &slot, &material))
        .and_then(entry_records::Recorded::decode);
    let mut verdicts_held = false;
    if let Some(recorded) = &recorded {
        match recorded.table().compare(&current) {
            entry_records::Comparison::Same => {
                if let Some(module) = recorded.module(&selected, graph.modules()) {
                    return Ok((reused(module), true));
                }
            }
            entry_records::Comparison::Changed(changed) => {
                require_module_verdicts(graph, inputs, &modules, limits, FrontEnd::Active(cache))?;
                verdicts_held = true;
                if let Some(cache) = cache
                    && recorded
                        .table()
                        .means_the_same(&changed, &selected, cache)
                    && let Some(module) = recorded.module(&selected, graph.modules())
                {
                    // The next build of these records takes the first branch.
                    let table = entry_records::RecordTable::build(
                        &current,
                        &selected,
                        Some(recorded.table()),
                        Some(cache),
                        false,
                    );
                    let _ = entry_records::Recorded::store(
                        cache,
                        &slot,
                        &material,
                        &table,
                        recorded.module_bytes(),
                    );
                    return Ok((reused(module), true));
                }
            }
            entry_records::Comparison::Different => {}
        }
    }
    if !verdicts_held {
        require_module_verdicts(graph, inputs, &modules, limits, FrontEnd::Active(cache))?;
    }
    let reported = compile_selected(
        &selected,
        Some(graph.modules()),
        limits,
        overlap,
        &selection,
        FrontEnd::Active(cache),
    )?;
    if let Some(cache) = cache {
        let table = entry_records::RecordTable::build(
            &current,
            &selected,
            recorded.as_ref().map(entry_records::Recorded::table),
            Some(cache),
            reported.commented,
        );
        // A failed publication costs only a later rebuild.
        let _ = entry_records::Recorded::store(
            cache,
            &slot,
            &material,
            &table,
            &reported.module.encode(),
        );
    }
    Ok((reported, false))
}

/// Emitted modules depend on the runtime host's LLVM forms as well as the
/// composition. A compiler moved to another host, or run after a clang
/// upgrade, must not reuse text containing forms only the previous host took.
/// Source verdicts and proof receipts do not depend on these emission facts.
/// The handler layout plan is a deterministic function of this complete
/// composition, compiler, target/host facts and emission mode; no separately
/// supplied plan exists yet. Fragment plan inputs must join this key when
/// cross-fragment handler binding is added.
///
/// The key holds no source record: the module's record carries the table of
/// records it was built from [`entry_records`], which tells an unchanged
/// composition from an edited one.
fn entry_module_material(
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    modules: &[crate::ModuleId],
    overlap: crate::OverlapLowering,
    toolchain: &crate::toolchain::ToolchainFacts,
) -> Vec<u8> {
    let mut material = format!("{ENTRY_MODULES} 3\n").into_bytes();
    push_selection(&mut material, graph, selection);
    push_graph_facts(&mut material, graph, modules);
    push_emission_options(&mut material, overlap, selection);
    push_toolchain_forms(&mut material, toolchain);
    material
}

/// The cache slot of an entry's emitted module: everything its key material
/// holds except the graph facts the composition read, so every edit of one
/// program, built the same way, addresses the same slot.
fn entry_module_slot(
    graph: &crate::ModuleGraph,
    selection: &Selection<'_>,
    overlap: crate::OverlapLowering,
    toolchain: &crate::toolchain::ToolchainFacts,
) -> Vec<u8> {
    let mut slot = entry_program_material(graph, selection, overlap);
    push_toolchain_forms(&mut slot, toolchain);
    slot
}

/// One compilation's module and the developer-channel text it produced.
struct Reported {
    module: LlvmModule,
    ledger: Vec<String>,
    /// The module quotes a rejection of the executable caller in a comment,
    /// with byte offsets and a line of source, so it holds for exactly the
    /// bytes it was built from.
    commented: bool,
    /// How the rewrites compared with the lowering, in a compiler with debug
    /// assertions ([`lowering_comparison`]).
    comparison: Vec<String>,
}

/// The one compilation path, returning the module and the developer-channel
/// permission ledger it produced. Every public entry point above is a
/// projection of this function; there is no second pipeline. With
/// `report_comparison`, it reports how the rewrites compare with the
/// lowering where they disagree instead of stopping there.
fn compile_reporting(
    inputs: &[SourceInput<'_>],
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    report_comparison: bool,
) -> Result<Reported, CompilationFailure> {
    compile_selected(
        inputs,
        None,
        limits,
        overlap,
        &Selection {
            module: crate::ModuleId::BUNDLE_ROOT,
            name: "main",
            no_heap: false,
            public: false,
            written: None,
            fragments: false,
            report_comparison,
        },
        FrontEnd::Active(None),
    )
}

/// The function one invocation runs [PROG-3]: a source bundle's `main`, or a
/// module program's named or unnamed entry [MOD-9].
struct Selection<'a> {
    module: crate::ModuleId,
    name: &'a str,
    /// The entry states the no-heap requirement [STOR-8].
    no_heap: bool,
    /// A named entry, which must select a public function [MOD-9].
    public: bool,
    /// Where a named entry is written in the graph record.
    written: Option<&'a Place>,
    /// A fragment link must retain enum layouts independent of other bodies.
    fragments: bool,
    /// The build reports how the rewrites from the analysis phase compare
    /// with the lowering where they disagree, instead of stopping there
    /// (#526).
    report_comparison: bool,
}

impl<'a> Selection<'a> {
    const fn request(&self) -> EntryRequest<'a> {
        EntryRequest {
            module: self.module,
            name: self.name,
            public: self.public,
            no_heap: self.no_heap,
        }
    }
}

/// A rejection an entry's composition finds in its checked closure, beyond
/// the module verdicts it requires first [MOD-8, MOD-9, STOR-8].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CompositionIssue {
    /// An interface declares this function and no implementation record of
    /// its module defines it yet: the module checks, but no entry composes
    /// until the definition exists [MOD-8].
    PendingDeclaration { declaration: String },
    /// The entry names no ordinary nongeneric function of its module [MOD-9].
    EntryFunctionMissing { function: String },
    /// A named entry runs a public function, and this one is private to its
    /// module [MOD-9].
    EntryFunctionPrivate { function: String },
    /// The entry states `no_heap`, and its execution closure requires the
    /// heap along this call path, each function named by its module's path;
    /// the last one introduces the requirement by allocating or by holding a
    /// `Box` or runtime-capacity value [STOR-8].
    HeapInClosure { path: Vec<String> },
}

fn compile_selected(
    inputs: &[SourceInput<'_>],
    modules: Option<&[crate::ModuleRecord]>,
    limits: CompilerLimits,
    overlap: crate::OverlapLowering,
    selection: &Selection<'_>,
    front: FrontEnd<'_>,
) -> Result<Reported, CompilationFailure> {
    with_checked_program_using(inputs, modules, limits, front, |checked, resolved| {
        if modules.is_some() {
            admit_entry(&checked, resolved, selection)?;
        }
        lower_selected(
            inputs,
            (modules, limits, overlap, front),
            selection,
            resolved,
            checked,
        )
    })
}

/// Locates and renders an entry's composition rejection [MOD-8, MOD-9,
/// STOR-8]; the checked program makes the judgment.
fn admit_entry(
    checked: &CheckedProgram,
    resolved: &ResolvedSyntaxUnit,
    selection: &Selection<'_>,
) -> Result<(), CompilationFailure> {
    let Err(rejection) = checked.admit_entry(resolved, selection.request()) else {
        return Ok(());
    };
    let bundle = resolved.syntax().classified_bundle().source_bundle();
    let rule = rejection.rule();
    // A named entry's rejection is located at its `entry_decl` in the graph
    // record; an unnamed entry is written only in the build's selection.
    let at_entry = |issue: CompositionIssue| {
        CompilationFailure::composition(rule, &issue, bundle, selection.written.cloned())
    };
    let at_declaration = |issue: CompositionIssue, declaration: &crate::DeclarationRecord| {
        CompilationFailure::at_source(
            CompilationStage::Semantics,
            rule,
            &issue,
            bundle,
            declaration.origin().coordinate(),
            Anchor::Start,
        )
    };
    Err(match rejection {
        EntryRejection::PendingDeclaration(declaration) => at_declaration(
            CompositionIssue::PendingDeclaration {
                declaration: declaration.spelling().to_owned(),
            },
            declaration,
        ),
        EntryRejection::FunctionMissing => at_entry(CompositionIssue::EntryFunctionMissing {
            function: selection.name.to_owned(),
        }),
        EntryRejection::FunctionPrivate => at_entry(CompositionIssue::EntryFunctionPrivate {
            function: selection.name.to_owned(),
        }),
        EntryRejection::HeapInClosure { path, introducer } => {
            // The path names each function by its module's path and its
            // source name; an instance keeps its template's name, since the
            // walk passes through it with its supplied actuals.
            let names = path
                .iter()
                .filter_map(|id| checked.data.functions.get(id.0 as usize))
                .map(|function| match bundle.module(function.module) {
                    Some(module) => format!("{}::{}", module.qualified_name(), function.name),
                    None => function.name.clone(),
                })
                .collect::<Vec<_>>();
            let issue = CompositionIssue::HeapInClosure { path: names };
            match introducer {
                Some(declaration) => at_declaration(issue, declaration),
                None => CompilationFailure::composition(rule, &issue, bundle, None),
            }
        }
    })
}

/// The grammar start a formatting request derives, independent of source
/// names and diagnostic display paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FormatGrammar {
    /// The `program` start for one ordered source compilation unit.
    Program,
    /// The `graph_file` start for exactly one module graph record.
    Graph,
}

/// Computes every input record's exact FORM-2 rendering without checking
/// canonical layout, resolution, types, ownership or other semantic rules.
///
/// With [`FormatGrammar::Program`], source records form one compilation unit
/// in input order, without compiler-owned prelude or library records. With
/// [`FormatGrammar::Graph`], exactly one record takes the module graph start.
/// The grammar does not depend on logical paths or display paths. Returned
/// source identities are the zero-based input ordinals, and results retain
/// that order. No partial result escapes when any syntax stage or rendering
/// fails; lexical and grammar failures use the ordinary compiler diagnostics.
///
/// This is the shared entry point for tools that need canonical bytes,
/// including formatting requests. It neither writes files nor treats the
/// rendered bytes as a semantic acceptance verdict.
pub fn canonical_format(
    inputs: &[SourceInput<'_>],
    grammar: FormatGrammar,
    limits: CompilerLimits,
) -> Result<Vec<RenderedSource>, CompilationFailure> {
    let bundle = SourceBundle::with_limits(inputs, limits.source)
        .map_err(CompilationFailure::source_envelope)?;
    let graph = grammar == FormatGrammar::Graph;
    if graph && inputs.len() != 1 {
        return Err(CompilationFailure::new(
            CompilationStage::SourceEnvelope,
            CompilationFailureKind::Invocation,
            "graph formatting requires exactly one source record",
        ));
    }
    let finalized = finalized_syntax(&bundle, limits, graph)?;
    match render_canonical(&finalized, limits.canonical) {
        RenderOutcome::Complete(sources) => Ok(sources),
        RenderOutcome::ResourceFailure(failure) => Err(CompilationFailure::new(
            CompilationStage::CanonicalSource,
            CompilationFailureKind::Resource,
            failure,
        )),
        RenderOutcome::CompilerFailure(failure) => Err(CompilationFailure::new(
            CompilationStage::CanonicalSource,
            CompilationFailureKind::Compiler,
            failure,
        )),
    }
}

/// Runs the syntax stages a formatting request shares with checking, through
/// finalization and not the FORM-2 audit, so a rejection is the one `--check`
/// reports and a layout fault, which only the audit refuses, is rendered away.
fn finalized_syntax(
    bundle: &SourceBundle,
    limits: CompilerLimits,
    graph: bool,
) -> Result<crate::FinalizedBundle, CompilationFailure> {
    let parsed = segment_syntax(bundle, limits, graph)??;
    finalize_syntax(parsed, limits)
}

/// Runs the syntax stages over one bundle, from raw lexical formation through
/// the canonical [FORM-2] audit, and returns the canonical unit, which owns
/// every stage's result. A module graph file takes the `graph_file` start and
/// every source bundle the `program` start [GRAM-2, MOD-1]; the stages are
/// otherwise one path.
fn canonical_syntax(
    bundle: &SourceBundle,
    limits: CompilerLimits,
    graph: bool,
) -> Result<CanonicalSyntaxUnit, CompilationFailure> {
    let parsed = segment_syntax(bundle, limits, graph)??;
    finish_syntax(bundle, parsed, limits)
}

/// Establishes segment admission while retaining the complete derivation,
/// whose failure is selected only after every segment has been judged.
fn segment_syntax(
    bundle: &SourceBundle,
    limits: CompilerLimits,
    graph: bool,
) -> Result<Result<crate::ParsedBundle, CompilationFailure>, CompilationFailure> {
    let parsed = derive_syntax(bundle, limits, graph, false);
    if !parsed
        .as_ref()
        .is_ok_and(|parsed| segments::aligns(bundle, parsed, graph))
    {
        // Whole-source success alone cannot establish segment success: a raw
        // boundary may split a noncanonical declaration. Whole-source failure
        // likewise cannot select a diagnostic before the independent segments.
        segments::check(bundle, limits, graph)?;
    }
    Ok(parsed)
}

fn derive_syntax(
    bundle: &SourceBundle,
    limits: CompilerLimits,
    graph: bool,
    graph_segment: bool,
) -> Result<crate::ParsedBundle, CompilationFailure> {
    let lexed = match lex(bundle, limits.lexer) {
        LexOutcome::Complete(complete) => complete,
        LexOutcome::SourceIssue(issue) => {
            let span = issue.span();
            return Err(CompilationFailure::at_source(
                CompilationStage::Lexing,
                issue.kind().rule_id(),
                &issue,
                bundle,
                crate::SyntaxCoordinate::new(span.source(), span.start(), span.end()),
                Anchor::Start,
            ));
        }
        LexOutcome::ResourceFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::Lexing,
                CompilationFailureKind::Resource,
                failure,
            ));
        }
        LexOutcome::CompilerFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::Lexing,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    let classified = match classify_terminals(&lexed, ACTIVE_KERNEL_SPEC_HASH, limits.terminals) {
        TerminalOutcome::Complete(complete) => complete,
        TerminalOutcome::SourceIssue(issue) => {
            let token = issue.token();
            return Err(CompilationFailure::at_source(
                CompilationStage::TerminalClassification,
                issue.owner().id(),
                &issue,
                bundle,
                crate::SyntaxCoordinate::new(token.source(), token.start(), token.end()),
                Anchor::Start,
            ));
        }
        TerminalOutcome::ResourceFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::TerminalClassification,
                CompilationFailureKind::Resource,
                failure,
            ));
        }
        TerminalOutcome::InvocationFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::TerminalClassification,
                CompilationFailureKind::Invocation,
                failure,
            ));
        }
        TerminalOutcome::CompilerFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::TerminalClassification,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    let parsed = match if graph_segment {
        crate::syntax::parse_graph_segment(classified, limits.parser)
    } else if graph {
        parse_graph(classified, limits.parser)
    } else {
        parse(classified, limits.parser)
    } {
        ParseOutcome::Complete(complete) => complete,
        ParseOutcome::SourceIssue(issue) => {
            return Err(CompilationFailure::at_source(
                CompilationStage::Parsing,
                issue.rule().id(),
                &issue,
                bundle,
                issue.coordinate(),
                Anchor::Start,
            ));
        }
        ParseOutcome::ResourceFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::Parsing,
                CompilationFailureKind::Resource,
                failure,
            ));
        }
        ParseOutcome::InvocationFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::Parsing,
                CompilationFailureKind::Invocation,
                failure,
            ));
        }
        ParseOutcome::CompilerFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::Parsing,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    Ok(parsed)
}

/// Finalizes a complete derivation, the point where the canonical unit's
/// audit and the formatting request's rendering part ways.
fn finalize_syntax(
    parsed: crate::ParsedBundle,
    limits: CompilerLimits,
) -> Result<crate::FinalizedBundle, CompilationFailure> {
    match finalize(parsed, limits.finalizer) {
        FinalizeOutcome::Complete(complete) => Ok(*complete),
        FinalizeOutcome::ResourceFailure(failure) => Err(CompilationFailure::new(
            CompilationStage::Finalization,
            CompilationFailureKind::Resource,
            failure,
        )),
        FinalizeOutcome::CompilerFailure(failure) => Err(CompilationFailure::new(
            CompilationStage::Finalization,
            CompilationFailureKind::Compiler,
            failure,
        )),
    }
}

fn finish_syntax(
    bundle: &SourceBundle,
    parsed: crate::ParsedBundle,
    limits: CompilerLimits,
) -> Result<CanonicalSyntaxUnit, CompilationFailure> {
    let finalized = finalize_syntax(parsed, limits)?;
    let canonical = match audit_canonical(finalized, limits.canonical) {
        CanonicalOutcome::Complete(complete) => complete,
        CanonicalOutcome::SourceIssue(issue) => {
            // FORM-2's coordinate is the trivia gap between two terminals, not
            // a written construct, so the reader is anchored inside the gap
            // rather than at its first byte.
            return Err(CompilationFailure::at_source(
                CompilationStage::CanonicalSource,
                issue.rule().id(),
                &issue,
                bundle,
                issue.location().coordinate(),
                Anchor::LastLineOfGap,
            ));
        }
        CanonicalOutcome::ResourceFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::CanonicalSource,
                CompilationFailureKind::Resource,
                failure,
            ));
        }
        CanonicalOutcome::CompilerFailure(failure) => {
            return Err(CompilationFailure::new(
                CompilationStage::CanonicalSource,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    Ok(canonical)
}

/// Runs the one source front end and hands its checked program, with the
/// resolved unit it was checked over, to one projection. Both `check` and
/// `compile` enter here; neither reconstructs a source verdict.
fn with_checked_program<T, F>(
    inputs: &[SourceInput<'_>],
    modules: Option<&[crate::ModuleRecord]>,
    limits: CompilerLimits,
    continuation: F,
) -> Result<T, CompilationFailure>
where
    F: FnOnce(CheckedProgram, &ResolvedSyntaxUnit) -> Result<T, CompilationFailure>,
{
    with_checked_program_using(inputs, modules, limits, FrontEnd::Active(None), continuation)
}

/// [`with_checked_program`] under `front`'s rules, whose checker takes and
/// keeps proof receipts in its cache when it has one [MOD-8]. A reused
/// analysis keeps what later stages read of it, the permission evidence the
/// permission table is judged from included
/// (`check_semantics_with_receipts`), so the checked program is the same one
/// whether the overlap lowering is on or off.
fn with_checked_program_using<T, F>(
    inputs: &[SourceInput<'_>],
    modules: Option<&[crate::ModuleRecord]>,
    limits: CompilerLimits,
    front: FrontEnd<'_>,
    continuation: F,
) -> Result<T, CompilationFailure>
where
    F: FnOnce(CheckedProgram, &ResolvedSyntaxUnit) -> Result<T, CompilationFailure>,
{
    with_program_receipts(
        inputs,
        modules,
        limits,
        front.rule_set(),
        front.cache().map(|cache| cache as &dyn ProofReceipts),
        continuation,
    )
}

fn with_program_receipts<T, F>(
    inputs: &[SourceInput<'_>],
    modules: Option<&[crate::ModuleRecord]>,
    limits: CompilerLimits,
    rule_set: crate::RuleSet,
    receipts: Option<&dyn ProofReceipts>,
    continuation: F,
) -> Result<T, CompilationFailure>
where
    F: FnOnce(CheckedProgram, &ResolvedSyntaxUnit) -> Result<T, CompilationFailure>,
{
    let bundle = match modules {
        Some(modules) => SourceBundle::with_prelude_and_modules_under(
            inputs,
            modules.to_vec(),
            limits.source,
            rule_set,
        ),
        None => SourceBundle::with_prelude_under(inputs, limits.source, rule_set),
    }
    .map_err(CompilationFailure::source_envelope)?;
    let canonical = canonical_syntax(&bundle, limits, false)?;
    with_canonical_program_using(canonical, receipts, continuation)
}

/// Resumes the ordinary front end after all records have passed DIAG-1's
/// syntax stages. Module-program admission retains this capability so the
/// module verdict uses its original derivation rather than parsing again.
fn with_canonical_program_using<T, F>(
    canonical: CanonicalSyntaxUnit,
    receipts: Option<&dyn ProofReceipts>,
    continuation: F,
) -> Result<T, CompilationFailure>
where
    F: FnOnce(CheckedProgram, &ResolvedSyntaxUnit) -> Result<T, CompilationFailure>,
{
    let bundle = canonical.classified_bundle().source_bundle().clone();
    let resolved = match resolve(canonical) {
        ResolutionOutcome::Complete(complete) => complete,
        ResolutionOutcome::SourceIssue { issue, .. } => {
            return Err(CompilationFailure::at_source(
                CompilationStage::Resolution,
                issue.rule().id(),
                &issue,
                &bundle,
                issue.origin().coordinate(),
                Anchor::Start,
            ));
        }
        ResolutionOutcome::CompilerFailure { failure, .. } => {
            return Err(CompilationFailure::new(
                CompilationStage::Resolution,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    let outcome = match receipts {
        Some(receipts) => crate::semantic::check_semantics_with_receipts(&resolved, receipts),
        None => check_semantics(&resolved),
    };
    let checked = match outcome {
        SemanticOutcome::Complete(complete) => *complete,
        SemanticOutcome::SourceIssue { issue, .. } => {
            // A semantic rejection carries the richest payload in the
            // toolchain; the coordinate the rule already selected names a
            // line of the file the caller named, so it is printed the same
            // way a syntax rejection's is. A rejection in a concrete
            // instance also names the call that requested it [FN-2, MOD-8].
            return Err(CompilationFailure::at_source(
                CompilationStage::Semantics,
                issue.rule_id(),
                &issue,
                &bundle,
                issue.location().coordinate(),
                Anchor::Start,
            ));
        }
        SemanticOutcome::ResolutionIssue { issue, .. } => {
            return Err(CompilationFailure::at_source(
                CompilationStage::Resolution,
                issue.rule().id(),
                &issue,
                &bundle,
                issue.origin().coordinate(),
                Anchor::Start,
            ));
        }
        SemanticOutcome::Unsupported { unsupported, .. } => {
            // A capability stop is never a source verdict, but the node
            // that needed the capability is still where the writer looks.
            return Err(CompilationFailure {
                stage: CompilationStage::Semantics,
                kind: CompilationFailureKind::Unsupported,
                rule_id: None,
                record: Box::new(Record::located(
                    &unsupported,
                    &bundle,
                    unsupported.node.coordinate(),
                    Anchor::Start,
                )),
                coordinate: Some(unsupported.node.coordinate()),
                additional: Vec::new(),
            });
        }
        SemanticOutcome::CompilerFailure { failure, .. } => {
            return Err(CompilationFailure::new(
                CompilationStage::Semantics,
                CompilationFailureKind::Compiler,
                failure,
            ));
        }
    };
    continuation(checked, &resolved)
}

fn lower_selected(
    inputs: &[SourceInput<'_>],
    (modules, limits, overlap, front): (
        Option<&[crate::ModuleRecord]>,
        CompilerLimits,
        crate::OverlapLowering,
        FrontEnd<'_>,
    ),
    selection: &Selection<'_>,
    resolved: &ResolvedSyntaxUnit,
    checked: CheckedProgram,
) -> Result<Reported, CompilationFailure> {
    let bundle = resolved.syntax().classified_bundle().source_bundle();
    let entry = checked.selected_function(resolved, selection.module, selection.name);
    let selected = entry
        .map_or(selection.name, |function| function.symbol.as_str())
        .to_owned();
    let selected = selected.as_str();
    let launcher_contract_ready = entry.is_some_and(|main| main.requirements.is_empty());
    // This is a build caller, checked by the same pipeline as user-written
    // callers. No precondition fact is manufactured from native initialization.
    let mut caller_failure = None;
    if !launcher_contract_ready
        && let Some(function) = entry
        && let Some((name, source)) = launcher::caller_source(resolved, function)
    {
        let bundle_name = (0_u64..)
            .map(|index| format!("executable-caller-{index}.wf"))
            .find(|candidate| {
                !bundle
                    .files()
                    .iter()
                    .any(|file| file.logical_path().as_str() == candidate)
            })
            .expect("a finite bundle leaves a caller source name");
        let mut with_caller = inputs.to_vec();
        with_caller.push(
            SourceInput::new(&bundle_name, source.as_bytes())
                .in_module(selection.module, crate::SourceRole::Implementation),
        );
        let caller_selection = Selection {
            module: selection.module,
            name: &name,
            no_heap: selection.no_heap,
            public: false,
            written: selection.written,
            fragments: selection.fragments,
            report_comparison: selection.report_comparison,
        };
        match compile_selected(
            &with_caller,
            modules,
            limits,
            overlap,
            &caller_selection,
            front,
        ) {
            Ok(reported) => return Ok(reported),
            // The JSON rendering is one line by construction, which is what an
            // LLVM comment can hold.
            Err(failure) if failure.kind() == CompilationFailureKind::Source => {
                caller_failure = Some(failure.render(DiagnosticFormat::Json));
            }
            Err(failure) => return Err(failure),
        }
    }
    let permission_ledger = checked.data.permission_ledger.clone();
    let target =
        TargetLayout::host().map_err(|failure| CompilationFailure::lowering(failure.into()))?;
    // [MOD-9] a module program entry's build emits what that entry's run
    // reaches; the other entries' code is checked but is not this
    // executable's. A source bundle keeps every definition.
    let roots = modules.and(entry).map(|function| [function.id]);
    let roots = roots.as_ref().map(|roots| roots.as_slice());
    // A compiler with debug assertions also takes the program through the
    // rewrites from the analysis phase and compares what they give with
    // today's lowering, which stays the program emitted (#526).
    let rewritten =
        cfg!(debug_assertions).then(|| crate::rewrite_checked(&checked, overlap, target, roots));
    let ir = crate::lower_checked_from(checked, overlap, target, roots)
        .map_err(CompilationFailure::lowering)?;
    let comparison = rewritten
        .map(|rewritten| crate::LoweringComparison::of(rewritten, &ir))
        .unwrap_or_default();
    // A function the rewrites do not give as the lowering does, or do not
    // give at all, is an internal lowering failure, named with the place
    // the two first differ.
    if !selection.report_comparison
        && let Some(disagreement) = comparison.disagreement
    {
        return Err(CompilationFailure::new(
            CompilationStage::Lowering,
            CompilationFailureKind::Lowering,
            format!("the rewrites from the analysis phase disagree with the lowering: {disagreement}"),
        ));
    }
    // What this lowering did with each permission it was given, appended after
    // the judgment's own lines. The judgment reports the same verdicts with or
    // without `--par`; these lines report an actualization, which only a
    // compilation that asked for one has.
    let mut ledger: Vec<String> = permission_ledger
        .into_iter()
        .map(|line| line.text)
        .collect();
    ledger.extend_from_slice(ir.actualization_ledger());
    let commented = caller_failure.is_some();
    prepare_dispatch_layout(&ir, target, selection.fragments)
        .and_then(|ir| {
            let mut module = emit_prepared_llvm(&ir, target)?;
            let ir = &ir.program;
            // Emission decides which recursive components carry a runtime
            // budget after their clone families are known.
            let mut ledger = ledger;
            ledger.extend(module.take_actualization_ledger());
            if launcher_contract_ready {
                module.append(launcher::render(ir, selected)?)?;
            }
            if let Some(failure) = caller_failure {
                let mut comment = crate::backend::emission::Module::default();
                comment.require_source_paths(bundle);
                comment.text(format!(
                    "\n; Executable caller was not admitted: {}\n",
                    failure.replace('\n', "\n; ")
                ));
                module.append(comment)?;
            }
            Ok(Reported {
                module,
                ledger,
                commented,
                comparison: comparison.lines,
            })
        })
        .map_err(|failure: BackendFailure| match failure {
            BackendFailure::TargetLayout(layout) => {
                CompilationFailure::target_layout(layout, &ir, resolved)
            }
            BackendFailure::Toolchain => CompilationFailure::toolchain(
                crate::toolchain::prepare_toolchain()
                    .expect_err("Toolchain failure records the settled resolution/probe error"),
            ),
            BackendFailure::SnapshotTargetUnsupported => CompilationFailure::new(
                CompilationStage::Backend,
                CompilationFailureKind::Unsupported,
                "snapshot export requires Linux x86-64 with glibc; source checking succeeded",
            ),
            failure => CompilationFailure::new(
                CompilationStage::Backend,
                CompilationFailureKind::Backend,
                failure,
            ),
        })
}

#[cfg(test)]
mod formatting_tests {
    use super::{
        CompilationFailureKind, CompilationStage, CompilerLimits, DiagnosticFormat, FormatGrammar,
        canonical_format, canonical_syntax, check, derive_syntax,
    };
    use crate::{SourceBundle, SourceInput};

    #[test]
    fn formatting_grammar_is_independent_of_logical_and_display_paths() {
        let source = b"const value:u64=1_u64;\n";
        for (logical, display) in [
            ("ordinary.wfg", "ordinary.wfg"),
            ("ordinary.wf", "ordinary.wf"),
            ("ordinary.wfg", "/some/package/ordinary.wfg"),
            ("ordinary.wfg", "./ordinary.wfg"),
        ] {
            let inputs = [SourceInput::from_host_path(logical, display, source)];
            let formatted =
                canonical_format(&inputs, FormatGrammar::Program, CompilerLimits::default())
                    .expect("source names never select the grammar start");
            assert_eq!(formatted.len(), 1);
            assert_eq!(formatted[0].bytes, b"const value: u64 = 1_u64;\n");
        }
        let inputs = [SourceInput::new("ordinary.wf", b"pkg:[];\n")];
        let formatted = canonical_format(&inputs, FormatGrammar::Graph, CompilerLimits::default())
            .expect("graph selection also ignores the source name");
        assert_eq!(formatted[0].bytes, b"pkg: [];\n");
    }

    #[test]
    fn graph_formatting_requires_exactly_one_record() {
        let records = [
            SourceInput::new("first.wfg", b"pkg: [];\n"),
            SourceInput::new("second.wfg", b"pkg: [];\n"),
        ];
        for inputs in [records.as_slice(), &records[..0]] {
            let failure = canonical_format(inputs, FormatGrammar::Graph, CompilerLimits::default())
                .expect_err("a graph grammar invocation holds exactly one record");
            assert_eq!(failure.stage(), CompilationStage::SourceEnvelope);
            assert_eq!(failure.kind(), CompilationFailureKind::Invocation);
            assert_eq!(failure.rule_id(), None);
        }
    }

    #[test]
    fn formatting_ignores_semantic_errors_and_keeps_source_order() {
        let first = b"fn wrong() -> result: u8 pure {\n    return 7_u64;  \n}\n";
        let second = b"const spare: u64 = 2_u64;\n";
        let inputs = [
            SourceInput::new("wrong.wf", first),
            SourceInput::new("spare.wf", second),
        ];
        let formatted =
            canonical_format(&inputs, FormatGrammar::Program, CompilerLimits::default())
                .expect("complete derivations format despite a return type error");
        assert_eq!(formatted.len(), 2);
        assert_eq!(formatted[0].source.ordinal(), 0);
        assert_eq!(formatted[1].source.ordinal(), 1);
        assert_eq!(
            formatted[0].bytes,
            b"fn wrong() -> result: u8 pure {\n  return 7_u64;\n}\n"
        );
        assert_eq!(formatted[1].bytes, second);
        let canonical = [
            SourceInput::new("wrong.wf", &formatted[0].bytes),
            SourceInput::new("spare.wf", &formatted[1].bytes),
        ];
        assert_eq!(
            check(&canonical, CompilerLimits::default())
                .expect_err("the checker still rejects the type error")
                .rule_id(),
            Some("FN-1")
        );
    }

    #[test]
    fn formatting_reuses_lexical_and_grammar_diagnostics() {
        for bytes in [b"$\n".as_slice(), b"fn wrong(\n".as_slice()] {
            let inputs = [SourceInput::new("broken.wf", bytes)];
            let formatted =
                canonical_format(&inputs, FormatGrammar::Program, CompilerLimits::default())
                    .expect_err("an incomplete derivation cannot format");
            let checked = check(&inputs, CompilerLimits::default())
                .expect_err("the same source fails before canonical auditing");
            assert_eq!(formatted.stage(), checked.stage());
            assert_eq!(formatted.kind(), checked.kind());
            assert_eq!(formatted.rule_id(), checked.rule_id());
            assert_eq!(formatted.to_string(), checked.to_string());
        }
    }

    /// Rejects `inputs` through formatting and through the front end's syntax
    /// stages over the same bundle, asserts both report the same diagnostics,
    /// and returns how many diagnostics there are.
    fn formatting_and_front_end_reject_alike(
        inputs: &[SourceInput<'_>],
        grammar: FormatGrammar,
    ) -> usize {
        let limits = CompilerLimits::default();
        let graph = grammar == FormatGrammar::Graph;
        let bundle = SourceBundle::with_limits(inputs, limits.source).expect("bundle");
        let checked = canonical_syntax(&bundle, limits, graph)
            .expect_err("independent segment failures precede canonical rendering");
        let formatted = canonical_format(inputs, grammar, limits)
            .expect_err("formatting needs every segment to derive");
        assert_eq!(
            formatted.render(DiagnosticFormat::Json),
            checked.render(DiagnosticFormat::Json)
        );
        formatted.diagnostics().count()
    }

    /// Formatting derives through the segment admission checking uses. A
    /// declaration keyword at the start of a line that is inside a declaration
    /// derives as a whole token sequence and is rejected only by that
    /// admission, so formatting it as a whole would write `public fn f() ...`.
    #[test]
    fn formatting_reports_a_declaration_split_across_lines_like_checking() {
        let limits = CompilerLimits::default();
        let inputs = [SourceInput::new(
            "split.wf",
            b"public\nfn f() -> r: unit pure {\n  return unit;\n}\n",
        )];
        let bundle = SourceBundle::with_limits(&inputs, limits.source).expect("bundle");
        derive_syntax(&bundle, limits, false, false)
            .expect("the complete token sequence derives");
        formatting_and_front_end_reject_alike(&inputs, FormatGrammar::Program);
    }

    /// Two independent bad declarations in two sources are two diagnostics
    /// from the segment admission; the whole derivation stops at one.
    #[test]
    fn formatting_reports_every_independent_bad_declaration_like_checking() {
        let inputs = [
            SourceInput::new("first.wf", b"fn first() -> r: unit {\n  return unit;\n}\n"),
            SourceInput::new(
                "second.wf",
                b"fn second() -> r: unit pure {\n  // bad\n}\n",
            ),
        ];
        assert_eq!(
            formatting_and_front_end_reject_alike(&inputs, FormatGrammar::Program),
            2
        );
    }

    /// The graph grammar has its own segments, one per row.
    #[test]
    fn formatting_reports_a_graph_row_split_across_lines_like_checking() {
        let limits = CompilerLimits::default();
        let inputs = [SourceInput::new("split.wfg", b"pkg: [\nother\n];\n")];
        let bundle = SourceBundle::with_limits(&inputs, limits.source).expect("bundle");
        derive_syntax(&bundle, limits, true, false).expect("the complete graph derives");
        formatting_and_front_end_reject_alike(&inputs, FormatGrammar::Graph);
    }

    #[test]
    fn formatting_keeps_resource_stops_distinct_from_source_rejections() {
        let inputs = [SourceInput::new(
            "source.wf",
            b"const value: u64 = 1_u64;\n",
        )];
        let mut limits = CompilerLimits::default();
        limits.lexer.max_tokens = 0;
        let failure = canonical_format(&inputs, FormatGrammar::Program, limits)
            .expect_err("lexical ceilings also apply to formatting");
        assert_eq!(failure.stage(), CompilationStage::Lexing);
        assert_eq!(failure.kind(), CompilationFailureKind::Resource);
        assert_eq!(failure.rule_id(), None);

        let mut limits = CompilerLimits::default();
        limits.canonical.max_work = 0;
        let failure = canonical_format(&inputs, FormatGrammar::Program, limits)
            .expect_err("rendering ceilings apply before a result escapes");
        assert_eq!(failure.stage(), CompilationStage::CanonicalSource);
        assert_eq!(failure.kind(), CompilationFailureKind::Resource);
        assert_eq!(failure.rule_id(), None);
    }
}

#[cfg(test)]
mod tests;
