//! How a stop of the lowering is reported: its stage and kind, none of
//! them a source verdict.

use crate::{CompilationFailureKind, CompilationStage, IrPhase, RewriteFailure, RewriteStop};

/// A rewrite that meets a construct it does not handle stops as an
/// unsupported capability [decision unimplemented-source-stops-as-unsupported],
/// a rewrite step's own defect as an internal lowering failure, and a
/// target-layout refusal of a lowering the rewrites share keeps its stage
/// and kind; none is a source verdict.
#[test]
fn a_stopped_rewrite_is_an_unsupported_capability_or_an_internal_failure() {
    let unsupported = crate::driver::CompilationFailure::lowering(
        RewriteFailure::unsupported("a test construct").of_function(3),
    );
    assert_eq!(unsupported.stage(), CompilationStage::Lowering);
    assert_eq!(unsupported.kind(), CompilationFailureKind::Unsupported);
    assert_eq!(unsupported.rule_id(), None);
    assert!(
        unsupported.detail().contains("a test construct"),
        "{}",
        unsupported.detail()
    );
    for stop in [
        RewriteFailure::malformed(),
        RewriteFailure::Stop(RewriteStop::Phase {
            expected: IrPhase::Analysis,
            found: IrPhase::Run,
        }),
    ] {
        let failure = crate::driver::CompilationFailure::lowering(stop.of_function(3));
        assert_eq!(failure.stage(), CompilationStage::Lowering);
        assert_eq!(failure.kind(), CompilationFailureKind::Lowering);
        assert_eq!(failure.rule_id(), None);
    }
    let layout = RewriteFailure::Lowering(crate::LoweringFailure::TargetLayout(
        crate::target::TargetLayoutFailure::UnsupportedHost,
    ));
    let failure = crate::driver::CompilationFailure::lowering(layout.of_function(3));
    assert_eq!(failure.stage(), CompilationStage::TargetLayout);
    assert_eq!(failure.kind(), CompilationFailureKind::TargetLayout);
    assert!(
        failure.detail().contains("UnsupportedHost"),
        "{}",
        failure.detail()
    );
}
