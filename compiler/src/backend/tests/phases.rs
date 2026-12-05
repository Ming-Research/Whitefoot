//! The backend reads run-phase functions alone.

use super::system::with_ir;
use crate::{BackendFailure, IrPhase};

/// An analysis-phase function given to the backend is a compiler defect,
/// refused before any of the program is emitted.
#[test]
fn an_analysis_phase_function_is_refused_before_emission() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        assert!(crate::emit_llvm(program).is_ok(), "the run phase emits");
        let mut program = program.clone();
        let function = program.functions.first_mut().expect("main is lowered");
        function.phase = IrPhase::Analysis;
        assert_eq!(
            crate::emit_llvm(&program).err(),
            Some(BackendFailure::InvalidIr)
        );
    });
}

/// An analysis-phase type has no storage representation: the storage plan
/// reports it as invalid IR, and gives it no answer.
#[test]
fn an_analysis_phase_type_has_no_storage_answer() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        assert_eq!(
            super::super::storage::is_stored_aggregate(program, crate::IrType::Unit),
            Ok(false)
        );
        assert_eq!(
            super::super::storage::is_stored_aggregate(
                program,
                crate::IrType::Checked(crate::IrCheckedType(0))
            ),
            Err(BackendFailure::InvalidIr)
        );
    });
}
