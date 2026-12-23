//! The IR spelling of the [MSR-1] measures.

use crate::IrMeasure;
use crate::semantic::CheckedMeasure;

/// The IR spelling of one [MSR-1] measure.
pub(in crate::lowering) const fn lower_measure(measure: CheckedMeasure) -> IrMeasure {
    match measure {
        CheckedMeasure::Length => IrMeasure::Length,
        CheckedMeasure::Capacity => IrMeasure::Capacity,
        CheckedMeasure::Head => IrMeasure::Head,
        CheckedMeasure::Pages => IrMeasure::Pages,
        CheckedMeasure::Bytes => IrMeasure::Bytes,
    }
}
