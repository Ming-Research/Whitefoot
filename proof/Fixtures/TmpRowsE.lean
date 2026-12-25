import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

/-- The row after its first two reads give two words. -/
def after (row : Row SourcePt) (a b : Int) : Row SourcePt :=
  match row with
  | .read _ k =>
    match k (.owned (.int 64 false a)) with
    | .read _ k' => k' (.owned (.int 64 false b))
    | r => r
  | r => r

theorem enters (act : ActId) : calm (after (loops.rowAt headerPt act) 0 1) = true := by kernel_rfl
theorem leaves (act : ActId) : calm (after (loops.rowAt headerPt act) 0 0) = true := by kernel_rfl


end Probe.TypedRows
