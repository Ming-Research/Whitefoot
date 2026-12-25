import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem member_ends (act : ActId) : Ends [] (calls.rowAt memberPt act) :=
  calm_ends (by kernel_rfl)

theorem return_ends (act : ActId) : Ends [] (calls.rowAt returnPt act) :=
  calm_ends (by kernel_rfl)

theorem member_operand (act : ActId) : sourceOperand calls memberPt act = fun k => k (none, .owned .unit) := by
  kernel_rfl
theorem return_operand (act : ActId) : sourceOperand calls returnPt act = fun k => k (none, .owned .unit) := by
  kernel_rfl

end Probe.TypedRows
