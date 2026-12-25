import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem header_operand (act : ActId) : sourceOperand loops headerPt act = fun k => k (none, .owned .unit) := by
  kernel_rfl
theorem walks : (codeWalk types cells calls memberPt).sound [] = true ∧
    (codeWalk types cells loops headerPt).sound [some (.value .word), some (.value .word)] = true ∧
    (codeWalk types cells calls returnPt).sound [] = true := by
  decide +kernel

end Probe.TypedRows
