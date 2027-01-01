import Fixtures.ProgramCalls

/-! Against a base index OWN-7 compares the first range. Check the
actual local invariant site with and without a choice of slices. -/

namespace Kernel.ReadProgram.Fixtures.OuterRangeWrites

private def held := [("state", "invariant held: v[0_u64] is Held;")]

#eval judged "1a" (processBundle (include_str "../../tests/conformance/cases/own7-neg-nested-slice-beside-base-element.wf")) held
#eval judged "1c" (processBundle (include_str "../../tests/conformance/cases/own7-pos-direct-slice-beside-base-element.wf")) []
#eval judged "1e" (processBundle (include_str "../../tests/conformance/cases/own7-neg-single-slice-beside-base-element.wf")) held

end Kernel.ReadProgram.Fixtures.OuterRangeWrites
