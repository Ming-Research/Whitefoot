import Fixtures.ProgramCalls

/-! Against a base index OWN-7 compares the first range. Check the
actual local invariant site with and without a choice of slices. -/

namespace Kernel.ReadProgram.Fixtures.OuterRangeWrites

private def held := [("state", "invariant held: v[0_u64] is Held;")]

#eval judged "1a" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1a-original.wf")) held
#eval judged "1c" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1c-join-no-nesting.wf")) []
#eval judged "1e" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1e-one-range-element.wf")) held

end Kernel.ReadProgram.Fixtures.OuterRangeWrites
