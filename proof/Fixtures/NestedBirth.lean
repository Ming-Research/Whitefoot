import Fixtures.NestedBinding

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

theorem inMember : PrefixAt 5 := by
  have prepared : PrefixAt 3 := carry (act := parent) formedAt (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have launched : PrefixAt 4 := by
    refine advance (i := 3) (act := child) prepared (by decide +kernel) (by decide +kernel) ?_
      (.kept (word 3) (by decide +kernel))
    refine .copied (req 3 parent) child r (owner (focus 4)) (prior (i := 3) (act := parent) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    change owner (focus 3) a = owner (focus 4) a
    decide +kernel
  exact carry (act := child) launched (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end NestedSelection
