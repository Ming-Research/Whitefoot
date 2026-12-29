import Fixtures.HeaderInputsTesting

/-!
# One lost input among several, and a node with another value

`Into.formedIn` asks each next-header input and each join input, not one of
them, for what the header [STATE-5] or the join [STATE-4] reads of it; and an
entering node is kept only with its definition, not by its name.
-/

namespace StateCounter.InputCorners

open Kernel RelProbe StateProbe HeaderInputs

/-- An input whose value `k` is another than the entering state's. -/
def changed : Cx := (header cx never (entry.applyAll [.lit "k" (u 2) u64]) h).applyAll body

def headerFormed (nexts : List Cx) : Bool :=
  Into.formedIn never (fun _ => some entering) nexts (.header 0 [] h : Into cx Nat)

#guard changed.WellFormed && changed.has "k" && h.formedIn entering [changed]
#guard !headerFormed [changed]
#guard headerFormed []
#guard headerFormed [kept, kept]
#guard !headerFormed [kept, rewritten]
#guard !headerFormed [rewritten, kept]
#guard !headerFormed [kept, lost]
#guard JoinInputs.formed [entering, entering, entering]
#guard !JoinInputs.formed [entering, entering, unrooted]
#guard !JoinInputs.formed [entering, unrooted, entering]

end StateCounter.InputCorners
