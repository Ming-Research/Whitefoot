import Whitefoot.SourceSites
import Whitefoot.CopyNames

/-!
# The references a launch can pass on (#2122)

A point assembled by hand may carry a reference into a result slot.
Checking only for copies accepts that reference. The same issue can
arise in a key of a reference whose target is an ordinary binding.
-/

namespace Probe.LaunchReferences

open Kernel

private def slot := listSlot ([], 0) 0
private def localPlace := Place.binding ([], 0) "x"
private def passed (h : Held) : List (String × Held) :=
  ({ fn := "main", pos := [0], caller := some (.launch none [("r", h)] none) } : SourcePt).refs

example : (Held.ref slot).places.all Place.outsideCopies = true := by decide +kernel

example : ¬ (Held.ref slot).Plain := by
  intro plain
  have opened := (ref_place plain).named ([], 0) "#list0" rfl
  exact opened.apart "#list" (by decide +kernel) (by decide +kernel)

#guard passed (.ref localPlace [localPlace]) == [("r", Held.ref localPlace [localPlace])]
#guard passed (.ref (copyPlace ([], 0) 0)) == []
#guard passed (.ref slot) == []
#guard passed (.ref localPlace [slot]) == []

#guard passed (.range localPlace.run [localPlace] [localPlace]) ==
  [("r", Held.range localPlace.run [localPlace] [localPlace])]
#guard passed (.range slot.run [localPlace]) == []
#guard passed (.range localPlace.run [slot]) == []
#guard passed (.range localPlace.run [localPlace] [slot]) == []

end Probe.LaunchReferences
