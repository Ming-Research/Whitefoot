import Fixtures.OwnershipAtomic
import Whitefoot.WalkRealizes
import Whitefoot.RaceByEvents

/-!
# The kernel's walk of the first case's transcription (#1224)

The kernel follows every interleaving of `firstAtomic` from its start under
the empty environment with every order open (`walk`, `Walk.lean`), by
`decide +kernel` (`firstAtomic_walk`). At each machine it tests that no
strand's next step reads the environment (`envFree`), that the machine
records its trace, and that the step of every running frame realizes its node
(`realizedAt`, reading the states on entry to the nodes from the list
`firstAtomic.ins`); at each machine where no strand has a step, that the
trace has no race by events (`racesE`). No execution takes 34 steps. The walk
alone is in this file, since it is the costliest step of the instance's
proofs (`OwnershipAtomicRealizes.lean`); its cost is in
`research/investigations/spec-redesign/LEAN-L4.md`, "Realization for several
strands (#1224)".
-/

namespace OwnFixture

open Kernel

/-- The test at each machine of the walk of a lowering: no strand's next
step reads the environment, the machine records its trace, and every running
frame's step realizes its node (`realizedAt`) under the valuation that gives a
symbol its own number, the states on entry read from the lowering's list. -/
def realizedTest (L : Lowered) (m : Machine Pt) : Bool :=
  envFree L m && m.record && realizedAt L cells L.prog L.pr (fun p => some p) Sym.own L.insOf m

/-- The test at each machine where no strand has a step: the trace has no
race by events. -/
def raceFreeEnd (_ : Unit) (m : Machine Pt) : Bool := !racesE m.trace.toList

set_option maxHeartbeats 0 in
/-- Every interleaving of `firstAtomic` under the empty environment with
every order open, evaluated by the kernel. -/
theorem firstAtomic_walk :
    walk firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (fun _ _ => ()) raceFreeEnd 34 ()
      (Machine.start firstAtomic) = true := by
  decide +kernel

end OwnFixture
