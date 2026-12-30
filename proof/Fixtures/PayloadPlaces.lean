import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.StateJudgments

/-!
# A payload step whose variant the enum does not hold

`Jump` and `Branch` both have a payload field at part 0. A row that takes the step
`Branch.t` goes to part 0 of the enum whatever its tag is, and the store has a value
there, while the act's path leads nowhere in an enum that holds `Jump` (`placeUnder`).
So the two agree only where the enum holds the variant the step names [REF-1]. An act
that reads such a place is formed, and the state's judgment of the subscripts of its
place asks nothing.
-/

namespace PayloadPlaces

open Kernel RelProbe StateProbe StateCounter StatementInstances

instance : DecidableEq cx.Ty := inferInstanceAs (DecidableEq T)

def path : SPath := [.payload "Branch" "t"]
def read : Act cx := .read "n" "op" path
def start : Cx := stateAtEntry cx (sigOf [("op", T.insn, false)])

/-- The enum with the variant of this tag, whose payload fields are these. -/
def insn (tag : Nat) (parts : List Int) : Owned := .agg false tag (Parts.ofList (parts.map fun z => some (u z)))
def jump := insn 0 [7]
def branch := insn 1 [7, 9]

def arrived (w : Owned) : ArrivalAt cx := arriveCx [("op", .owned w)]
def values (w : Owned) : SValuation := val (arrived w) [("entry op", w)] [("n", o 7)]

#guard start.WellFormed && start.actsFormed [read]
#guard (judgeSubscripts never start [] ⟨.root "op", path⟩).isEmpty
#guard covers start (arrived jump) (values jump) && covers start (arrived branch) (values branch)

/-- The row's steps, by parameters that give a payload step its field's number. -/
def rowEnd : Row Bool :=
  withSteps { DeclaredPlaces.params with step := fun _ _ => some 0 } default act0 [] 9
    { place := pl "op", keys := [] }
    [.node "step" [wordLeaf ".", wordLeaf "Branch", wordLeaf ".", wordLeaf "t"]]
    fun p => .outside (if p.place.path == [0] then "part 0" else "elsewhere")

example : rowEnd = .outside "part 0" := by rfl
#guard ((arrived jump).store.get? ((pl "op").below [0])).isSome
#guard (placeUnder cx start (values jump) "op" path).isNone
#guard !(takeActs (values jump) start [read] (arrived jump) (values jump)).isSome
-- The control: an enum that holds the variant.
#guard decide (placeUnder cx start (values branch) "op" path = some ((pl "op").below [0]))
#guard (takeActs (values branch) start [read] (arrived branch) (values branch)).isSome

end PayloadPlaces
