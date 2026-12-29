import Whitefoot.SafetyProof.LaunchPositions
import Whitefoot.SafetyProof.LaunchOrder
import Whitefoot.CallProof.MemberStart
import Whitefoot.OwnProofs.RowEditEvents
import Fixtures.MemberEntry

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- The selected child's id counts prior starts, while its argument index
is local to this batch. Later children must leave this binding valid. -/
example {P : Type} (m : Machine P) (s o : StrandId) (r : StrandReach)
    (pt : P) (base : RunBase) (p : Place) (recOn : m.record = true) :
    refValid (startMembers m s o 3 [] r 7
      [(pt, [("r", Held.range base [])]), (pt, [("r", Held.ref p)])]).1.trace
      (.binding (o ++ [(m.counts o).started], 0) "r") = true := by
  exact batchArgument m s o 3 [] r 7 _ recOn 0 _ rfl "r" (.range base []) [] (by simp) rfl

example {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty) (w : Ty)
    (x : RPlace Ty) (xl t : Loc Ty) (h : Holder Ty)
    (direct : c.body.rowCalls.contains c.node = true)
    (atWindow : xl ∈ resolve a x) (inside : intoWindow c w xl t = true)
    (target : t ∈ h.targets) (ok : h.invalid = none) :
    h ∉ (endWindowRefs c a x w (callKeeps c a .removes)).holders :=
  directRemoval c a x w xl t h direct atWindow inside target ok

example (act : ActId) (old latest : Place) :
    (bindArgs {} act [("r", .ref old), ("r", .ref latest)]).root? (.binding act "r") =
      some (.ref latest) := by
  exact lastArgument {} act [("r", .ref old)] "r" (.ref latest) [] (by simp)

example (p newer older : Place) :
    Place.redirectBy [((p : CellPlaces), newer), ((p : CellPlaces), older)] p = newer :=
  firstWhole p newer [((p : CellPlaces), older)]

example : (2 : Int) ≤ 2 + (2 : Nat) ∧ (2 : Int) + (2 : Nat) < 5 ∧
    0 ≤ (2 : Int) + (2 : Nat) ∧ (2 : Int) + (2 : Nat) < 2 ^ 64 :=
  indexedBounds 2 5 2 (by decide) (by decide) (by decide)

/-- Apply the indexed result in the source reader, without asking for a
successful child row or any answer about the child's frame. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : List (SourcePt × List (String × Held))}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {permits : HostPermits} (w : Witness R) (accepts : R.Accepts src) (trusted : R.TrustedBase permits src env start)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (past : LaunchInputs w src start received run L) :
    BirthValues w src start received run L :=
  launchValues w accepts trusted run L past

end Probe.LaunchValues
