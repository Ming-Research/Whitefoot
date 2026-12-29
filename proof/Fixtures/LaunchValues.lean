import Whitefoot.SafetyProof.LaunchPositions
import Whitefoot.SafetyProof.LaunchSelection
import Whitefoot.SafetyProof.LaunchRecord
import Whitefoot.SafetyProof.LaunchTrace
import Whitefoot.SafetyProof.LaunchInputs
import Whitefoot.SafetyProof.LaunchValues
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
  exact batchArgument m s o 3 [] r 7
    [(pt, [("r", Held.range base [])]), (pt, [("r", Held.ref p)])] recOn 0
    (pt, [("r", Held.range base [])]) rfl "r" (.range base []) [] (by simp) rfl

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

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency

private def deniedAt (o : StrandId) : Views Path' :=
  fun origin n => if origin == o then .run (outerView true true) else sites.view origin n

example : (deniedAt [] b 0).permits judge = true ∧
    ¬ PermittedChoice judge (deniedAt []) takeAll := by
  refine ⟨by decide +kernel, fun allowed => ?_⟩
  exact (show (deniedAt [] [] 0).permits judge ≠ true by decide +kernel) (allowed [] 0 rfl)

example : (deniedAt b [] 0).permits judge = true ∧
    ¬ PermittedChoice judge (deniedAt b) takeAll := by
  refine ⟨by decide +kernel, fun allowed => ?_⟩
  exact (show (deniedAt b b 0).permits judge ≠ true by decide +kernel) (allowed b 0 rfl)

private def holder : Root := .binding ([], 0) "selection"
private def copied : Root := .binding ([1], 0) "selection"
private def emptySelection := Held.range w.run []
private def bindEmpty (r : Root) : Event :=
  { strand := [], origin := [], kind := .refBind r [] emptySelection.support }
private def wholeWrite : Event :=
  { strand := [], origin := [], kind := .access { kind := .write, place := w } }

example : refValid #[bindEmpty holder] holder = true ∧
    refValid #[bindEmpty holder, wholeWrite] holder = false ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty copied] copied = true ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty copied] holder = false ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty holder] holder = true ∧
    refValid #[{ strand := [], origin := [], kind := .refBind holder [w] (Held.ref w).support },
      wholeWrite] holder = true ∧
    emptySelection.support.endedBy (.other (fun _ => true)) = false := by decide +kernel

example : (2 : Int) + (2 : Nat) = 4 ∧ (2 : Int) + (2 : Nat) ≠ 2 ∧
    ¬ 3 < ((5 : Int) - 2).toNat ∧ ((2 : Int) - 2).toNat = 0 ∧
    ((1 : Int) - 2).toNat = 0 := by decide

end Probe.MemberEntryCase
