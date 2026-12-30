import Whitefoot.SafetyProof.LaunchHomes
import Whitefoot.SafetyProof.SourceFirst

/-! The enclosing homes at a launch and the two object finishes that use them. -/

namespace Probe.LaunchHomes
open Kernel Kernel.CallProof Kernel.MemberEntry

private def old : ActId := ([], 0)
private def own : ActId := ([0], 0)
private def parent : MemberAt :=
  ⟨"main", [], old, [], ["x"], seenNames none old ["x", "y", "z"], ["z"]⟩
private def before : Store := { acts := [own, old] }

example : parent.home own "x" = own ∧ parent.home own "z" = own ∧
    parent.home own "local" = own ∧ parent.home own "y" = old := by decide

/-- The same name passes through two launches, with only x kept locally. -/
private def nested : MemberAt :=
  ⟨"main", [], old, [], [], seenNames (some parent) own ["x", "y"], []⟩

example : nested.home ([0, 0], 0) "x" = own ∧ nested.home ([0, 0], 0) "y" = old ∧
    nested.home ([0, 0], 0) "x" ≠ old ∧ own ∈ before.acts ∧ old ∈ before.acts := by decide

example : parent.home own "y" ∈ before.acts ∧
    parent.home own "y" ∉ (before.dropActivation old).acts ∧
    parent.home own "x" ∈ (before.dropActivation old).acts := by decide

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
  {g f : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell} {q : SourcePt}
  {y : StrandId} {k : MemberKey} {t : Store} {events : List RowEvent}

/-- Both finishes use the same history and the store at their own cut. -/
theorem objects (w : Witness R) (accepted : R.Accepts src)
    (rows : RowPremises w src env start received) (formed : SitesFormed (R.code src))
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (_layers : MemberEntry.Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y)
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    {ctl : Control SourcePt}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish ctl) t events)
    (object : match ctl with | .create .. | .share .. => True | _ => False) :
    CutOperands R src child f t (.finish ctl) := by
  have homes := MemberEntry.launchHomes (CalleeRows.inputs rows accepted.contexts formed) run L
  apply sourceCut (R := R) (src := src) L batch formed lookup frames path
  cases ctl <;> first | exact homes | cases object

end Probe.LaunchHomes

#print axioms Probe.LaunchHomes.objects
