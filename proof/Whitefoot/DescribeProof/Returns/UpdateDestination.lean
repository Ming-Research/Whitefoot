module

public import Whitefoot.DescribeProof.Returns.ResultPath
public import Whitefoot.DescribeProof.Expressions.InstanceGiven
public import Whitefoot.SourceRowsProof.Operands

/-!
# The result of the update whose first operand was read
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallTaken

/-- The continuation reached by the first operand in target_read.
The place is fixed before the remaining arguments are evaluated. -/
inductive UpdateTail (dest : Place) : Row SourcePt → Prop
  | source (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
      (fuel : Nat) (u : UpdateCall) (resume : Option SourcePt) (old : Held) :
      UpdateTail dest (withArgs prm src act names fuel u.rest (enterUpdate u resume dest old))
  | target (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
      (fuel : Nat) (u : TargetUpdate) (resume : Option SourcePt) (old : Held) :
      UpdateTail dest (withAtoms prm src act names fuel u.rest fun hs =>
        enterTarget (fun q _ => q) u.target (old :: hs) dest resume)
  | paired (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
      (fuel : Nat) (args : List (String × Tree)) (t : CallTarget) (resume : Option SourcePt)
      (param : String) (old : Held) :
      UpdateTail dest (withArgs prm src act names fuel args fun xs =>
        finishTarget t dest resume ((param, old) :: xs))

/-- A terminal host control records the destination but cannot
supply a returning continuation. Host effect writes never enter this list. -/
def Saves (dest : Place) (ctl : Control SourcePt) : Prop :=
  ctl.pendingDest = [dest] ∧
    match ctl with
    | .call .. | .host .. | .endExecution .. => True
    | _ => False

private theorem target_saves {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option SourcePt} :
    RowFinishes (Saves dest) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  repeat' first
    | exact .outside _
    | exact .finish _ ⟨rfl, trivial⟩
    | dsimp only
    | split

theorem UpdateTail.saves {dest : Place} {tail : Row SourcePt} (update : UpdateTail dest tail) :
    RowFinishes (Saves dest) tail := by
  cases update with
  | source _ _ _ _ _ _ resume _ =>
    refine RowFinishes.of_withArgs fun _ => ?_
    cases resume with
    | none => exact .outside _
    | some _ => exact .finish _ ⟨rfl, trivial⟩
  | target => exact RowFinishes.of_withAtoms fun _ => target_saves
  | paired =>
    refine RowFinishes.of_withArgs fun _ => ?_
    unfold finishTarget
    split
    · exact target_saves
    · exact .outside _

theorem UpdateTail.single {dest : Place} {tail : Row SourcePt} (update : UpdateTail dest tail)
    (reach : StrandReach) {t store : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach tail t acc = .ok store events ctl)
    (returns : ∀ fn vs status d, ctl ≠ .endExecution fn vs status d) :
    SingleDestination dest ctl := by
  obtain ⟨saved, kind⟩ := own_execRow_finishes reach update.saves ran
  cases ctl with
  | call => exact saved
  | host _ _ _ d _ _ => exact (List.cons.inj (show [d] = [dest] from saved)).1
  | endExecution => exact False.elim (returns _ _ _ _ rfl)
  | _ => cases kind

theorem update_destination {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
    {earlier prior : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store t : Store} {events acc : List RowEvent} {ctl : Control SourcePt}
    {dest : Place} {tail : Row SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) g.point g.act) made.store tail t acc)
    (update : UpdateTail dest tail)
    (returns : ∀ fn vs status d, ctl ≠ .endExecution fn vs status d) :
    SingleDestination dest ctl := by
  have ran := (CutRow.path_runs path).symm.trans row.row
  exact update.single strand.reach ran returns

end Kernel.DescribeProof.Returns
