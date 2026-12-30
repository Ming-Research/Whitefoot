import Whitefoot.DescribeProof.Returns.ResultPath
import Whitefoot.DescribeProof.Expressions.InstanceGiven
import Whitefoot.SourceRowsProof

/-!
# The result of the update whose first operand was read
-/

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
