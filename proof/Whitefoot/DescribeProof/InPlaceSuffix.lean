import Whitefoot.DescribeProof.Forms.SecondValues
import Whitefoot.DescribeProof.InPlaceOpening
import Whitefoot.DescribeProof.InPlacePropagation

/-!
# Events after a second-row operation

The operand walk has consumed the held names. A write of an owned
result cannot bind a reference. Releases on a scope exit belong to
the control, so the end of control still needs its own evidence.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

variable {reach : StrandReach}

theorem quiet_operation_edge (prm : RowParams) (fn : SourceFn) (act : ActId)
    (pos : SPos) (phase : Nat) (names : List String) (target : Option Arrival)
    (rel : List (Place × (Owned → List ObjId))) :
    Quiet reach (edge (fun q _ => q) prm posInfo fn act pos phase names target rel) := by
  unfold edge
  split
  · exact quiet_outside _
  · dsimp only
    split <;> exact quiet_finish _

theorem quiet_binding (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId)
    (dest : SPos) (x : String) (v : Owned) :
    Quiet reach (.write (Place.binding act (binderName x dest)) (.owned v)
      (bindingEdge prm fn pt act dest)) :=
  quiet_owned_write _ _ (quiet_operation_edge _ _ _ _ _ _ _ _)

theorem quiet_discard (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId) :
    Quiet reach (assignmentEdge prm fn pt act []) :=
  quiet_operation_edge _ _ _ _ _ _ _ _

/-- Only the vacant route writes the result without first storing a
displaced value. A reference in that temporary would add a binding. -/
theorem quiet_vacant_assignment (prm : RowParams) (src : Source) (fn : SourceFn)
    (pt : SourcePt) (act : ActId) (scope : List (String × String)) (fuel : Nat) (p : Tree) (v : Owned) :
    Quiet reach (withPlace prm src act scope fuel p fun q =>
      assignmentRow (some .vacant) act q.place (.owned v) (assignmentEdge prm fn pt act)) := by
  refine ((quiet_operands (P := SourcePt) (r := reach)).operands prm src act scope fuel).2.1
    p _ (fun _ => .outside "") ?_
  intro q
  exact quiet_owned_write q.place v (quiet_discard prm fn pt act)

theorem quiet_condition (pt : SourcePt) (first other : Option Arrival) (v : Owned) :
    Quiet reach (branchRow pt first other (.owned v)) := by
  have go (q : Option Arrival) : Quiet reach (goOn pt q) := by
    cases q
    · exact quiet_outside _
    · exact quiet_finish _
  unfold branchRow
  split
  · exact go first
  · exact go other
  · exact quiet_outside _

private theorem quiet_single_slot (slots : List Place) (v : Owned) {next : Row SourcePt}
    (rest : Quiet reach next) :
    Quiet reach (writeAll (slots.zip [.owned v]) next) := by
  cases slots with
  | nil => exact rest
  | cons p ps =>
    have empty : ps.zip ([] : List Held) = [] := by cases ps <;> rfl
    simp only [List.zip_cons_cons, empty, writeAll]
    exact quiet_owned_write _ _ rest

theorem quiet_returning (prm : RowParams) (src : Source) (fn : SourceFn)
    (pt : SourcePt) (act : ActId) (stmt : Tree) (v : Owned) :
    Quiet reach (returningRow prm src fn pt act stmt [.owned v]) := by
  unfold returningRow routeReturn
  split
  · exact quiet_outside _
  split
  · apply quiet_single_slot
    split <;> exact quiet_operation_edge _ _ _ _ _ _ _ _
  split
  · exact quiet_single_slot _ _ (quiet_finish _)
  split
  · exact quiet_finish _
  · exact quiet_single_slot _ _ (quiet_finish _)

theorem quiet_settling (prm : RowParams) (src : Source) (fn : SourceFn)
    (pt : SourcePt) (act : ActId) (stmt : Tree) (x : String) (target : Option Arrival) (v : Owned) :
    Quiet reach (settling prm src fn pt act stmt x target (.owned v)) := by
  unfold settling
  rw [propagateCont]
  split
  · apply quiet_owned_write
    split <;> exact quiet_operation_edge _ _ _ _ _ _ _ _
  · exact quiet_returning _ _ _ _ _ _ _
  · exact quiet_outside _

/-- Use the recorded row, including its actual suffix, to discharge the
history comparison. No equality between the operand and row traces is needed. -/
theorem SecondSpent.after_operation {R : Reader} {src : SourceProgram}
    {made next : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId}
    {g : Frame SourcePt} {move : PartMove} {own events : List RowEvent}
    {strand : Strand SourcePt} {store u : Store} {ctl : Control SourcePt}
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    {resume : Held → Row SourcePt} {callee : String} {targs : List String} {v : Owned}
    {first current : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (spent : SecondSpent made s g move own) (found : made.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (resolved : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e resume)
    (called : CalledInPlace R src made s g callee targs u own v)
    (quiet : Quiet strand.reach (resume (.owned v))) (ends : EndsQuiet made next s events)
    (before : RootsFrom first current) (bound : RefsLast first g.readAct next.trace b)
    (valid : ∀ root, (R.setting src).refValid b.history root = refValid next.trace root)
    (place : b.place = (R.reading src made earlier s g).place)
    {name : String × String} (member : name ∈ move.names g.point.pos) :
    historyLeft current b b name.2 = true := by
  have ran := operation_continuation found row resolved read item shape called
  obtain ⟨suffix, rfl, later⟩ := quiet _ _ _ _ _ ran
  exact spent.history later ends before bound valid place member

end Kernel.DescribeProof.InPlaceCalls
