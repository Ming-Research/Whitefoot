import Whitefoot.DescribeProof.Forms.Writing
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.InPlaceReturns

/-!
# Starting the statement rules at a completed operation (#2192)

The operation leaves the argument arrival's placements in force.
Its result can feed the same branch rule as any other expression.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)} {inputs : SValuation → Prop}
  {a : ArrivalAt (R.setting src)}

/-- A continuation starts with no further acts taken. -/
theorem after_call (edge : EdgeFrom R src m prior s f st a inputs)
    (place : a.place = (R.reading src m prior s f).place) :
    AlongFrom R src m prior s f st inputs (some a) [] a inputs :=
  ⟨edge, .nil _ _ _, fun _ _ _ r => .inl (congrFun place r)⟩

/-- The argument store and the operation's records are exactly the cut
before the statement consumes its result. The trace at this cut excludes
any subsequent writes by the statement. -/
theorem stood_after_call (reads : ReadsTrace (R.setting src) (R.history src))
    {strand : Strand SourcePt} (running : m.strand? s = some strand)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (named : (R.source src).fn? f.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e) {k : Held → Row SourcePt}
    (shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel e k)
    {callee : String} {targs : List String} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R src m s f callee targs a.store own r) :
    Stood R src m s f st strand (k (.owned r)) own []
      { a with history := R.history src (m.afterRow s a.store own).trace } := by
  obtain ⟨_, _, _, _, _, _, _, found, named', read', item', _, _, walk⟩ := called
  cases running.symm.trans found
  cases named.symm.trans named'
  cases read.symm.trans read'
  cases item.symm.trans item'
  refine ⟨?_, fun root _ => ?_⟩
  · rw [shape]
    obtain ⟨fin, ran, passes⟩ := ends_expr (P := SourcePt) (r := strand.reach)
      (R.params src) (R.source src) f.readAct scope fuel e m.store
    cases fin with
    | gives t events x =>
      obtain ⟨rfl, rfl, rfl⟩ := Walks.gives_same heldMark_names walk ran
      exact passes k
    | stops why =>
      have stop := ran (fun h => .finish (heldMark h)) []
      rw [walk (fun h => .finish (heldMark h)) [], execRow] at stop
      contradiction
  · rw [afterRow_events]
    exact (reads _ (.binding f.readAct root.1)).1

/-- Both outcomes of a test use the actual result in the continuation. -/
theorem after_test (edge : EdgeFrom R src m prior s f st a inputs)
    (place : a.place = (R.reading src m prior s f).place)
    {v site : String} {truth : Bool}
    (typed : st.tyOf (st.canon v) = some (R.setting src).truth)
    (value : ∀ w, inputs w → CoversUnder (R.setting src) st a w →
      contentIn (evalAll (R.setting src) w st) (st.canon v) = some (.owned (Owned.bool truth))) :
    AlongFrom R src m prior s f st inputs (some a) [.branch v truth site] a
      (FromAct st (.branch v truth site) a a inputs) :=
  branch_along (after_call edge place) (taken_branch (truth := truth) typed value)

end Kernel.DescribeProof.InPlaceCalls
