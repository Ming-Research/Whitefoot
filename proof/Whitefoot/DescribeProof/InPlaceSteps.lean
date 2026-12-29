import Whitefoot.DescribeProof.Forms.Writing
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
