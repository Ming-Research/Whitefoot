module

public import Whitefoot.DescribeProof.Forms.ObjectStatements
public import Whitefoot.DescribeProof.Formed.Targets

/-! # The return point of a delivery stays inside the branch -/

@[expose] public section

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

/-- A delivery saves its own position even when its successor leaves
no bindings. Phase one takes the edge out of the branch. -/
theorem delivery_continuation {fn : SourceFn} {pos : SPos}
    (give : prodAt fn.body pos = some "give_stmt") (q : Arrival) :
    stmtContinuation posInfo fn pos q = ((pos, 1), []) := by
  obtain ⟨t, found, kind⟩ := Option.map_eq_some_iff.mp give
  unfold stmtContinuation
  apply ite_eq_right
  exact fun h => h.2 (by simp [posInfo, found, kind])

theorem deliveries_stay {fn : SourceFn} {pos : SPos} : DeliveriesStay fn pos := by
  intro give _ _ q _ _
  rw [delivery_continuation give q]
  obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.mp give
  exact stays_here found

end Kernel.FormsProof
