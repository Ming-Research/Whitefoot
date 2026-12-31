module

public import Whitefoot.StuckOwners

/-!
# What an executed row is stuck for

A row's execution is stuck at an access that is not defined, which chapter 7
excludes, or at an end the row itself gives. So a judgment of a row's own ends
(`RowEnds`) speaks of every reason its execution has.
-/

@[expose] public section


namespace Kernel

/-- A reason of chapter 7's is none of chapter 9's. -/
theorem ownership_not_l6 {why : String} (h : stuckOwner why = some .ownership) : ¬ L6Stuck why := by
  intro mem
  unfold stuckOwner at h
  rw [ite_eq_left (show why ∈ l6Reasons from mem)] at h
  cases h

variable {P : Type}

/-- A row each of whose ends that is not defined has a reason `out` admits is
stuck for such a reason, or at an access that is not defined. -/
theorem RowEnds.stuck {ctl : Control P → Prop} {out : String → Prop} {row : Row P} (h : RowEnds ctl out row) :
    ∀ {reach : StrandReach} {s : Store} {acc : List RowEvent} {why : String},
      execRow reach row s acc = .stuck why → out why ∨ stuckOwner why = some .ownership := by
  induction h with
  | read p k _ ih =>
    intro reach s acc why stuck
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · exact ih _ stuck
    · cases stuck
      exact .inr (by decide +kernel)
  | consume p k _ ih =>
    intro reach s acc why stuck
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · exact ih _ stuck
    · cases stuck
      exact .inr (by decide +kernel)
  | write p v n _ ih =>
    intro reach s acc why stuck
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · exact ih stuck
    · cases stuck
      exact .inr (by decide +kernel)
  | claim p u k _ ih =>
    intro reach s acc why stuck
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · split at stuck
      · exact ih _ stuck
      · split at stuck
        · exact ih _ stuck
        · cases stuck
          exact .inr (by decide +kernel)
    · cases stuck
      exact .inr (by decide +kernel)
  | outside why hw =>
    intro reach s acc why' stuck
    unfold execRow at stuck
    cases stuck
    exact .inl hw
  | finish c hc =>
    intro reach s acc why stuck
    unfold execRow at stuck
    cases stuck

end Kernel
