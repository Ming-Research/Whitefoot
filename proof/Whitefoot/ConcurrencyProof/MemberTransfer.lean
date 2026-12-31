module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.MemberRows
public import Whitefoot.ConcurrencyProof.MemberPending

/-! # Transfer of ordinary steps and cleanup (#1033)

The actual queue selects the same branch as in `stepStrand`, even if
the isolated strand has already finished its cleanup.
-/

@[expose] public section


namespace Kernel

theorem memberStepTransfers_of (rows : MemberRowTransfers) (pending : MemberPendingTransfers) :
    MemberStepTransfers := by
  intro C P Q _ c env J V den T m facts y k st
  cases h : st.pending with
  | nil => exact rows C P Q c env J V den T m facts y k st h
  | cons p ps => exact pending C P Q c env J V den T m facts y k st (by simp [h])

/-- An ordinary step or a cleanup step of a member is defined in the actual run
and advances its position. -/
theorem memberStepTransfers : MemberStepTransfers :=
  memberStepTransfers_of memberRowTransfers memberPendingTransfers

end Kernel
