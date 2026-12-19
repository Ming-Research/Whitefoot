import Whitefoot.ConcurrencyLemmas

/-! # Transfer of ordinary steps and cleanup (#1033)

The actual queue selects the same branch as in `stepStrand`, even if
the isolated strand has already finished its cleanup.
-/

namespace Kernel

theorem memberStepTransfers_of (rows : MemberRowTransfers) (pending : MemberPendingTransfers) :
    MemberStepTransfers := by
  intro C P Q _ c env J V den T m facts y k st
  cases h : st.pending with
  | nil => exact rows C P Q c env J V den T m facts y k st h
  | cons p ps => exact pending C P Q c env J V den T m facts y k st (by simp [h])

end Kernel
