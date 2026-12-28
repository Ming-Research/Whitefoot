import Whitefoot.ConcurrencyProof.MembersNeverWait
import Whitefoot.StuckOwners
import Fixtures.ConcurrencyCounterexamples

/-!
# A member's waiting step (`MembersNeverWait`)

`memberWaitsB` decides `MemberWaits` on one machine. The member that ends the
execution (`memberEnds`) is stuck there and its site meets no view that
permits it; a member whose host call does not wait takes the call and is never
such a member; and a code can give the machine's text for a member's waiting
call (`whyMemberHost`) as a row's own, with no member at all, so the text alone
says nothing of members.
-/

namespace Probe.MemberStops

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples

variable {C P : Type} [Code C P]

/-- Whether strand `s` of `m` is a member whose next step waits. -/
def memberWaitsB (c : C) (m : Machine P) (s : StrandId) : Bool :=
  m.ended.isNone &&
    match m.strand? s with
    | none => false
    | some st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        st.member && !st.completed &&
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .ok _ _ ctl => ctl.waits
          | .stuck _ => false
      | _, _, _ => false

theorem memberWaitsB_sound {c : C} {m : Machine P} {s : StrandId} (h : memberWaitsB c m s = true) :
    MemberWaits c m s := by
  unfold memberWaitsB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ended, h⟩ := h
  refine ⟨Option.isNone_iff_eq_none.mp ended, ?_⟩
  split at h
  · cases h
  · rename_i st get
    split at h
    · rename_i f fs mode pending frames
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨member, live⟩, h⟩ := h
      split at h
      · rename_i store evs ctl row
        exact ⟨st, f, fs, store, evs, ctl, get, member, by simpa using live, mode, pending, frames, row, h⟩
      · cases h
    · cases h

theorem memberWaitsB_complete {c : C} {m : Machine P} {s : StrandId} (h : MemberWaits c m s) :
    memberWaitsB c m s = true := by
  obtain ⟨ended, st, f, fs, store, evs, ctl, get, member, live, mode, pending, frames, row, wait⟩ := h
  simp [memberWaitsB, ended, get, mode, pending, frames, member, live, row, wait]

-- The member that ends the execution waits at every machine at which it is
-- stuck, and `SitesFaithfulIn` refuses the views that permitted its site.
#guard (machinesOf memberEnds takeAll).any fun m => memberWaitsB memberEnds m [1]
#guard (machinesOf memberEnds takeAll).all fun m =>
  match stepStrand memberEnds takeAll m [1] with
  | .stop (.stuck why) => why == whyMemberHost && memberWaitsB memberEnds m [1]
  | _ => !memberWaitsB memberEnds m [1]
#guard (machinesOf memberEnds takeAll).any fun m => memberWaitsB memberEnds m [1] &&
  !sitesFaithfulAt pathJudges (oneSite [{ accesses := [] }, { accesses := [] }]) memberEnds m

/-- Two members, the second of which makes a host call that does not wait. -/
def memberCalls : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 1), []), ((1, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .finish (.host "k" [] false (v a "q") [] (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- It takes the call, both members complete, and no machine has a member whose
-- next step waits.
#guard !(finals memberCalls takeAll).isEmpty && (finals memberCalls takeAll).all (·.ended.isSome)
#guard (machinesOf memberCalls takeAll).any fun m =>
  (m.strand? [1]).any (·.completed) && !(history m.trace).isEmpty
#guard (machinesOf memberCalls takeAll).all fun m => m.strands.all fun st => !memberWaitsB memberCalls m st.id

/-- An entry whose row is not defined, for the text of a member's waiting
call. -/
def givesText : Script := ⟨[[fun _ => .outside whyMemberHost]]⟩

#guard match stepStrand givesText {} (Machine.start givesText : Machine Pt) [] with
  | .stop (.stuck why) => why == whyMemberHost
  | _ => false
#guard stuckOwner whyMemberHost == some .contexts

example : ¬ MemberWaits givesText (Machine.start givesText : Machine Pt) [] := by
  intro h
  have no := memberWaitsB_complete h
  have : memberWaitsB givesText (Machine.start givesText : Machine Pt) [] = false := by
    first | rfl | decide
  rw [this] at no
  cases no

end Probe.MemberStops
