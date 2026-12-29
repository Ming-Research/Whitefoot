import Whitefoot.SafetyProof.MemberEntry
import Fixtures.JoinHandlePositions

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-! The examples discharge local facts by evaluating one machine at a
time. The finite certificates below are specific to these terminating
scripts. No bound or termination assumption occurs in MemberEntry.along. -/

def node (c : Script) (S : SitesOf Path') (y : StrandId) (m : Machine Pt) : Bool :=
  !stuckB c takeAll.solo m y && copyNamesAt c m && coveredInB S m && readsNoInput c m &&
    ((m.strand? y).all fun st => soloLocations c takeAll.solo m st) &&
    handlesCountedAt m && resourcesAt m

structure Local (c : Script) (S : SitesOf Path') (y : StrandId) (m : Machine Pt) : Prop where
  atMember : MemberEntry.At c takeAll S.view S.denotes y m
  live : StoredHandlesLive m
  counted : HandlesCountedIn m
  resources : ∀ st ∈ m.strands, MemberResources m st

theorem local_of_node {c : Script} {S : SitesOf Path'} {y : StrandId} {m : Machine Pt}
    (h : node c S y m = true) : Local c S y m := by
  simp only [node, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨stuck, names⟩, cov⟩, input⟩, loc⟩, counts⟩, res⟩ := h
  have live : storedHandlesLiveB m = true ∧ m.strands.all (pendingOwnedB m) = true := by
    simpa only [resourcesAt, Bool.and_eq_true] using res
  refine ⟨⟨not_stuck_of_stuckB stuck, ?_, copyNamesApart_of_copyNamesAt names y, ?_⟩,
    storedHandlesLive_of_storedHandlesLiveB live.1, handlesCounted_of_handlesCountedAt counts,
    fun _ mem => resources_of res mem⟩
  · cases hs : m.strand? y with
    | none =>
      intro st f fs store evs ctl hst
      rw [hs] at hst
      cases hst
    | some st =>
      have hid := id_of_strand? hs
      rw [hs] at loc
      have hloc : soloLocations c takeAll.solo m st = true := by simpa [Option.all] using loc
      have hin := List.all_eq_true.mp input st (mem_of_strand? hs)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hin
      have row := soloRow_of_soloLocations (env := takeAll) hloc
        (copyNamesApart_of_copyNamesAt names st.id) (hid.symm ▸ hs) hin.2
      rw [hid] at row
      exact row
  · intro i e a hi pre kind rel z k mem yes parentOf
    exact coveredIn_of_coveredInB cov i e a z k hi kind rel mem yes (prefix_trans parentOf pre)

def Checked (c : Script) (S : SitesOf Path') (y : StrandId) (m : Machine Pt) : Prop :=
  ∃ fuel, soloWalk c takeAll.solo y (node c S y) fuel m = true

theorem checkedStep {c : Script} {S : SitesOf Path'} {y : StrandId} {m n : Machine Pt}
    (h : Checked c S y m) (step : stepBy c takeAll.solo m y = some n) :
    Checked c S y n := by
  obtain ⟨_ | fuel, h⟩ := h
  · cases h
  simp only [soloWalk, Bool.and_eq_true, step] at h
  exact ⟨fuel, h.2⟩

theorem everyPrefix {c : Script} {S : SitesOf Path'} {y : StrandId} {k : MemberKey}
    {start last : Machine Pt} (birthAt : MemberStart c takeAll last y k start)
    (initial : Checked c S y start) :
    ¬ NoneTaken start ∧ ∀ n, StepsAlone c takeAll.solo y (fun _ => True) start n →
      Local c S y n := by
  refine ⟨MemberEntry.taken birthAt, ?_⟩
  intro n path
  obtain ⟨_ | fuel, h⟩ := MemberEntry.along (I := Checked c S y) path (fun _ _ => checkedStep) initial
  · cases h
  simp only [soloWalk, Bool.and_eq_true] at h
  exact local_of_node h.1

/-- Exercise the same induction with two handles at birth. The child's
solo cleanup leaves one handle, as its sibling has taken no step. -/
theorem frozen :
    ((mach innerS).obj? ([], 0)).map (·.handles) = some 2 ∧
    (childEnd.obj? ([], 0)).map (·.handles) = some 1 ∧
    Local prog views childId (mach innerS) ∧ Local prog views childId childEnd := by
  have h := everyPrefix (S := views) child_birth ⟨12, by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, h.2 _ (.refl _), h.2 _ child_alone⟩

end Probe.MemberEntryCase
