/- Research record for #2410, not part of the build. Run as
`Fixtures/MemberArrival.lean` on a trial above #2363's c2cba0cf2c at
91df02c10d, run 53053294391. It leaves once the arrival is proved in
proof/Whitefoot. See 2410.md. -/
module

public import Whitefoot.ConcurrencyProof.MemberConsequences
public import Whitefoot.ReferenceLedger

/-! # A taken member's arrival after a joined inner group [PAR-1, WAIT-2] (#2410)

`memberPrefixesMatch` compares a taken member with its run alone at one
prefix. Where the member runs a row next, its run alone stands at the same
row with the same frames, whatever inner sites it joined before. -/

@[expose] public section


namespace Probe.MemberArrival

open Kernel

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m : Machine P} {y : StrandId} {k : MemberKey}

/-- The two sides of a position run the same row next. -/
theorem sameRow {st : Strand P} {start n : Machine P} {g : Frame P}
    (pos : MemberPosition c env m y k st start n) (top : rowFrame? m (.strand y) = some g) :
    rowFrame? n (.strand y) = some g ∧
      (n.strand? y).map (·.frames) = (m.strand? y).map (·.frames) := by
  obtain ⟨t, look, ⟨frames, _, _, pending, head, _, mode, _⟩, _⟩ := pos.control
  have get := pos.strand
  simp only [rowFrame?, get, Option.bind_some] at top
  split at top
  · rename_i empty _
    have none_ : t.pending = [] := by
      cases h : t.pending with
      | nil => rfl
      | cons p ps =>
        have yes : p.programPlace n = true := head p (by simp [h])
        simp [empty, h, yes] at pending
    refine ⟨?_, ?_⟩
    · simp only [rowFrame?, look, Option.bind_some, none_, mode]
      rw [← frames]
      exact top
    · rw [look, get]
      exact congrArg some frames.symm
  · cases top

/-- No fact of the step at hand or of a later one is taken, and none of
another environment. Values the member reads there agree by `MemberPosition`. -/
theorem arrives (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) {st : Strand P}
    (look : m.strand? y = some st) (active : st.completed = false) {g : Frame P}
    (top : rowFrame? m (.strand y) = some g) :
    ∃ start n, MemberPosition c env m y k st start n ∧ rowFrame? n (.strand y) = some g ∧
      (n.strand? y).map (·.frames) = (m.strand? y).map (·.frames) := by
  rcases memberPrefixesMatch C P Q c env J V den T m facts y k st member taken live look active with
    ⟨start, n, pos⟩ | ⟨b, ids, n, wait⟩
  · exact ⟨start, n, pos, sameRow pos top⟩
  · have get := wait.current
    have mode := wait.waiting
    have empty := wait.pending
    simp [rowFrame?, get, mode, empty] at top

/-- Against a cell that is a whole binding only the root of a place counts, so
no value of its offsets does. -/
theorem overlaps_whole {z : Place} {r : Root} : z.overlaps ⟨r, []⟩ = true ↔ z.root = r := by
  constructor
  · intro h
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact h.1.symm
    · exact h.1
  · rintro rfl
    simp [Place.overlaps, Place.covers]

#print axioms arrives
#print axioms overlaps_whole

end Probe.MemberArrival
