module

public import Whitefoot.Safety

/-! # Installation edges on execution histories -/

@[expose] public section


namespace Kernel
namespace FrameSlot

variable {P C : Type} {slot : FrameSlot} {m : Machine P} {before : List (Machine P)}

variable [Code C P] {c : C} {env : Env} {start : Machine P}

/-- Both cuts are related by the very steps of this execution. -/
theorem interval : ∀ {last : Machine P} {tail : List (Machine P)},
    ExecutionFrom c env start (last :: tail) → (m :: before) <:+ (last :: tail) →
    ExecutionFrom c env start (m :: before) ∧ Reaches c env m last
  | last, [], history, sub => by
    have eq := sub.eq_of_length (by have le := sub.length_le; simp only [List.length_cons, List.length_nil] at le ⊢; omega)
    cases eq
    exact ⟨history, .refl _⟩
  | last, prev :: tail, history, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact ⟨history, .refl _⟩
    rw [ExecutionFrom] at history
    obtain ⟨⟨src, step⟩, prior⟩ := history
    obtain ⟨ex, since⟩ := interval prior shorter
    exact ⟨ex, since.tail step⟩

/-- The oldest cut of this continuous interval. Its predecessor, if
any, lacks this activation at this position. -/
theorem oldest : ∀ {ms : List (Machine P)} {k : Nat}, slot.born? ms = some k →
    ∃ u prior, (u :: prior) <:+ ms ∧ prior.length = k ∧ slot.live u = true ∧
      slot.born? prior = none
  | [], _, h => by cases h
  | u :: prior, k, h => by
    have active := born_live h
    rw [born?, ite_eq_left active] at h
    cases prev : slot.born? prior with
    | none =>
      simp [prev] at h
      exact ⟨u, prior, List.suffix_refl _, h, active, prev⟩
    | some j =>
      simp [prev] at h
      subst k
      obtain ⟨v, earlier, sub, len, present, absent⟩ := oldest prev
      exact ⟨v, earlier, sub.trans (List.suffix_cons _ _), len, present, absent⟩

/-- A noninitial interval begins at a scheduled edge of the same
execution. The cut includes all earlier machines, even without tracing. -/
theorem installed (history : ExecutionFrom c env start (m :: before))
    (active : slot.live m = true) :
    ∃ u prior, slot.Through (u :: prior) (m :: before) ∧
      slot.born? (m :: before) = some prior.length ∧ Reaches c env u m ∧
      ((prior = [] ∧ u = start) ∨
        ∃ v earlier src, prior = v :: earlier ∧ slot.live v = false ∧
          stepAt c env v src = some u ∧ ExecutionFrom c env start (v :: earlier)) := by
  have birth : slot.born? (m :: before) = some ((slot.born? before).getD before.length) := by
    rw [born?, ite_eq_left active]
  obtain ⟨u, prior, sub, len, present, absent⟩ := oldest birth
  have first : slot.born? (u :: prior) = some prior.length := by simp [born?, present, absent]
  rw [← len] at birth
  obtain ⟨ex, since⟩ := interval history sub
  refine ⟨u, prior, (born_iff first sub).mp birth, birth, since, ?_⟩
  cases prior with
  | nil => exact .inl ⟨rfl, ex⟩
  | cons v earlier =>
    rw [ExecutionFrom] at ex
    obtain ⟨⟨src, step⟩, earlierEx⟩ := ex
    refine .inr ⟨v, earlier, src, rfl, ?_, step, earlierEx⟩
    cases live : slot.live v with
    | false => rfl
    | true => simp [born?, live] at absent

/-- The cut just after installation includes its complete predecessor
history. An initial slot has no predecessor. -/
structure InstalledAt (slot : FrameSlot) (u : Machine P) (prior last : List (Machine P)) : Prop where
  absent : slot.born? prior = none
  stays : slot.Through (u :: prior) last

variable {u v : Machine P} {prior earlier last later : List (Machine P)}

theorem InstalledAt.ordinal (h : slot.InstalledAt u prior last) :
    slot.born? last = some prior.length := by
  have active := h.stays.present u prior (List.suffix_refl _) h.stays.ordered
  have birth : slot.born? (u :: prior) = some prior.length := by
    simp [born?, active, h.absent]
  exact (born_iff birth h.stays.ordered).mpr h.stays

theorem InstalledAt.unique (h : slot.InstalledAt u prior last)
    (other : slot.InstalledAt v earlier last) : u :: prior = v :: earlier := by
  have len : prior.length = earlier.length := Option.some.inj (h.ordinal.symm.trans other.ordinal)
  have eq : (u :: prior).length = (v :: earlier).length := by simp [len]
  exact (List.suffix_of_suffix_length_le h.stays.ordered other.stays.ordered (Nat.le_of_eq eq)).eq_of_length eq

theorem InstalledAt.extend (h : slot.InstalledAt u prior last) (more : slot.Through last later) :
    slot.InstalledAt u prior later :=
  ⟨h.absent, h.stays.trans more⟩

/-- Recover the unique cut on the given execution. The step into this
cut is needed only for a noninitial installation. -/
theorem installation (history : ExecutionFrom c env start (m :: before))
    (active : slot.live m = true) :
    ∃ u prior, slot.InstalledAt u prior (m :: before) ∧
      ((prior = [] ∧ u = start) ∨
        ∃ v earlier src, prior = v :: earlier ∧ slot.live v = false ∧
          stepAt c env v src = some u ∧ ExecutionFrom c env start (v :: earlier)) := by
  obtain ⟨u, prior, stays, _, _, edge⟩ := installed history active
  refine ⟨u, prior, ⟨?_, stays⟩, edge⟩
  rcases edge with ⟨rfl, _⟩ | ⟨v, earlier, src, rfl, gone, _, _⟩
  · rfl
  · simp [born?, gone]

/-- Carry the same installation from entry to dispatch, even when
other frames temporarily cover the entry frame. -/
theorem Same.installation {n : Machine P} {s t : StrandId} {x y : Strand P} {f g : Frame P}
    (h : Same (m :: before) (n :: later) s t x y f g)
    (history : ExecutionFrom c env start (n :: later)) :
    ∃ u prior, (FrameSlot.mk s x.frames.tail.length f.act).InstalledAt u prior (m :: before) ∧
      (FrameSlot.mk t y.frames.tail.length g.act).InstalledAt u prior (n :: later) := by
  have active := h.through.present m before (List.suffix_refl _) h.through.ordered
  obtain ⟨u, prior, first, _⟩ := FrameSlot.installation (interval history h.through.ordered).1 active
  refine ⟨u, prior, first, ?_⟩
  rw [h.strand, h.depth, h.number]
  exact first.extend h.through

end FrameSlot
end Kernel
