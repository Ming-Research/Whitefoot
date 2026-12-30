import Whitefoot.Safety

/-! # A frame's uninterrupted presence on one execution prefix

Depth counts callers below the frame. Pushing a callee changes neither
this depth nor the strand. The ordinal returned by `born?` is meaningful
only on the history that supplied it. No event recording is required.
-/

namespace Kernel

structure FrameSlot where
  strand : StrandId
  depth : Nat
  act : ActId

namespace FrameSlot

variable {P C : Type} (slot : FrameSlot)

def frame? (m : Machine P) : Option (Frame P) := do
  let st ← m.strand? slot.strand
  st.frames.reverse[slot.depth]?

def live (m : Machine P) : Bool :=
  (slot.frame? m).any (fun f => f.act == slot.act)

/-- Cut zero is the initial machine. Each subsequent cut counts
successful steps from the start, including steps by other strands. -/
def born? (slot : FrameSlot) : List (Machine P) → Option Nat
  | [] => none
  | m :: prior =>
    if slot.live m then some ((born? slot prior).getD prior.length) else none

/-- Every intervening cut must be on this same newest-first history. -/
structure Through (first last : List (Machine P)) : Prop where
  ordered : first <:+ last
  present : ∀ m prior, first <:+ (m :: prior) → (m :: prior) <:+ last → slot.live m = true

variable {slot} {m n : Machine P} {before later : List (Machine P)} {k : Nat}

/-- Identify the executing frame at both cuts, including its position
below any callees during the interval. -/
structure Same (first last : List (Machine P)) (s t : StrandId)
    (x y : Strand P) (f g : Frame P) : Prop where
  strand : t = s
  depth : y.frames.tail.length = x.frames.tail.length
  number : g.act = f.act
  through : (FrameSlot.mk s x.frames.tail.length f.act).Through first last

theorem at_top {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    (found : m.strand? s = some st) (top : st.frames = f :: rest) :
    (FrameSlot.mk s rest.length f.act).live m = true := by
  have at_ : (rest.reverse ++ [f])[rest.length]? = some f := by
    rw [List.getElem?_append_right (by simp)]
    simp
  simp [live, frame?, found, top, List.reverse_cons, at_]

theorem born_live (birth : slot.born? (m :: before) = some k) : slot.live m = true := by
  rw [born?] at birth
  split at birth
  · assumption
  · cases birth

theorem born_lt : ∀ {ms : List (Machine P)} {k : Nat}, slot.born? ms = some k → k < ms.length
  | [], _, h => by cases h
  | m :: ms, k, h => by
    rw [born?] at h
    split at h
    · cases prev : slot.born? ms with
      | none => simp [prev] at h; simp [← h]
      | some j =>
        have bound := born_lt prev
        simp [prev] at h
        subst k
        exact Nat.lt_succ_of_lt bound
    · cases h

theorem Through.refl (live : slot.live m = true) :
    slot.Through (m :: before) (m :: before) := by
  refine ⟨List.suffix_refl _, fun n prior left right => ?_⟩
  have eq := right.eq_of_length (Nat.le_antisymm right.length_le left.length_le)
  cases eq
  exact live

theorem Through.restrict {first last a b : List (Machine P)}
    (h : slot.Through first last) (left : first <:+ a) (mid : a <:+ b) (right : b <:+ last) :
    slot.Through a b :=
  ⟨mid, fun n prior x y => h.present n prior (left.trans x) (y.trans right)⟩

theorem Through.trans {a b d : List (Machine P)}
    (h : slot.Through a b) (g : slot.Through b d) : slot.Through a d := by
  refine ⟨h.ordered.trans g.ordered, fun n prior left right => ?_⟩
  rcases Nat.le_total (n :: prior).length b.length with le | le
  · exact h.present n prior left (List.suffix_of_suffix_length_le right g.ordered le)
  · exact g.present n prior (List.suffix_of_suffix_length_le g.ordered right le) right

/-- A live slot at the final cut has the same ordinal as at an earlier
cut exactly when it never disappeared in between. -/
theorem born_iff (first : slot.born? (m :: before) = some k) :
    ∀ {last : List (Machine P)}, (m :: before) <:+ last →
      (slot.born? last = some k ↔ slot.Through (m :: before) last)
  | [], sub => by have := sub.length_le; simp at this
  | n :: tail, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [← eq]
      exact iff_of_true first (Through.refl (born_live first))
    have ih := born_iff first shorter
    have lt := Nat.lt_of_lt_of_le (born_lt first) shorter.length_le
    constructor
    · intro last
      have active := born_live last
      rw [born?, if_pos active] at last
      have prev : slot.born? tail = some k := by
        cases e : slot.born? tail with
        | none => simp [e] at last; omega
        | some j => simpa [e] using last
      refine ⟨sub, fun x xs left right => ?_⟩
      rcases List.suffix_cons_iff.mp right with same | earlier
      · cases same
        exact active
      · exact (ih.mp prev).present x xs left earlier
    · intro h
      have active := h.present n tail sub (List.suffix_refl _)
      have prev := ih.mpr (h.restrict (List.suffix_refl _) shorter (List.suffix_cons _ _))
      simp [born?, active, prev]

/-- An interruption ends the interval permanently. This also applies
when the last machine has the same frame at the same depth again. -/
theorem interrupted {first last : List (Machine P)} (birth : slot.born? (m :: before) = some k)
    (left : (m :: before) <:+ first) (middle : first <:+ (n :: later))
    (right : (n :: later) <:+ last) (gone : slot.live n = false) :
    slot.born? last ≠ some k := by
  intro same
  have active := ((born_iff birth ((left.trans middle).trans right)).mp same).present
    n later (left.trans middle) right
  simp [gone] at active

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
    rw [born?, if_pos active] at h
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
    rw [born?, if_pos active]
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

end FrameSlot
end Kernel
