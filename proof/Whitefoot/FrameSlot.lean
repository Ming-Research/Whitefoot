import Whitefoot.Interpreter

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

/-- Recover the particular strand and frame at a cut of the interval. -/
theorem live_frame (active : slot.live m = true) :
    ∃ x, m.strand? slot.strand = some x ∧ ∃ g ∈ x.frames, g.act = slot.act := by
  cases look : m.strand? slot.strand with
  | none => simp [live, frame?, look] at active
  | some x =>
    cases at_ : x.frames.reverse[slot.depth]? with
    | none => simp [live, frame?, look, at_] at active
    | some g =>
      exact ⟨x, rfl, g, List.mem_reverse.mp (List.mem_of_getElem? at_),
        by simpa [live, frame?, look, at_] using active⟩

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

/-- Compose only where both intervals share the entire intermediate
history and the frame occupying the intermediate position. -/
theorem Same.trans {a b d : List (Machine P)} {s t u : StrandId}
    {x y z : Strand P} {f g h : Frame P}
    (left : Same a b s t x y f g) (right : Same b d t u y z g h) :
    Same a d s u x z f h := by
  refine ⟨right.strand.trans left.strand, right.depth.trans left.depth,
    right.number.trans left.number, left.through.trans ?_⟩
  have next := right.through
  rw [left.strand, left.depth, left.number] at next
  exact next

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

end FrameSlot
end Kernel
