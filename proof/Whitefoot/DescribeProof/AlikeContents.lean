import Whitefoot.DescribeStatements
import Whitefoot.StateProof.Header.Observed

/-!
# Contents alike but at some paths (part L8, #2024)

`versionsFollow` compares the version of a reference parameter's referent with
what the store holds there by `ownedAlike`: one shape and the same values, but
at and below the paths `free` admits. Here is what a transfer that makes a new
version needs of it.

- `alike_self`: each content is alike with itself.
- `alike_more`: contents stay alike where more paths are free.
- `alike_mix`: where a content is alike with what the store holds, so is each
  mix of the two (`Mix`), which a loop's header makes of the version on
  entering and what the store holds at the places the loop writes.

`SlotAlike` is the same of contents that may be absent.
-/

namespace Kernel

namespace FormsProof

open StateProof

variable {free free' : Path → Bool}

/-- `ownedAlike` of two contents that may be absent: a content and none differ
only where the path is free. -/
def SlotAlike (free : Path → Bool) (at_ : Path) : Option Owned → Option Owned → Prop
  | some x, some y => ownedAlike free at_ x y = true
  | none, none => True
  | _, _ => free at_ = true

theorem alike_free {at_ : Path} (h : free at_ = true) (x y : Owned) : ownedAlike free at_ x y = true := by
  unfold ownedAlike
  rw [h, Bool.true_or]

theorem slot_free {at_ : Path} (h : free at_ = true) : ∀ x y : Option Owned, SlotAlike free at_ x y
  | some x, some y => alike_free h x y
  | none, none => trivial
  | some _, none => h
  | none, some _ => h

/-- Parts are alike where they are as many and each is. -/
theorem parts_slots {at_ : Path} : ∀ (ps qs : Parts) (k : Nat), partsAlike free at_ k ps qs = true →
    ps.length = qs.length ∧ ∀ i, SlotAlike free (at_ ++ [k + i]) (ps.get? i).join (qs.get? i).join
  | .nil, .nil, _, _ => ⟨rfl, fun _ => trivial⟩
  | .nil, .vacant _, _, h => by simp [partsAlike] at h
  | .nil, .full _ _, _, h => by simp [partsAlike] at h
  | .vacant _, .nil, _, h => by simp [partsAlike] at h
  | .full _ _, .nil, _, h => by simp [partsAlike] at h
  | .vacant ps, .vacant qs, k, h => by
    unfold partsAlike at h
    obtain ⟨len, each⟩ := parts_slots ps qs (k + 1) h
    refine ⟨congrArg (· + 1) len, fun i => ?_⟩
    cases i with
    | zero => exact trivial
    | succ i =>
      have one := each i
      rw [Nat.add_assoc, Nat.add_comm 1 i] at one
      exact one
  | .full v ps, .full w qs, k, h => by
    unfold partsAlike at h
    rw [Bool.and_eq_true] at h
    obtain ⟨len, each⟩ := parts_slots ps qs (k + 1) h.2
    refine ⟨congrArg (· + 1) len, fun i => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i =>
      have one := each i
      rw [Nat.add_assoc, Nat.add_comm 1 i] at one
      exact one
  | .vacant ps, .full _ qs, k, h => by
    unfold partsAlike at h
    rw [Bool.and_eq_true] at h
    obtain ⟨len, each⟩ := parts_slots ps qs (k + 1) h.2
    refine ⟨congrArg (· + 1) len, fun i => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i =>
      have one := each i
      rw [Nat.add_assoc, Nat.add_comm 1 i] at one
      exact one
  | .full _ ps, .vacant qs, k, h => by
    unfold partsAlike at h
    rw [Bool.and_eq_true] at h
    obtain ⟨len, each⟩ := parts_slots ps qs (k + 1) h.2
    refine ⟨congrArg (· + 1) len, fun i => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i =>
      have one := each i
      rw [Nat.add_assoc, Nat.add_comm 1 i] at one
      exact one

theorem slots_parts {at_ : Path} : ∀ (ps qs : Parts) (k : Nat), ps.length = qs.length →
    (∀ i, SlotAlike free (at_ ++ [k + i]) (ps.get? i).join (qs.get? i).join) → partsAlike free at_ k ps qs = true
  | .nil, .nil, _, _, _ => by unfold partsAlike; rfl
  | .nil, .vacant _, _, h, _ => by simp [Parts.length] at h
  | .nil, .full _ _, _, h, _ => by simp [Parts.length] at h
  | .vacant _, .nil, _, h, _ => by simp [Parts.length] at h
  | .full _ _, .nil, _, h, _ => by simp [Parts.length] at h
  | .vacant ps, .vacant qs, k, h, each => by
    unfold partsAlike
    refine slots_parts ps qs (k + 1) (Nat.succ.inj h) fun i => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact each (i + 1)
  | .full v ps, .full w qs, k, h, each => by
    unfold partsAlike
    rw [Bool.and_eq_true]
    refine ⟨each 0, slots_parts ps qs (k + 1) (Nat.succ.inj h) fun i => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact each (i + 1)
  | .vacant ps, .full _ qs, k, h, each => by
    unfold partsAlike
    rw [Bool.and_eq_true]
    refine ⟨each 0, slots_parts ps qs (k + 1) (Nat.succ.inj h) fun i => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact each (i + 1)
  | .full _ ps, .vacant qs, k, h, each => by
    unfold partsAlike
    rw [Bool.and_eq_true]
    refine ⟨each 0, slots_parts ps qs (k + 1) (Nat.succ.inj h) fun i => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact each (i + 1)

/-- Two contents are alike where the path is free, where they are one, and
where they are sequences of one kind whose parts are alike. -/
theorem alike_cases {at_ : Path} {x y : Owned} (h : ownedAlike free at_ x y = true) :
    free at_ = true ∨ x = y ∨ ∃ heap tag ps qs, x = .agg heap tag ps ∧ y = .agg heap tag qs ∧
      partsAlike free at_ 0 ps qs = true := by
  unfold ownedAlike at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · right
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact .inr ⟨_, _, _, _, rfl, rfl, h⟩
    · exact .inl (of_decide_eq_true h)
    · exact .inl (of_decide_eq_true h)

theorem alike_agg {at_ : Path} {heap : Bool} {tag : Nat} {ps qs : Parts} (h : partsAlike free at_ 0 ps qs = true) :
    ownedAlike free at_ (.agg heap tag ps) (.agg heap tag qs) = true := by
  unfold ownedAlike
  simp [h]

mutual

theorem alike_self : ∀ (x : Owned) (at_ : Path), ownedAlike free at_ x x = true
  | .agg _ _ ps, at_ => alike_agg (parts_self ps at_ 0)
  | .int .., _ => by unfold ownedAlike; simp
  | .float .., _ => by unfold ownedAlike; simp
  | .unit, _ => by unfold ownedAlike; simp
  | .handle _, _ => by unfold ownedAlike; simp
  | .keyed _, _ => by unfold ownedAlike; simp

theorem parts_self : ∀ (ps : Parts) (at_ : Path) (k : Nat), partsAlike free at_ k ps ps = true
  | .nil, _, _ => by unfold partsAlike; rfl
  | .vacant ps, at_, k => by
    unfold partsAlike
    exact parts_self ps at_ (k + 1)
  | .full v ps, at_, k => by
    unfold partsAlike
    rw [alike_self v (at_ ++ [k]), parts_self ps at_ (k + 1)]
    rfl

end

theorem slot_self : ∀ (x : Option Owned) (at_ : Path), SlotAlike free at_ x x
  | some x, at_ => alike_self x at_
  | none, _ => trivial

mutual

theorem alike_more (more : ∀ q, free q = true → free' q = true) : ∀ (x y : Owned) (at_ : Path),
    ownedAlike free at_ x y = true → ownedAlike free' at_ x y = true
  | .agg heap tag ps, y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, qs, eq, rfl, h⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq
      exact alike_agg (parts_more more ps qs at_ 0 h)
  | .int .., y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, _, eq, _, _⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq
  | .float .., y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, _, eq, _, _⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq
  | .unit, y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, _, eq, _, _⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq
  | .handle _, y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, _, eq, _, _⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq
  | .keyed _, y, at_, h => by
    rcases alike_cases h with h | rfl | ⟨_, _, _, _, eq, _, _⟩
    · exact alike_free (more _ h) _ _
    · exact alike_self _ _
    · cases eq

theorem parts_more (more : ∀ q, free q = true → free' q = true) : ∀ (ps qs : Parts) (at_ : Path) (k : Nat),
    partsAlike free at_ k ps qs = true → partsAlike free' at_ k ps qs = true
  | .nil, .nil, _, _, _ => by unfold partsAlike; rfl
  | .nil, .vacant _, _, _, h => by simp [partsAlike] at h
  | .nil, .full _ _, _, _, h => by simp [partsAlike] at h
  | .vacant _, .nil, _, _, h => by simp [partsAlike] at h
  | .full _ _, .nil, _, _, h => by simp [partsAlike] at h
  | .vacant ps, .vacant qs, at_, k, h => by
    unfold partsAlike at h ⊢
    exact parts_more more ps qs at_ (k + 1) h
  | .full v ps, .full w qs, at_, k, h => by
    unfold partsAlike at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨alike_more more v w _ h.1, parts_more more ps qs at_ (k + 1) h.2⟩
  | .vacant ps, .full _ qs, at_, k, h => by
    unfold partsAlike at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨more _ h.1, parts_more more ps qs at_ (k + 1) h.2⟩
  | .full _ ps, .vacant qs, at_, k, h => by
    unfold partsAlike at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨more _ h.1, parts_more more ps qs at_ (k + 1) h.2⟩

end

/-- A mix of two alike contents is alike with the second. -/
theorem alike_mix {o x z : Owned} (mix : Mix o x z) : ∀ at_ : Path, ownedAlike free at_ o x = true →
    ownedAlike free at_ z x = true := by
  induction mix with
  | left o x => exact fun _ h => h
  | right o x => exact fun at_ _ => alike_self x at_
  | parts o x z head one both mixed ih =>
    intro at_ h
    rcases alike_cases h with h | rfl | ⟨heap, tag, ps, qs, rfl, rfl, alike⟩
    · exact alike_free h _ _
    · rw [(Mix.parts o o z head one both mixed).self rfl]
      exact alike_self o at_
    · obtain ⟨len, slots⟩ := parts_slots ps qs 0 alike
      have shape : ∃ rs : Parts, z = .agg heap tag rs ∧ rs.length = qs.length := by
        rcases head with head | head
        · cases head with
          | agg _ _ _ rs same => exact ⟨rs, rfl, same.symm.trans len⟩
        · cases head with
          | agg _ _ _ rs same => exact ⟨rs, rfl, same.symm⟩
      obtain ⟨rs, rfl, size⟩ := shape
      refine alike_agg (slots_parts rs qs 0 size fun i => ?_)
      have slot := slots i
      have one := one i
      have both := both i
      have ih := ih i
      rw [at_part, at_part, at_part] at one
      rw [at_part, at_part, at_part] at both
      rw [at_part, at_part, at_part] at ih
      generalize (ps.get? i).join = p at slot one both ih
      generalize (qs.get? i).join = q at slot one both ih ⊢
      generalize (rs.get? i).join = r at one both ih ⊢
      cases p with
      | none =>
        rcases one (.inl rfl) with rfl | rfl
        · exact slot
        · exact slot_self _ _
      | some a =>
        cases q with
        | none =>
          rcases one (.inr rfl) with rfl | rfl
          · exact slot
          · exact slot_self _ _
        | some b =>
          obtain ⟨c, rfl⟩ := both a b rfl rfl
          exact ih a b c rfl rfl rfl _ slot

/-- The same of contents that may be absent, where more paths are free. -/
theorem slot_mix (more : ∀ q, free q = true → free' q = true) {at_ : Path} {o x z : Option Owned}
    (h : SlotAlike free at_ o x) (mix : OMix o x z) : SlotAlike free' at_ z x := by
  have grown : ∀ {u : Option Owned}, SlotAlike free at_ u x → SlotAlike free' at_ u x := by
    intro u h
    cases u with
    | none =>
      cases x with
      | none => exact trivial
      | some _ => exact more _ h
    | some _ =>
      cases x with
      | none => exact more _ h
      | some _ => exact alike_more more _ _ _ h
  rcases mix with rfl | rfl | ⟨u, v, w, rfl, rfl, rfl, mix⟩
  · exact grown h
  · exact slot_self _ _
  · exact grown (u := some w) (alike_mix mix at_ h)

end FormsProof

end Kernel
