import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. The descriptor words an access leaves

An access that passes the tests of a selected place writes no descriptor word
of a storage a cover selects a slot of: a write at or above such a word is at
or above the slot, and the word itself is no typed address.
-/

namespace Kernel.RowEditClass

variable {Ty : Type} [DecidableEq Ty]

theorem proper_of_prefix {a q : Place} (r : a.root = q.root) (lt : a.path.length < q.path.length)
    (p : a.path <+: q.path) : machineRel.properPrefix a q = true := by
  simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  exact ⟨⟨r, lt⟩, p⟩

theorem prefix_concat' {l₁ l₂ : List Nat} {a : Nat} (h : l₁ <+: l₂ ++ [a]) :
    l₁ = l₂ ++ [a] ∨ l₁ <+: l₂ := by
  first
    | exact List.prefix_concat_iff.mp h
    | (obtain ⟨t, ht⟩ := h
       rcases List.eq_nil_or_concat t with rfl | ⟨u, b, rfl⟩
       · left
         simpa using ht
       · right
         rw [← List.append_assoc] at ht
         exact ⟨u, (List.append_inj' ht rfl).1⟩)

/-- A place at a descriptor word of a storage is no typed address, so a place that covers the
word is above the storage or the word. -/
theorem word_covered {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {a Q : Place} {t : Ty}
    {i : Nat} (hi : i ≠ Layout.slots) (st : RowEdit.storageAt tc s rt Q = some t)
    (typed : (∃ ta, RowEdit.addressTy tc s rt a = some ta) ∨ a.path = [] ∨ rt a.root = none)
    (hc : a.covers (Q.below [i]) = true) : a.covers Q = true := by
  obtain ⟨hroot, hpre⟩ := ov_covers_iff.mp hc
  have hroot' : Q.root = a.root := hroot
  have hpre' : a.path <+: Q.path ++ [i] := hpre
  rcases prefix_concat' hpre' with heq | hp
  · exfalso
    rcases typed with ⟨ta, hta⟩ | hnil | hnone
    · have apart := RowEditAccess.word_apart st hi hta
      have h1 : a.root = Q.root := hroot'.symm
      have h2 : a.path = Q.path ++ [i] := heq
      have same : a = Q.below [i] := by
        calc a = ⟨a.root, a.path⟩ := rfl
          _ = ⟨Q.root, Q.path ++ [i]⟩ := by rw [h1, h2]
          _ = Q.below [i] := rfl
      rw [same, ov_covers_refl] at apart
      exact absurd apart (by decide)
    · rw [heq] at hnil
      simp at hnil
    · obtain ⟨hq, _⟩ := RowEdit.storage_facts st
      unfold RowEdit.addressTy at hq
      rw [← hroot'] at hnone
      simp [hnone] at hq
  · exact ov_covers_iff.mpr ⟨hroot', hp⟩

theorem len_ne_slots : Layout.len ≠ Layout.slots := by decide
theorem head_ne_slots : Layout.head ≠ Layout.slots := by decide
theorem cap_ne_slots : Layout.cap ≠ Layout.slots := by decide

/-- The words a cover's storages count, all but the slots. -/
theorem mem_words {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {Q z : Place}
    (hz : z ∈ (if (RowEdit.storageAt tc s rt Q).isSome then
      [Q.below [Layout.len], Q.below [Layout.head], Q.below [Layout.cap]] else [])) :
    (∃ t, RowEdit.storageAt tc s rt Q = some t) ∧ ∃ i, i ≠ Layout.slots ∧ z = Q.below [i] := by
  by_cases hs : (RowEdit.storageAt tc s rt Q).isSome = true
  · rw [if_pos hs] at hz
    refine ⟨Option.isSome_iff_exists.mp hs, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, len_ne_slots, rfl⟩
    · exact ⟨_, head_ne_slots, rfl⟩
    · exact ⟨_, cap_ne_slots, rfl⟩
  · rw [if_neg hs] at hz
    simp at hz

/-- An access that passes the tests of a selected place keeps the slots of its storages counted
filled: it writes no descriptor word of the storages a cover selects a slot of, nor of a range's
base. -/
theorem slot_words_kept {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {a : Access}
    {w : RowSelection Ty}
    (typed : (∃ ta, RowEdit.addressTy tc s rt a.place = some ta) ∨ a.place.path = [] ∨
      rt a.place.root = none)
    (targets : ∀ q ∈ w.targets, machineRel.properPrefix a.place q = false)
    (base : ∀ b ∈ w.held.base, a.place.covers b = false) :
    slotWordsKept tc s rt a w = true := by
  unfold slotWordsKept
  cases hh : (slotWords tc s rt w).any a.place.covers with
  | false => simp
  | true =>
    exfalso
    obtain ⟨z, hz, hcov⟩ := List.any_eq_true.mp hh
    unfold slotWords at hz
    cases hl : w.loc with
    | path p => simp [hl] at hz
    | cover anchor id suf =>
      simp only [hl, List.mem_append, List.mem_flatMap] at hz
      rcases hz with ⟨q, hq, hz⟩ | ⟨b, hb, hz⟩
      · rcases hrev : q.path.reverse with _ | ⟨j, _ | ⟨k, rest⟩⟩
        · simp [hrev] at hz
        · simp [hrev] at hz
        · simp only [hrev] at hz
          by_cases hk : (k == Layout.slots) = true
          · simp only [hk, ite_true] at hz
            obtain ⟨⟨t, st⟩, i, hi, rfl⟩ := mem_words hz
            have covers := word_covered hi st typed hcov
            -- the storage place is a proper prefix of the selected slot
            have qpath : q.path = rest.reverse ++ [k, j] := by
              have := congrArg List.reverse hrev
              simpa using this
            obtain ⟨hr, hp⟩ := ov_covers_iff.mp covers
            have hp' : a.place.path <+: rest.reverse := hp
            have bad := proper_of_prefix (a := a.place) (q := q) hr.symm
              (by
                have h1 := hp'.length_le
                rw [qpath, List.length_append]
                simp only [List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢
                omega)
              (by
                rw [qpath]
                exact hp'.trans ⟨[k, j], rfl⟩)
            rw [targets q hq] at bad
            exact absurd bad (by decide)
          · simp [hk] at hz
      · obtain ⟨⟨t, st⟩, i, hi, rfl⟩ := mem_words hz
        have covers := word_covered hi st typed hcov
        rw [base b (by simpa using hb)] at covers
        exact absurd covers (by decide)

end Kernel.RowEditClass
