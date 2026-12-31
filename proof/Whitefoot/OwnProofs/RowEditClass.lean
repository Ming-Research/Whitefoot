module

public import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. The descriptor words an access leaves

An access that passes the tests of a selected place writes no descriptor word
of a storage a cover selects a slot of: a write at or above such a word is at
or above the slot, and the word itself is no typed address.
-/

@[expose] public section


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

omit [DecidableEq Ty] in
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

omit [DecidableEq Ty] in
/-- The words a cover's storages count, all but the slots. -/
theorem mem_words {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {Q z : Place}
    (hz : z ∈ (if (RowEdit.storageAt tc s rt Q).isSome then
      [Q.below [Layout.len], Q.below [Layout.head], Q.below [Layout.cap]] else [])) :
    (∃ t, RowEdit.storageAt tc s rt Q = some t) ∧ ∃ i, i ≠ Layout.slots ∧ z = Q.below [i] := by
  by_cases hs : (RowEdit.storageAt tc s rt Q).isSome = true
  · rw [ite_eq_left hs] at hz
    refine ⟨Option.isSome_iff_exists.mp hs, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, len_ne_slots, rfl⟩
    · exact ⟨_, head_ne_slots, rfl⟩
    · exact ⟨_, cap_ne_slots, rfl⟩
  · rw [ite_eq_right hs] at hz
    simp at hz

omit [DecidableEq Ty] in
/-- An access that covers a descriptor word of a storage with a selected slot, or of a range's
base, only where it covers the storage (`above`) keeps the slots counted filled where it passes the
tests of the selection. -/
theorem slot_words_above {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {a : Access}
    {w : RowSelection Ty}
    (above : ∀ (Q : Place) (t : Ty) (i : Nat), i ≠ Layout.slots → RowEdit.storageAt tc s rt Q = some t →
      ((∃ j, Q.below [Layout.slots, j] ∈ w.targets) ∨ Q ∈ w.held.basePlace) →
      a.place.covers (Q.below [i]) = true → a.place.covers Q = true)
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
    | cover anchor id suf _ =>
      simp only [hl, List.mem_append, List.mem_flatMap] at hz
      rcases hz with ⟨q, hq, hz⟩ | ⟨b, hb, hz⟩
      · rcases hrev : q.path.reverse with _ | ⟨j, _ | ⟨k, rest⟩⟩
        · simp [hrev] at hz
        · simp [hrev] at hz
        · simp only [hrev] at hz
          by_cases hk : (k == Layout.slots) = true
          · simp only [hk, ite_true] at hz
            obtain ⟨⟨t, st⟩, i, hi, rfl⟩ := mem_words hz
            have qpath : q.path = rest.reverse ++ [k, j] := by
              have := congrArg List.reverse hrev
              simpa using this
            have slot : Place.below ⟨q.root, rest.reverse⟩ [Layout.slots, j] = q := by
              have ks : k = Layout.slots := by simpa using hk
              obtain ⟨r, path⟩ := q
              simp only at qpath
              simp only [Place.below, qpath, ks]
            have covers := above _ t i hi st (.inl ⟨j, by rw [slot]; exact hq⟩) hcov
            -- the storage place is a proper prefix of the selected slot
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
        have hb := Option.mem_toList.mp hb
        have covers := above _ t i hi st (.inr hb) hcov
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hb)
        rw [base c hc] at covers
        exact absurd covers (by decide)

omit [DecidableEq Ty] in
/-- An access that passes the tests of a selected place keeps the slots of its storages counted
filled: it writes no descriptor word of the storages a cover selects a slot of, nor of a range's
base. -/
theorem slot_words_kept {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {a : Access}
    {w : RowSelection Ty}
    (typed : (∃ ta, RowEdit.addressTy tc s rt a.place = some ta) ∨ a.place.path = [] ∨
      rt a.place.root = none)
    (targets : ∀ q ∈ w.targets, machineRel.properPrefix a.place q = false)
    (base : ∀ b ∈ w.held.base, a.place.covers b = false) :
    slotWordsKept tc s rt a w = true :=
  slot_words_above (fun _ _ _ hi st _ hc => word_covered hi st typed hc) targets base


/-- A place that covers no place also is no proper prefix of it. -/
theorem proper_of_covers {a q : Place} (h : a.covers q = false) :
    machineRel.properPrefix a q = false := by
  cases hp : machineRel.properPrefix a q with
  | false => rfl
  | true =>
    exfalso
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hp
    have : a.covers q = true := by
      simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
      exact ⟨hp.1.1.symm, hp.2⟩
    rw [h] at this
    exact absurd this (by decide)

/-- An access that writes or consumes a written place the program types is at a typed address
of the place's type, but for a write of a measure's length word. -/
theorem typed_address {c : Ctx Ty} {now : Store} {rt : Root → Option Ty} {a : Access} {p : RPlace Ty}
    (typed : RowEdit.editTyped c now rt a p = true) (nr : a.kind ≠ .read)
    (nm : a.kind = .write → ∀ i, p.steps.getLast? ≠ some (.measure i)) :
    ∃ t, c.body.placeTy c.tc p = some t ∧ RowEdit.addressTy c.tc now rt a.place = some t := by
  have nr' : (a.kind == .read) = false := by
    cases hk : a.kind with
    | read => exact absurd hk nr
    | write => first | rfl | decide | simp
    | consume => first | rfl | decide | simp
  simp only [RowEdit.editTyped, nr', Bool.false_eq_true, ite_false] at typed
  split at typed
  · rename_i i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at typed
    exact absurd heq (nm typed.1.1 i)
  · cases hp : c.body.placeTy c.tc p with
    | none => simp [hp] at typed
    | some t => exact ⟨t, rfl, by simpa [hp] using typed⟩

/-- A holder's binding is a reference variable. -/
theorem qualified_ref {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {b : Body Ty}
    {g : Holder Ty} {held : Held} (h : held.qualified tc s rt b g = true) :
    ∃ t, b.decl? g.name = some (t, .ref) := by
  obtain ⟨t, _, decl, _⟩ := qualified_iff.mp h
  exact ⟨t, decl⟩

/-- The root of a place with an owner is the owner's binding. -/
theorem ownRoot_root {c : Ctx Ty} {p : RPlace Ty} {y : String} (h : ownRoot c p = some y) :
    p.root = SRoot.binding y := by
  unfold ownRoot at h
  cases hr : p.root with
  | binding x =>
    simp only [hr] at h
    split at h
    · cases h
      rfl
    · cases h
  | refParam x => simp [hr] at h
  | constant x => simp [hr] at h
  | state x => simp [hr] at h

omit [DecidableEq Ty] in
/-- A place of a primitive type covers no key set: it holds nothing below
itself, and a key set's type is not primitive [PRE-1]. -/
theorem primitive_no_selects {tc : TypeCells Ty} (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty}
    {a q : Place} {t tq : Ty} (prim : tc.primitive t = true) (ha : RowEdit.addressTy tc s rt a = some t)
    (typed : RowEdit.addressTy tc s rt q = some tq) (key : tc.selects tq = true) : a.covers q = false := by
  cases hit : a.covers q with
  | false => rfl
  | true =>
    obtain ⟨root, pre⟩ := ov_covers_iff.mp hit
    have notProper := RowEditAccess.primitive_no_proper prim ha typed
    have le := pre.length_le
    rcases Nat.lt_or_ge a.path.length q.path.length with lt | ge
    · rw [proper_of_prefix root.symm lt pre] at notProper
      cases notProper
    · have path : a.path = q.path := pre.eq_of_length (Nat.le_antisymm le ge)
      have same : a = q := by
        cases a
        cases q
        simp only at root path
        rw [root, path]
      rw [same, typed] at ha
      cases ha
      simp only [TypeCells.selects, law.primitive_not_keySet _ prim, law.primitive_not_handle _ prim, Bool.false_and,
        Bool.or_self] at key
      cases key

/-- A binding's location selects the binding's place. -/
theorem bindingLoc_selects (tc : TypeCells Ty) (val : Valuation) (now : Store) (act : ActId)
    (G : TargetMap) (y : String) :
    (bindingLoc y : Loc Ty).selectsUnder tc val now act G (Sel.one (Place.binding act y)) := by
  unfold bindingLoc
  refine ⟨?_, ?_, True.intro⟩
  · simp [Loc.known, RPlace.hasDeref]
  · simp [locHolds, locSelects, concretize, rootSel, Sel.matchesCapture, Sel.base?, Sel.places,
      Loc.boundedAt, Loc.known, boundedIn, shapedAlong]

/-- Where a binding's location is selected, the place selected is the binding's. -/
theorem whole_place {tc : TypeCells Ty} {val : Valuation} {now : Store} {act : ActId} {G : TargetMap}
    {y0 : String} {xs : Sel} {p : Place}
    (hx : (bindingLoc y0 : Loc Ty).selectsUnder tc val now act G xs) (mem : p ∈ xs.places) :
    p = Place.binding act y0 := by
  obtain ⟨walk, hwalk, conc⟩ := (RowComparison.selected hx).exactPath
  have hone : walk = Sel.one (Place.binding act y0) := by
    simp [concretize, rootSel] at hwalk
    first | exact hwalk.symm | exact hwalk
  subst hone
  have hplaces : xs.places = [Place.binding act y0] := by
    simp only [Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at conc
    exact conc.1
  rw [hplaces] at mem
  simpa using mem

end Kernel.RowEditClass
