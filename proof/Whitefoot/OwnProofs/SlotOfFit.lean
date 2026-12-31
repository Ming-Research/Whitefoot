module

public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.SlotFilled
public import Whitefoot.RelProofs

/-!
# A present slot of a value that fits is counted filled

A value that fits its type but at some exempt paths holds windows of its
types' shapes: a window exempts only the slots a path names. So a slot under
the value that no exempt path covers, and that holds a value, is one its
storage's descriptor counts (`slotOfFit`).
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} {tc : TypeCells Ty} {n i : Nat} {t u e : Ty} {rt : Root → Option Ty}
  {store : Store} {q : Place} {v w : Owned} {heap : Bool} {tag : Nat} {ps : Parts}

/-- A part that no exemption names holds a value that fits its type but
at the exemptions under it. -/
theorem field_at_except {ex : List Path} {ts : List Ty} {ps : Parts} {k i : Nat} {u : Ty}
    (hf : partsFitF (fitsF tc n) ex k ts ps = true) (hi : ts[i]? = some u)
    (kept : (pathsUnder ex (k + i)).contains [] = false) :
    ∃ w, ps.get? i = some (some w) ∧ fitsF tc n u w (pathsUnder ex (k + i)) = true := by
  induction ts generalizing ps k i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      have eq : t = u := by simpa using hi
      subst u
      simp only [Nat.add_zero] at kept ⊢
      cases ps with
      | nil => simp [partsFitF] at hf
      | vacant r =>
        have nm : [] ∉ pathsUnder ex k := fun mem => by simp at kept; exact kept mem
        simp [partsFitF, nm] at hf
      | full w r =>
        simp only [partsFitF, kept, Bool.false_or, Bool.and_eq_true] at hf
        exact ⟨w, rfl, hf.1⟩
    | succ i =>
      have idx : k + 1 + i = k + (i + 1) := by omega
      have hi' : ts[i]? = some u := by simpa using hi
      cases ps with
      | nil => simp [partsFitF] at hf
      | vacant r =>
        simp only [partsFitF, Bool.and_eq_true] at hf
        obtain ⟨w, hw, fw⟩ := ih (ps := r) (k := k + 1) (i := i) hf.2 hi' (by rw [idx]; exact kept)
        exact ⟨w, by simpa [Parts.get?] using hw, by rw [← idx]; exact fw⟩
      | full x r =>
        simp only [partsFitF, Bool.and_eq_true] at hf
        obtain ⟨w, hw, fw⟩ := ih (ps := r) (k := k + 1) (i := i) hf.2 hi' (by rw [idx]; exact kept)
        exact ⟨w, by simpa [Parts.get?] using hw, by rw [← idx]; exact fw⟩

/-- An occupied slot that no exemption names holds a value that fits the
element type but at the exemptions under it. -/
theorem slot_at_except {e : Ty} {sl : List Path} {ps : Parts} {k i : Nat} {w : Owned}
    (hf : slotsFitF (fitsF tc n e) sl k ps = true) (hg : ps.get? i = some (some w))
    (kept : (pathsUnder sl (k + i)).contains [] = false) :
    fitsF tc n e w (pathsUnder sl (k + i)) = true := by
  induction i generalizing ps k with
  | zero =>
    simp only [Nat.add_zero] at kept ⊢
    cases ps with
    | nil => simp [Parts.get?] at hg
    | vacant r => simp [Parts.get?] at hg
    | full x r =>
      have eq : x = w := by simpa [Parts.get?] using hg
      subst eq
      simp only [slotsFitF, kept, Bool.false_or, Bool.and_eq_true] at hf
      exact hf.1
  | succ i ih =>
    have idx : k + 1 + i = k + (i + 1) := by omega
    cases ps with
    | nil => simp [Parts.get?] at hg
    | vacant r =>
      simp only [slotsFitF] at hf
      have fit := ih (ps := r) (k := k + 1) hf (by simpa [Parts.get?] using hg) (by rw [idx]; exact kept)
      rw [idx] at fit
      exact fit
    | full x r =>
      simp only [slotsFitF, Bool.and_eq_true] at hf
      have fit := ih (ps := r) (k := k + 1) hf.2 (by simpa [Parts.get?] using hg) (by rw [idx]; exact kept)
      rw [idx] at fit
      exact fit

/-- A field of a value that fits but at the relative paths `ex`, where no
path names the field, holds a value that fits but at the paths under it. -/
theorem part_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = none) (hi : partTy tc t (.agg heap tag ps) i = some u)
    (kept : (pathsUnder ex i).contains [] = false) :
    ∃ w, (Owned.agg heap tag ps).at? [i] = some w ∧ fitsF tc n u w (pathsUnder ex i) = true := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he] at hf
  have hb := hf.2
  cases hv : tc.variants t with
  | nil =>
    simp only [partTy, hv] at hi
    simp only [hv] at hb
    by_cases ks : tc.keySet t = true ∧ (tc.fields t).isEmpty = true
    · have none : tc.fields t = [] := by simpa using ks.2
      simp [none] at hi
    rw [ite_eq_right ks] at hb
    obtain ⟨w, hget, hfit⟩ := field_at_except (k := 0) hb hi (by simpa using kept)
    exact ⟨w, by simp [Owned.at?, hget], by simpa using hfit⟩
  | cons fs rest =>
    cases ht : (fs :: rest)[tag]? with
    | none => simp [hv, ht] at hb
    | some fields =>
      simp only [partTy, hv, ht, Option.getD_some] at hi
      simp only [hv, ht, Bool.and_eq_true] at hb
      obtain ⟨w, hget, hfit⟩ := field_at_except (k := 0) hb.2 hi (by simpa using kept)
      exact ⟨w, by simp [Owned.at?, hget], by simpa using hfit⟩

/-- A map that fits but at the relative paths `ex` has the parts of a map. The
entry of a key it does not store fits, and so does each entry it stores that
`ex` does not name [PRE-1]. -/
theorem keyed_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = some e) (keyed : tc.keyed t = true) :
    ∃ cap s, ps = RowKept.mapParts cap s ∧ fitsF tc n e (.agg false 0 .nil) [] = true ∧
      s.fits (fitsF tc n e) (pathsUnder ex Layout.slots) 0 = true := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, keyed] at hf
  have shape := hf.2
  obtain ⟨cap, s, rfl⟩ : ∃ cap s, ps = RowKept.mapParts cap s := by
    split at shape
    · first | exact ⟨_, _, rfl⟩ | (refine ⟨_, _, ?_⟩; assumption)
    · contradiction
  simp only [RowKept.mapParts, Bool.and_eq_true] at shape
  exact ⟨cap, s, rfl, shape.1.2, shape.2⟩

theorem map_read {cap : Int} {s : Sparse} {j : Nat} :
    (Owned.agg heap tag (RowKept.mapParts cap s)).at? [Layout.slots, j] = s.get j := by
  simp only [RowKept.mapParts, Layout.slots, Owned.at?, Parts.get?]
  cases s.get j <;> rfl

/-- An entry read from a map fits but at the exemptions under it, stored or
not. -/
theorem entry_fit_except {n j : Nat} {holes : List Path} {s : Sparse}
    (absent : fitsF tc n e (.agg false 0 .nil) [] = true) (fits : s.fits (fitsF tc n e) holes 0 = true)
    (read : s.get j = some w) (kept : (pathsUnder holes j).contains [] = false) :
    fitsF tc n e w (pathsUnder holes j) = true := by
  cases hq : s.find? j with
  | none =>
    have eq : some (Owned.agg false 0 .nil) = some w := by
      rw [← read]; simp [Sparse.get, hq, Sparse.unpack, Sparse.absent, Sparse.fits_numbers s 0 fits]
    rw [← Option.some.inj eq]
    exact fitsF_with_holes tc n e _ _ absent
  | some qs =>
    have found := RowKept.find_of_fits s 0 fits j qs hq
    rw [Nat.zero_add] at found
    obtain ⟨ne, fit⟩ := found.resolve_left (by rw [kept]; exact Bool.false_ne_true)
    have eq : some (Owned.agg false 1 qs) = some w := by
      rw [← read]
      cases qs with
      | nil => exact absurd rfl ne
      | vacant _ | full _ _ =>
        simp [Sparse.get, hq, Sparse.unpack, Sparse.present, Sparse.fits_numbers s 0 fits]
    rw [← Option.some.inj eq]
    exact fit

/-- A storage that fits but at the relative paths `ex` is a map, or its window
exempts exactly the slots `ex` names. A slot none of them names fits the
element type but at the exemptions under it. -/
theorem storage_fit_except {n : Nat} {ex : List Path}
    (hf : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (he : tc.elem t = some e) :
    (tc.keyed t = true ∨ windowShapedExcept tc t (.agg heap tag ps)
        (fun j => (pathsUnder (pathsUnder ex Layout.slots) j).contains []) = true) ∧
    ∀ j w, (Owned.agg heap tag ps).at? [Layout.slots, j] = some w →
      (pathsUnder (pathsUnder ex Layout.slots) j).contains [] = false →
      fitsF tc n e w (pathsUnder (pathsUnder ex Layout.slots) j) = true := by
  by_cases keyed : tc.keyed t = true
  · obtain ⟨cap, s, rfl, absent, fits⟩ := keyed_fit_except hf top he keyed
    exact ⟨.inl keyed, fun j w ha kept => entry_fit_except absent fits (map_read.symm.trans ha) kept⟩
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, keyed] at hf
  obtain ⟨hw, hs, _⟩ := hf.2
  refine ⟨.inr hw, ?_⟩
  intro j w ha kept
  split at hs
  · simp only [Layout.slots, Owned.at?, Parts.get?] at ha
    split at ha
    · rename_i a hg
      have eq : a = w := Option.some.inj ha
      subst w
      simpa using slot_at_except (k := 0) hs hg (by simpa using kept)
    · cases ha
  · cases hs

/-- In a storage whose window exempts the slots `free` names, a read of a
slot it does not exempt witnesses membership in the current window. No
inference like this is valid at an exempt slot. -/
theorem occupied_slot_except {j : Nat} {free : Nat → Bool}
    (base : RowEdit.storageAt tc store rt q = some t)
    (get : store.get? q = some (.owned v)) (shape : windowShapedExcept tc t v free = true)
    (kept : free j = false) (read : v.at? [Layout.slots, j] = some w) :
    slotFilled tc store rt (q.below [Layout.slots, j]) = true := by
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base]
  unfold windowShapedExcept at shape
  split at shape
  · simp only [Layout.slots, Owned.at?, Parts.get?] at read
    split at read
    · rename_i x hx
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at shape
      have bound := rel_parts_get?_lt _ _ _ hx
      rw [shape.1.1.1] at bound
      have hit := shape.2 j (List.mem_range.mpr bound)
      rw [kept, Bool.false_or, hx] at hit
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simpa [descriptor, wordAt, ov_get_below get, Layout.len, Layout.head, Layout.cap,
        Owned.at?, Parts.get?] using hit
    · contradiction
  · contradiction

/-- Follow a physical address down a value that fits but at the relative
paths `ex`, none of which is a prefix of the address of a slot. The window
of the slot's storage counts the slot filled once it holds a value: an
exemption frees only the parts it names. -/
theorem slotOfFit {j : Nat} : ∀ (l : Path) {q : Place} {t : Ty} {n : Nat} {v : Owned}
    {ex : List Path},
    store.get? q = some (.owned v) → fitsF tc n t v ex = true →
    (∀ p ∈ ex, ¬ p <+: l ++ [Layout.slots, j]) →
    RowEdit.addressTy tc store rt q = some t → RowEdit.route tc store q t l = some u →
    RowEdit.storageAt tc store rt (q.below l) = some u →
    (v.at? (l ++ [Layout.slots, j])).isSome = true →
    slotFilled tc store rt (q.below (l ++ [Layout.slots, j])) = true
  | [], q, t, n, v, ex, get, fit, free, _, route, base, read => by
    have eq : t = u := Option.some.inj route
    subst u
    have hb : RowEdit.storageAt tc store rt q = some t := by simpa [Place.below] using base
    obtain ⟨_, outer, e, el⟩ := RowEdit.storage_facts hb
    obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp read
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        have kept : (pathsUnder (pathsUnder ex Layout.slots) j).contains [] = false :=
          Bool.eq_false_iff.mpr fun mem =>
            free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)))
              (List.prefix_refl _)
        rcases (storage_fit_except fit top el).1 with keyed | shape
        · exact SlotFilled.keyed_slot hb keyed j
        · simpa [Place.below] using occupied_slot_except hb get shape kept (by simpa using hw)
      | _ => simp [fitsF, hp, hh, show ([] : Path) ∉ ex from fun mem => free [] mem ⟨_, rfl⟩] at fit
  | i :: rest, q, t, n, v, ex, get, fit, free, addr, route, base, read => by
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) ⟨_, rfl⟩
    rw [RowEdit.route] at route
    split at route
    · contradiction
    rename_i data
    have outer := Bool.eq_false_iff.mpr data
    obtain ⟨hp, hh⟩ := Bool.or_eq_false_iff.mp outer
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        cases el : tc.elem t with
        | none =>
          simp only [el, get] at route
          obtain ⟨a, field, tail⟩ := Option.bind_eq_some_iff.mp route
          have step : RowEdit.route tc store q t [i] = some a := by
            simp [RowEdit.route, outer, el, get, field]
          have kept : (pathsUnder ex i).contains [] = false :=
            Bool.eq_false_iff.mpr fun mem =>
              free _ (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)) ⟨rest ++ [Layout.slots, j], rfl⟩
          obtain ⟨w, hw, fw⟩ := part_fit_except fit top el field kept
          have child : store.get? (q.below [i]) = some (.owned w) := by
            rw [CallFill.below get [i], hw] <;> rfl
          have sub : ∀ p ∈ pathsUnder ex i, ¬ p <+: rest ++ [Layout.slots, j] := by
            intro p mem pre
            obtain ⟨t', ht⟩ := pre
            exact free _ (mem_pathsUnder.mp mem) ⟨t', by simp [ht]⟩
          have deeper : (w.at? (rest ++ [Layout.slots, j])).isSome = true := by
            rw [show i :: rest ++ [Layout.slots, j] = [i] ++ (rest ++ [Layout.slots, j]) from rfl,
              ov_at?_append, hw] at read
            exact read
          have result := slotOfFit rest child fw sub (CallFill.descend addr step) tail
            (by simpa [Place.below] using base) deeper
          simpa [Place.below] using result
        | some e =>
          cases rest with
          | nil => simp [el] at route
          | cons k tail =>
            have eq : i = Layout.slots := by
              by_cases same : i = Layout.slots
              · exact same
              · simp [el, same] at route
            subst i
            simp only [el, beq_self_eq_true, ↓reduceIte] at route
            have step : RowEdit.route tc store q t [Layout.slots, k] = some e := by
              simp [RowEdit.route, outer, el]
            rw [show Layout.slots :: k :: tail ++ [Layout.slots, j] =
                [Layout.slots, k] ++ (tail ++ [Layout.slots, j]) from rfl, ov_at?_append] at read
            cases hw : (Owned.agg heap tag ps).at? [Layout.slots, k] with
            | none =>
              rw [hw] at read
              cases read
            | some w =>
              have deeper : (w.at? (tail ++ [Layout.slots, j])).isSome = true := by
                rw [hw] at read
                exact read
              have kept : (pathsUnder (pathsUnder ex Layout.slots) k).contains [] = false :=
                Bool.eq_false_iff.mpr fun mem =>
                  free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)))
                    ⟨tail ++ [Layout.slots, j], rfl⟩
              have fw := (storage_fit_except fit top el).2 k w hw kept
              have child : store.get? (q.below [Layout.slots, k]) = some (.owned w) := by
                rw [CallFill.below get [Layout.slots, k], hw] <;> rfl
              have sub : ∀ p ∈ pathsUnder (pathsUnder ex Layout.slots) k,
                  ¬ p <+: tail ++ [Layout.slots, j] := by
                intro p mem pre
                obtain ⟨t', ht⟩ := pre
                exact free _ (mem_pathsUnder.mp (mem_pathsUnder.mp mem)) ⟨t', by simp [ht]⟩
              have result := slotOfFit tail child fw sub (CallFill.descend addr step) route
                (by simpa [Place.below] using base) deeper
              simpa [Place.below] using result
      | _ => simp [fitsF, hp, hh, show ([] : Path) ∉ ex from fun mem => free [] mem ⟨_, rfl⟩] at fit

end Kernel
