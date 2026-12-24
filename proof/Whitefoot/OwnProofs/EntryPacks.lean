import Whitefoot.ConcurrencyProof.StorePut
import Whitefoot.OwnProofs.SlotOfFit

/-!
# A map's entry stores each value of its type (#1876)

A map stores an entry as the value `Sparse.pack` makes of it, which refuses a
value that is no `Option`. In a value that fits its type a map's element type
is an entry's (`TypeCells.entryType`), so every value of that type is one the
map stores (`packs_of_fit`). So a write of a value of a place's type succeeds
there although the place is an entry, where the root the place is in fits but
at places that do not cover it (`packs_at`) [PRE-1, MAP-1].
-/

namespace Kernel
namespace EntryPacks

variable {Ty : Type} {tc : TypeCells Ty} {ty : Ty}

/-- A value of an entry's type is one a map stores. -/
theorem packs_of_fit {k : Nat} {v : Owned} (entry : tc.entryType ty = true)
    (absent : fitsF tc k ty (.agg false 0 .nil) [] = true) (fit : fitsTy tc ty v = true) :
    ∃ e, Sparse.pack (some v) = some e := by
  obtain ⟨a, as, vars⟩ : ∃ a as, tc.variants ty = [[], a :: as] := by
    unfold TypeCells.entryType at entry
    split at entry
    · rename_i shape
      exact ⟨_, _, shape⟩
    · cases entry
  have top : ([] : List Path).contains [] = false := rfl
  cases k with
  | zero => simp [fitsF] at absent
  | succ k =>
    simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at absent
    obtain ⟨⟨⟨prim, handle⟩, _⟩, body⟩ := absent
    have el : tc.elem ty = none := by
      cases el : tc.elem ty with
      | none => rfl
      | some e =>
        exfalso
        rw [el] at body
        dsimp only at body
        split at body
        · cases body
        · simp at body
    unfold fitsTy at fit
    cases v with
    | agg heap tag parts =>
      simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el, vars] at fit
      obtain ⟨_, flag, fields⟩ := fit
      obtain rfl : heap = false := by simpa using flag
      match tag, fields with
      | 0, fields =>
        cases parts with
        | nil => exact ⟨_, rfl⟩
        | vacant => simp [partsFitF] at fields
        | full => simp [partsFitF] at fields
      | 1, fields =>
        cases parts with
        | nil => simp [partsFitF] at fields
        | vacant => exact ⟨_, rfl⟩
        | full => exact ⟨_, rfl⟩
      | n + 2, fields => simp at fields
    | _ => simp [fitsF, prim, handle] at fit

/-- The part a storage that fits holds at its slots component is a map only
where its element type is an entry's, and the entry of an absent key fits. -/
theorem keyed_entry {n : Nat} {ex : List Path} {t e : Ty} {heap : Bool} {tag : Nat} {ps : Parts} {m : Sparse}
    (fit : fitsF tc (n + 1) t (.agg heap tag ps) ex = true) (top : ex.contains [] = false)
    (el : tc.elem t = some e) (read : (Owned.agg heap tag ps).at? [Layout.slots] = some (.keyed m)) :
    tc.entryType e = true ∧ fitsF tc n e (.agg false 0 .nil) [] = true := by
  simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, el] at fit
  have shape := fit.2
  split at shape
  · split at shape
    · simp only [Bool.and_eq_true] at shape
      exact ⟨shape.1.1.2, shape.1.2⟩
    · cases shape
  · exfalso
    have slots := (Bool.and_eq_true_iff.mp shape).2
    split at slots
    · simp [Layout.slots, Owned.at?, Parts.get?] at read
    · cases slots

/-- Follow the path of a map's entry down a value that fits but at the
relative paths `ex`, none of them at or above the map. The type at the end of
the path is an entry's. -/
theorem entry_at {j : Nat} {m : Sparse} : ∀ (l : Path) {t : Ty} {n : Nat} {v : Owned} {ex : List Path},
    fitsF tc n t v ex = true → (∀ p ∈ ex, ¬ p <+: l) → typeAtPath tc t v (l ++ [j]) = some ty →
    v.at? l = some (.keyed m) →
    tc.entryType ty = true ∧ ∃ k, fitsF tc k ty (.agg false 0 .nil) [] = true
  | [], t, n, v, ex, fit, free, _, read => by
    obtain rfl : v = .keyed m := by simpa [Owned.at?] using read
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) (List.prefix_refl _)
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte] at fit
  | i :: rest, t, n, v, ex, fit, free, type, read => by
    have top : ex.contains [] = false :=
      Bool.eq_false_iff.mpr fun mem => free [] (List.contains_iff_mem.mp mem) List.nil_prefix
    have steps := typeAtPath_steps (i := i) (l := rest ++ [j]) type
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases v with
      | agg heap tag ps =>
        cases el : tc.elem t with
        | none =>
          obtain ⟨k, tail, eq⟩ : ∃ k tail, rest ++ [j] = k :: tail := by
            cases rest with
            | nil => exact ⟨j, [], rfl⟩
            | cons k tail => exact ⟨k, tail ++ [j], rfl⟩
          have type' : typeAtPath tc t (.agg heap tag ps) (i :: k :: tail) = some ty := by
            rw [← eq]
            exact type
          simp only [typeAtPath, steps, Bool.false_eq_true, ↓reduceIte, el] at type'
          obtain ⟨a, field, next⟩ := Option.bind_eq_some_iff.mp type'
          obtain ⟨w', hw', next⟩ := Option.bind_eq_some_iff.mp next
          have kept : (pathsUnder ex i).contains [] = false :=
            Bool.eq_false_iff.mpr fun mem =>
              free _ (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)) ⟨rest, rfl⟩
          obtain ⟨w, hw, fw⟩ := part_fit_except fit top el field kept
          obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
          refine entry_at (m := m) rest fw (fun p mem pre => ?_) (by rw [eq]; exact next) ?_
          · obtain ⟨t', ht⟩ := pre
            exact free _ (mem_pathsUnder.mp mem) ⟨t', by simp [ht]⟩
          · rw [show i :: rest = [i] ++ rest from rfl, ov_at?_append, hw] at read
            exact read
        | some e =>
          cases rest with
          | nil =>
            have type' : typeAtPath tc t (.agg heap tag ps) [i, j] = some ty := type
            simp only [typeAtPath, steps, Bool.false_eq_true, ↓reduceIte, el, List.isEmpty_nil] at type'
            by_cases same : i = Layout.slots
            · subst same
              obtain rfl : e = ty := by simpa using type'
              obtain ⟨entry, absent⟩ := keyed_entry fit top el read
              exact ⟨entry, n, absent⟩
            · simp [same] at type'
          | cons k tail =>
            have type' : typeAtPath tc t (.agg heap tag ps) (i :: k :: (tail ++ [j])) = some ty := type
            simp only [typeAtPath, steps, Bool.false_eq_true, ↓reduceIte, el] at type'
            by_cases same : i = Layout.slots
            · subst same
              have more : (tail ++ [j]).isEmpty = false := by cases tail <;> rfl
              simp only [beq_self_eq_true, ↓reduceIte, more, Bool.false_eq_true] at type'
              obtain ⟨w, hw, next⟩ := Option.bind_eq_some_iff.mp type'
              have kept : (pathsUnder (pathsUnder ex Layout.slots) k).contains [] = false :=
                Bool.eq_false_iff.mpr fun mem =>
                  free _ (mem_pathsUnder.mp (mem_pathsUnder.mp (List.contains_iff_mem.mp mem)))
                    ⟨tail, rfl⟩
              have fw := (storage_fit_except fit top el).2 k w hw kept
              refine entry_at (m := m) tail fw (fun p mem pre => ?_) next ?_
              · obtain ⟨t', ht⟩ := pre
                exact free _ (mem_pathsUnder.mp (mem_pathsUnder.mp mem)) ⟨t', by simp [ht]⟩
              · rw [show Layout.slots :: k :: tail = [Layout.slots, k] ++ tail from rfl, ov_at?_append, hw] at read
                exact read
            · simp [same] at type'
      | _ =>
        obtain ⟨prim, handle⟩ := Bool.or_eq_false_iff.mp steps
        simp [fitsF, prim, handle, show ([] : Path) ∉ ex from fun mem => free [] mem List.nil_prefix] at fit

/-- A place whose root fits its type but at places that do not cover it takes
each value of the place's type, a map's entry too. -/
theorem packs_at {s : Store} {u : Ty} {q : Place} {v : Owned} {holes : List Place}
    (type : RowKept.walk tc s ⟨q.root, []⟩ u q.path = some ty)
    (fits : holdsFitExcept tc s u ⟨q.root, []⟩ holes = true) (off : ∀ p ∈ holes, p.covers q = true → p = q)
    (fit : fitsTy tc ty v = true) (entry : s.selectsEntry q = true) : ∃ e, Sparse.pack (some v) = some e := by
  obtain ⟨r, path⟩ := q
  rcases rel_nil_or_snoc path with rfl | ⟨l, j, rfl⟩
  · simp [Store.selectsEntry] at entry
  simp only [Store.selectsEntry, (rel_snoc_last l j).2, Bool.and_eq_true] at entry
  obtain ⟨m, parent⟩ : ∃ m, s.get? ⟨r, l⟩ = some (.owned (.keyed m)) := by
    have keyed := entry.2
    unfold keyedRead at keyed
    split at keyed
    · rename_i eq
      exact ⟨_, eq⟩
    · cases keyed
  obtain ⟨w, root, read⟩ := rel_get?_owned parent
  have whole : s.get? ⟨r, []⟩ = some (.owned w) := rel_get?_of_root root (by simp [Owned.at?])
  have free : ∀ p ∈ exemptUnder ⟨r, []⟩ holes, ¬ p <+: l := by
    intro p mem pre
    obtain ⟨h, hh, eq⟩ := List.mem_filterMap.mp mem
    split at eq
    · rename_i cover
      have under : h.path <+: l := by
        have same : h.path.drop 0 = p := Option.some.inj eq
        rw [← same] at pre
        simpa using pre
      have same := off h hh (ov_covers_iff.mpr ⟨(ov_covers_iff.mp cover).1.symm, under.trans ⟨[j], rfl⟩⟩)
      rw [same] at under
      have := under.length_le
      simp at this
      omega
    · split at eq
      · rename_i cover
        obtain ⟨same, above⟩ := ov_covers_iff.mp cover
        have eq := off h hh (ov_covers_iff.mpr ⟨same, above.trans List.nil_prefix⟩)
        rw [eq] at above
        have := above.length_le
        simp at this
      · cases eq
  simp only [holdsFitExcept, whole] at fits
  rcases Bool.or_eq_true_iff.mp fits with top | fits
  · exact (free [] (List.contains_iff_mem.mp top) List.nil_prefix).elim
  · unfold fitsTyExcept at fits
    obtain ⟨entry, k, absent⟩ := entry_at l fits free ((RowKept.walk_owned whole tc u _).symm.trans type) read
    exact packs_of_fit entry absent fit

end EntryPacks
end Kernel
