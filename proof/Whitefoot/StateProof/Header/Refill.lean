module

public import Whitefoot.StateProof.Header.Names

/-!
# Putting back the window a row supplies (STATE-5)

An effect can change the whole window temporarily. Its address need not
exist in the entering version just because the list includes a change.
Outside the list, the row has to supply a window that differs from the
entering one only at listed places. This gives an occupied slot in the
entering version. The version after the effects still has room for it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {N M R : PlaceSet} {o a b : Owned} {q : Path}

/-- Permission to change the window adds no permission above it. -/
theorem outside_window (wide : ∀ s, M s → N s ∨ tagsTo (some o) q <+: s)
    {x r : Path} (eq : q = x ++ r) (ne : r ≠ []) (out : ¬ N (tagsTo (some o) x)) :
    ¬ M (tagsTo (some o) x) := by
  intro h
  obtain ⟨tail, e⟩ := (wide _ h).resolve_left out
  have len := congrArg (fun s => (s.map Prod.snd).length) e
  simp only [List.map_append, tagsTo_numbers, List.length_append, eq] at len
  exact ne (List.length_eq_zero_iff.1 (by omega))

/-- A nonempty path with a value in the entering version still ends in
a slot after the effects. The last step may now reach a vacant part. Where it
leads to a map's entry, the table has to take the value put there. -/
theorem window_slot (closed : ∀ r s, N r → N (r ++ s)) (more : ∀ r s, M r → M (r ++ s))
    (current : DiffersAt M R o a) (wide : ∀ s, M s → N s ∨ tagsTo (some o) q <+: s)
    (fits : ∀ x i m, q = x ++ [i] → o.at? x = some (.keyed m) →
      N (tagsTo (some o) q) ∨ (Sparse.pack m.numbers i (some b)).isSome = true)
    (ne : q ≠ []) (out : ¬ N (tagsTo (some o) q)) {u : Owned} (old : o.at? q = some u) :
    (a.setAt q (some b)).isSome = true := by
  obtain ⟨x, i, rfl⟩ := snoc_of_ne ne
  have away : ¬ N (tagsTo (some o) x) := fun n => out (by rw [tagsTo_append]; exact closed _ _ n)
  have off := outside_window wide (x := x) (r := [i]) rfl (List.cons_ne_nil _ _) away
  have no : ¬ placesBelow M (tagsTo (some o) x) [] := by simpa [placesBelow] using off
  rw [rel_at?_append] at old
  obtain ⟨child, hc, hu⟩ := Option.bind_eq_some_iff.1 old
  rcases current.at_ more x with h | ⟨h, _⟩ | ⟨v, w, hv, hw, d⟩
  · exact absurd h no
  · rw [hc] at h
    cases h
  · rw [hc] at hv
    cases hv
    cases child
    case keyed m =>
      rcases d.from_keyed with h | ⟨s, rfl, numbers, _⟩
      · exact absurd h no
      refine (setAt_isSome x a i _).2 ⟨_, hw, ?_⟩
      show (s.set? i (some b)).isSome = true
      unfold Sparse.set?
      rw [Option.isSome_map, ← numbers]
      exact (fits x i m rfl hc).resolve_left out
    case agg hp t ps =>
      rw [at_part] at hu
      cases hg : ps.get? i with
      | none => rw [hg] at hu; cases hu
      | some val =>
        have lt := get?_lt ps i val hg
        rcases d.from_agg with h | ⟨qs, rfl, room, _⟩
        · exact absurd h no
        have bound : i < qs.length := by
          rcases room with eq | ⟨_, le⟩ <;> omega
        exact (setAt_isSome x a i _).2 ⟨_, hw, setAt_lt bound _⟩
    all_goals simp [Owned.at?] at hu

/-- The final write discharges the permission for the whole window.
If its slot no longer exists, the window itself must be listed. -/
theorem put_window (closed : ∀ r s, N r → N (r ++ s)) (more : ∀ r s, M r → M (r ++ s))
    (current : DiffersAt M R o a) (wide : ∀ s, M s → N s ∨ tagsTo (some o) q <+: s)
    (fits : ∀ x i m, q = x ++ [i] → o.at? x = some (.keyed m) →
      N (tagsTo (some o) q) ∨ (Sparse.pack m.numbers i (some b)).isSome = true)
    (inner : SlotDiffers (placesBelow N (tagsTo (some o) q)) (placesBelow R (tagsTo (some o) q))
      (o.at? q) (some b)) :
    DiffersAt N R o ((b.putPart q a).getD a) := by
  cases q with
  | nil =>
    have eq : (b.putPart [] a).getD a = b := by
      unfold Owned.putPart
      split
      · next same => simpa [Owned.at?] using same
      · rfl
    rw [eq]
    rcases inner with h | ⟨_, h⟩ | ⟨u, v, hu, hv, d⟩
    · exact .named h
    · cases h
    · have hu : o = u := by simpa [Owned.at?] using hu
      cases hu
      cases hv
      exact d
  | cons i rest =>
    unfold Owned.putPart
    split
    · next same => exact current.refill _ wide (Owned.setAt_of_at? rest a i b same) inner
    · change DiffersAt N R o ((a.setAt (i :: rest) (some b)).getD a)
      cases hs : a.setAt (i :: rest) (some b) with
      | some y => exact current.refill _ wide hs inner
      | none =>
        by_cases n : N (tagsTo (some o) (i :: rest))
        · refine current.mono (fun s h => ?_) (fun _ r => .inl r)
          rcases wide s h with h | ⟨tail, rfl⟩
          · exact h
          · exact closed _ _ n
        · rcases inner with h | ⟨_, h⟩ | ⟨u, _, hu, _⟩
          · exact absurd (by simpa [placesBelow] using h) n
          · cases h
          · have has := window_slot closed more current wide fits (List.cons_ne_nil _ _) n hu
            rw [hs] at has
            cases has

/-- A row with no changes restores the window from the earlier version.
Both versions already differ only at named paths. -/
theorem put_unchanged {w : Owned} (closed : ∀ r s, N r → N (r ++ s))
    (before : DiffersAt N R o w) (current : DiffersAt N R o a) (read : w.at? q = some b) :
    DiffersAt N R o ((b.putPart q a).getD a) := by
  cases q with
  | nil =>
    have eq : w = b := by simpa [Owned.at?] using read
    subst b
    unfold Owned.putPart
    split
    · exact current
    · exact before
  | cons i rest =>
    unfold Owned.putPart
    split
    · exact current
    · change DiffersAt N R o ((a.setAt (i :: rest) (some b)).getD a)
      cases hs : a.setAt (i :: rest) (some b) with
      | none => exact current
      | some y =>
        refine current.refill _ (fun _ => .inl) hs ?_
        rw [← read]
        exact before.at_ closed _

end HeaderPlaces
end StateProof
end Kernel
