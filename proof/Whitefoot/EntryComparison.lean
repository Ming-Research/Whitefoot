import Whitefoot.Safety
import Whitefoot.OwnProofs.Overlap

/-! # Physical consequences of the entry's comparison -/

namespace Kernel.EntryBindings

private theorem ordered_pair {a b : ComparedPart} (ne : a.argument ≠ b.argument)
    {parts : List ComparedPart} (sep : ComparedPart.separated parts = true)
    (ha : a ∈ parts) (hb : b ∈ parts) : a.compatible b = true ∨ b.compatible a = true := by
  induction parts with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp sep
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · exact (ne rfl).elim
    · exact Or.inl (List.all_eq_true.mp head _ mb)
    · exact Or.inr (List.all_eq_true.mp head _ ma)
    · exact ih tail ma mb

variable {σ : StateSetting} {sig : EntrySig σ} {arrival : ArrivalAt σ}
  {parts : List ComparedPart} {a b : ComparedPart} {w p : Place}

/-- For different formals the physical comparison gives full separation
for ordinary observations. A prefix-only observation protects its own
address from coverage, even when its descendants can be written. -/
theorem compared_places (meets : EntryMeets σ sig arrival)
    (read : comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots = some parts)
    (ha : a ∈ parts) (hb : b ∈ parts) (ne : a.argument ≠ b.argument)
    (write : a.writes = true) (full : a.support = false)
    (ad : a.descriptor = false) (bd : b.descriptor = false)
    (cw : a.place.covers w = true) :
    w.covers b.place = false ∧
      (b.support = false → ∀ p, b.place.covers p = true → w.overlaps p = false) := by
  have sep : ComparedPart.separated parts = true := by
    simpa [comparedApart, read] using meets.2.1
  have pair := ordered_pair ne sep ha hb
  have ordinary (h : b.support = false) : a.place.overlaps b.place = false := by
    rcases pair with ab | ba
    · simpa [ComparedPart.compatible, write, full, ad, bd, ne, h] using ab
    · simpa [ComparedPart.compatible, write, full, ad, bd, Ne.symm ne, h,
        Place.overlaps, Bool.or_comm] using ba
  refine ⟨?_, fun h _ cp => ov_apart_of_covers (ordinary h) cw cp⟩
  by_contra hit
  have cover := ov_covers_trans cw (Bool.eq_true_of_not_eq_false hit)
  cases h : b.support with
  | false =>
    have miss := ordinary h
    simp [Place.overlaps, cover] at miss
  | true =>
    rcases pair with ab | ba
    · simp [ComparedPart.compatible, write, full, ad, bd, ne, h, cover] at ab
    · simp [ComparedPart.compatible, write, full, ad, bd, Ne.symm ne, h, cover] at ba

/-- A widened observation suffices for both root exclusions, provided
it retained the write flag. -/
theorem write_roots (safe : WritesNoFrozen σ sig arrival)
    (read : comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots = some parts)
    (ha : a ∈ parts) (write : a.writes = true) (cw : a.place.covers w = true) :
    (∀ x, w.root ≠ .constant x) ∧ ∀ o, w.root ≠ .frozen o := by
  rw [(ov_covers_iff.mp cw).1]
  exact safe parts read a ha write

end Kernel.EntryBindings
