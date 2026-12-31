module

public import Whitefoot.Safety
public import Whitefoot.OwnProofs.RowEditClass
public import Whitefoot.OwnProofs.Overlap

/-! # Physical consequences of the entry's comparison -/

@[expose] public section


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
  {parts : List ComparedPart} {a b : ComparedPart} {w : Place}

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
  apply Bool.eq_false_iff.mpr
  intro hit
  have cover := ov_covers_trans cw hit
  cases h : b.support with
  | false =>
    have miss := ordinary h
    simp [Place.overlaps, cover] at miss
  | true =>
    rcases pair with ab | ba
    · simp [ComparedPart.compatible, write, full, ad, bd, ne, h, cover] at ab
    · simp [ComparedPart.compatible, write, ad, bd, Ne.symm ne, h, cover] at ba

/-- A widened observation suffices for both root exclusions, provided
it retained the write flag. -/
theorem write_roots (safe : WritesNoFrozen σ sig arrival)
    (read : comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots = some parts)
    (ha : a ∈ parts) (write : a.writes = true) (cw : a.place.covers w = true) :
    (∀ x, w.root ≠ .constant x) ∧ ∀ o, w.root ≠ .frozen o := by
  rw [(ov_covers_iff.mp cw).1]
  exact safe parts read a ha write

/-- What the physical comparison must observe on the other parameter.
For a projected range it suffices to protect an address at or below
each element. Ordinary selections need full observations above them. -/
def observedAgainst (parts : List ComparedPart) (x : String)
    (held : Option Held) (path : RowPath) : Prop :=
  match held, path.steps with
  | some (.range _ es _), _ :: _ => ∀ z ∈ es,
      ∃ b ∈ parts, x ≠ b.argument ∧ b.descriptor = false ∧ z.covers b.place = true
  | _, _ => ∀ z ∈ heldRowPlaces path held,
      ∃ b ∈ parts, x ≠ b.argument ∧ b.descriptor = false ∧ b.support = false ∧
        b.place.covers z = true

theorem compared_rows {store : Store} {body : Body Ty} {act : ActId}
    (meets : EntryMeets σ sig arrival)
    (read : comparisonParts σ sig arrival.entry (entryFrame σ sig arrival).roots = some parts)
    (writes : ∀ e ∈ body.row, e.cat = .writes →
      ∀ w ∈ heldRowPlaces e.path (store.root? (.binding act (entryName e.path.param))),
        ∃ a ∈ parts, a.argument = e.path.param ∧ a.writes = true ∧ a.support = false ∧
          a.descriptor = false ∧ a.place.covers w = true)
    (others : ∀ e ∈ body.row, e.cat = .writes → ∀ f ∈ body.row, f.path.param ≠ e.path.param →
      observedAgainst parts e.path.param (store.root? (.binding act (entryName f.path.param))) f.path) :
    rowsApartHeld store body act = true := by
  unfold rowsApartHeld
  refine List.all_eq_true.mpr fun e he => ?_
  by_cases hw : e.cat = .writes
  · simp only [hw, bne_self_eq_false, Bool.false_or]
    refine List.all_eq_true.mpr fun f hf => ?_
    by_cases same : f.path.param = e.path.param
    · simp [same]
    rw [Bool.or_eq_true]
    right
    refine List.all_eq_true.mpr fun w mem => ?_
    obtain ⟨a, ha, name, write, full, ad, cw⟩ := writes e he hw w mem
    have obs := others e he hw f hf same
    rw [← name] at obs
    unfold rowApartFrom
    unfold observedAgainst at obs
    generalize store.root? (.binding act (entryName f.path.param)) = held at obs ⊢
    generalize f.path.steps = steps at obs ⊢
    rcases held with _ | (_ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> cases steps <;>
      refine List.all_eq_true.mpr fun z hz => ?_ <;> rw [Bool.not_eq_true']
    all_goals
      first
      | obtain ⟨b, hb, ne, bd, ordinary, above⟩ := obs z hz
        exact (compared_places meets read ha hb ne write full ad bd cw).2 ordinary z above
      | obtain ⟨b, hb, ne, bd, below⟩ := obs z hz
        have miss := (compared_places meets read ha hb ne write full ad bd cw).1
        apply RowEditClass.proper_of_covers
        exact Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp miss (ov_covers_trans hit below)
  · simp [hw]

end Kernel.EntryBindings
