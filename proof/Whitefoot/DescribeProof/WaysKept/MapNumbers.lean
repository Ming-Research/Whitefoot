module

public import Whitefoot.DescribeProof.WaysKept.MapPaths
public import Whitefoot.StateProof.EntriesWord
public import Whitefoot.StateProof.Entry

/-! # The map of a selected number in another store (#2316) -/

@[expose] public section


namespace Kernel.WaysKept.MapPaths

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree

variable {σ : StateSetting} {s t : Store} {h : Held} {w : EntriesWord}
  {p : Place} {ty : Option σ.Ty}

/-- `w` is the number `h` names, and its map has the table. -/
def holds (s : Store) (h : Held) (w : EntriesWord) : Bool :=
  w.held == h && (ownedAt s w.map).any w.inMap

private theorem stored (tables : TablesKept s t h) (ok : holds s h w = true) : holds t h w = true := by
  obtain ⟨same, old⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x, here, valid⟩ := (Option.any_eq_true _ _).mp old
  have fixed := tables w (eq_of_beq same) x here valid
  unfold Place.below at fixed
  rw [ownedAt_suffix] at fixed
  obtain ⟨y, there, table⟩ := Option.bind_eq_some_iff.mp fixed
  exact Bool.and_eq_true_iff.mpr ⟨same, (Option.any_eq_true _ _).mpr ⟨y, there, inMap_iff.mpr table⟩⟩

/-- The map a length is of stays where the path leads, with its table, while neither
the heads above the length nor the table change. -/
theorem physical (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    {projected empty : Bool} {par : Held} {q : Place}
    (ok : numberAt σ s projected empty par ty h q p = true) :
    p.covers q = true ∧ numberAt σ t projected empty par ty h q p = true := by
  unfold numberAt at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨above, ok⟩ := ok
  refine ⟨above, above, ?_⟩
  cases branch : projected && empty with
  | true =>
    rw [branch] at ok
    rcases Bool.or_eq_true_iff.mp ok with own | below
    · obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp own
      exact Bool.or_eq_true_iff.mpr (.inl ((Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩))
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases ty with
    | none => cases below
    | some base =>
    cases par with
    | owned _ => cases below
    | ref _ _ => cases below
    | range b es ks =>
    obtain ⟨⟨r, x, el⟩, mem, hit⟩ := List.any_eq_true.mp below
    obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp hit
    obtain ⟨i, e, r, rfl, slot, at_⟩ := part_below saved
    rw [at_] at saved
    have map := (saved_at saved).1
    have value := (valuesBelow_tags mem).1
    change (projectRange s es).at? (i :: r) = some x at value
    rw [projectRange_at, slot, Option.bind_some] at value
    have atMap : ownedAt s u.map = some x := by rw [map]; exact value
    obtain ⟨same, valid⟩ := Bool.and_eq_true_iff.mp good
    rw [atMap] at valid
    obtain ⟨y, listed, _⟩ := projected_member laws heads tables (eq_of_beq same) map slot mem valid
    refine List.any_eq_true.mpr ⟨(i :: r, y, el), listed, ?_⟩
    change (EntriesWord.saved σ (partPlace (some p) (some (.range b es ks)) (i :: r)) none (some el) h).any _ = true
    rw [at_]
    exact (Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩
  | false =>
    rw [branch] at ok
    obtain ⟨inside, ok⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨inside, ?_⟩
    rcases Bool.or_eq_true_iff.mp ok with direct | below
    · obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp direct
      exact Bool.or_eq_true_iff.mpr (.inl ((Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩))
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases ty with
    | none => cases below
    | some base =>
    cases here : ownedAt s p with
    | none => simp [here] at below
    | some a =>
    rw [here] at below
    obtain ⟨⟨r, x, el⟩, mem, hit⟩ := List.any_eq_true.mp below
    obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp hit
    have map := (saved_at saved).1
    have atMap : ownedAt s u.map = some x := by
      rw [map, owned_below here]
      exact (valuesBelow_tags mem).1
    obtain ⟨same, valid⟩ := Bool.and_eq_true_iff.mp good
    rw [atMap] at valid
    obtain ⟨b, y, there, listed, _, _⟩ :=
      member laws heads tables (eq_of_beq same) map here mem valid
    rw [there]
    exact List.any_eq_true.mpr ⟨(r, y, el), listed, (Option.any_eq_true _ _).mpr
      ⟨u, saved, stored tables good⟩⟩

end Kernel.WaysKept.MapPaths
