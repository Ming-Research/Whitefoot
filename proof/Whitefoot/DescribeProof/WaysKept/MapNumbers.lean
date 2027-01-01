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

/-- A length whose map keeps its table stays one in another store. -/
theorem physical (tables : TablesKept s t h) {projected empty : Bool} {par : Held} {q : Place}
    (ok : numberAt σ s projected empty par ty h q p = true) :
    p.covers q = true ∧ numberAt σ t projected empty par ty h q p = true := by
  unfold numberAt at ok ⊢
  obtain ⟨above, ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨above, Bool.and_eq_true_iff.mpr ⟨above, Bool.or_eq_true_iff.mpr ?_⟩⟩
  rcases Bool.or_eq_true_iff.mp ok with own | there
  · obtain ⟨branch, own⟩ := Bool.and_eq_true_iff.mp own
    obtain ⟨u, saved, good⟩ := (Option.any_eq_true _ _).mp own
    exact .inl (Bool.and_eq_true_iff.mpr
      ⟨branch, (Option.any_eq_true _ _).mpr ⟨u, saved, stored tables good⟩⟩)
  · obtain ⟨u, named, ok⟩ := (Option.any_eq_true _ _).mp there
    obtain ⟨ok, part⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good, upper⟩ := Bool.and_eq_true_iff.mp ok
    exact .inr ((Option.any_eq_true _ _).mpr ⟨u, named, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨stored tables good, upper⟩, part⟩⟩)

end Kernel.WaysKept.MapPaths
