import Whitefoot.StateProof.TypedPath
import Whitefoot.StateProof.UnderRow

/-!
# What another parameter observes part of the way along a row

`RowApartOn` speaks of the store of the machine that runs a row. An act of the
row may come after writes of the same row, so a state observes the other
parameter in a later store. `observed_away_since` still holds a place apart
from what is observed there. A part observed on chapter 9's path of the
machine's store is apart by the entries. Any other part lies below a place the
row has written since, which the path meets in the machine's store. A place
written through another parameter than the one observed is not met, by the same
entries. One written through the observed parameter itself is apart from the
new write, since the two lie under written entries of two parameters.
-/

namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {idx : String → Option Int}

/-- `observed_away` in a store that the writes at the places `D` lead to from
the store `s` of the row's machine. -/
theorem observed_away_since (lawful : LawfulCells tc) {rt : Root → Option T} {s : Store} {D : List Place}
    {st : State σ} {a : ArrivalAt σ} (wrote : Wrote tc rt s D a.store) {d : FormalReads} {ty : σ.Ty} {h : Held}
    {x : Sel} {q : Place} {u : T} (sel : h.sel? = some x) (hmode : heldRange h = d.mode.isSome)
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    (comes : ∀ q ∈ x.places, Comes tc rt s a.store q u)
    (paths : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false, ∃ ts,
      SeenFrom σ tc (Shaped tc) (fun n => frozenIndex st a.entry (a.inputs d) d (.name n)) val ty o ts h ∧
        FromTyped tc u x ts ∧ Away tc val s q x ts ∧
        ∀ e ∈ D, (∀ k w, StandsFrom tc val s x (ts.take k) (.one w) → e.covers w = false) ∨
          ∀ z, e.covers z = true → q.overlaps z = false) :
    ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.descriptor = false →
      y.typed = true → ∀ z, physicalObservation h y = some z →
        q.covers z = false ∧ (y.support = false → q.overlaps z = false) := by
  intro y hy hd ht z hz
  obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 (show y ∈ (observedEach st d (a.inputs d) a.entry ty
    (captureContents a.store h)).flatten from hy)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hL
  obtain ⟨ts, seen, typed, away, since⟩ := paths o ho
  have done : (LiesOn tc val s x ts y.support z ∨ ∃ e, Met tc val s D x ts e ∧ e.covers z = true) →
      q.covers z = false ∧ (y.support = false → q.overlaps z = false) := by
    rintro (lies | ⟨e, ⟨he, k, c, hc, at_⟩, cov⟩)
    · exact lies.away away.1 away.2
    · rcases since e he with none_ | apart
      · rw [none_ k c hc] at at_
        cases at_
      · exact ⟨(Bool.or_eq_false_iff.1 (apart z cov)).1, fun _ => apart z cov⟩
  cases h with
  | owned => cases sel
  | ref p ks =>
    cases sel
    rw [← show false = d.mode.isSome from hmode] at hy
    obtain ⟨r, hr, lies⟩ := seen_before lawful wrote fit typed comes seen [] y hy hd ht
    have e : z = p.below r := by
      have hz' : some (⟨p.root, p.path ++ y.path⟩ : Place) = some z := hz
      rw [hr, List.nil_append] at hz'
      exact (Option.some.inj hz').symm
    rw [← e] at lies
    exact done lies
  | range b es ks =>
    cases sel
    rw [← show true = d.mode.isSome from hmode] at hy
    exact done (run_before lawful wrote fit typed comes seen.1 seen.2 y hy hd ht z hz)

end UnderRow
end StateProof
end Kernel
