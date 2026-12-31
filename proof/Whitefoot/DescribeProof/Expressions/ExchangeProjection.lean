module

public import Whitefoot.DescribeProof.Expressions.ThroughFound
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.StateProof.Selections

/-!
# Exchange through an element of a projected run [OP-11, REF-4]

The selected element has two ordinals. After a part write, even one
replacing that element, the parent version still has room at its original
ordinal. Occupancy and typing come from the actual store separately.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof

variable {σ : StateSetting} {s : Store} {src : RangeSource} {parent : String}
  {b : RunBase} {es ks xs keys : List Place} {old new y : Owned}

/-- A slice and its parent share the physical slot. Only the parent's
index is used to update the version. The child may itself be a slice. -/
theorem exchange_projected_slot {idx : String → Option Int} {name : String} {n : Int}
    {tr ty : σ.Ty} {q : Place} {i : Nat} {tail : Path}
    (projection : src.projection = some parent) (base : Option Place)
    (apart : placesApart es = true) (subset : ∀ x ∈ xs, x ∈ es)
    (refers : σ.referent tr = some ty) (held : ElementsHeld σ s ty xs)
    (offset : idx name = some n) (low : 0 ≤ n) (picked : xs[n.toNat]? = some q)
    (size : old.partCount = es.length) (write : old.setAt (i :: tail) (some y) = some new) :
    ∃ j el w, es[j]? = some q ∧ σ.element ty = some el ∧
      ownedAt s q = some w ∧ typedHeld σ (.owned w) el = true ∧
      selectedPlace σ s idx ty (.range b xs keys) [.index name] = some q ∧
      src.address σ idx base (some (.range b es ks)) (some (.range b xs keys))
        (some tr) (some new) [.index name] = some (q, [j]) ∧ new.partAt [j] = true := by
  have mem := List.mem_of_getElem? picked
  obtain ⟨j, atParent⟩ := List.mem_iff_getElem?.1 (subset q mem)
  have loc := versionPath_projected (b := b) (ks := ks) projection base apart atParent
  have room : j < new.partCount := by
    rw [← (setAt_shape write).2, size]
    exact (List.getElem?_eq_some_iff.1 atParent).1
  obtain ⟨el, element, each⟩ := held
  obtain ⟨w, actual, typed⟩ := each q mem
  refine ⟨j, el, w, atParent, element, actual, typed, ?_, ?_, ?_⟩
  · simp [selectedPlace, offset, low, guard, element, derefStep, picked]
  · have slot := setAt_lt room none
    simp [RangeSource.address, RangeSource.elementAddress, offset, low, guard,
      derefStep, picked, loc, refers, element, slot]
  · cases new <;> first | rfl | exact absurd room (Nat.not_lt_zero _)

/-- If the first write is inside the same slot, lift the exchange's
non-ancestry to the two suffixes. This permits equality. The walk
uses the element type to keep the layout words it consults. -/
theorem exchange_projected_below (laws : StateLaws σ)
    {idx : String → Option Int} {name : String} {n : Int} {tr ty el tp tq : σ.Ty}
    {q : Place} {j : Nat} {rest : SPath} {r d : Path} {before after : Owned}
    (projection : src.projection = some parent) (base : Option Place)
    (apart : placesApart es = true) (original : es[j]? = some q)
    (refers : σ.referent tr = some ty) (element : σ.element ty = some el)
    (offset : idx name = some n) (low : 0 ≤ n) (picked : xs[n.toNat]? = some q)
    (steps : rest ≠ []) (walk : walkPath σ idx before el rest = some (r, tq))
    (way : TypeLeads σ (tagsIn before) el d tp)
    (write : before.setAt d (some y) = some after)
    (safe : (q.below d).covers (q.below r) = true → q.below d = q.below r)
    (typed : σ.typed after el = true) (atSlot : new.at? [j] = some after)
    (inside : new.partAt [j] = true) :
    src.address σ idx base (some (.range b es ks)) (some (.range b xs keys))
      (some tr) (some new) (.index name :: rest) = some (q.below r, [j] ++ r) ∧
      new.partAt ([j] ++ r) = true := by
  have spare : d <+: r → d = r := by
    rintro ⟨tail, rfl⟩
    have over : (q.below d).covers (q.below (d ++ tail)) = true := by
      apply covers_iff.2
      exact ⟨rfl, tail, by simp [Place.below, List.append_assoc]⟩
    exact List.append_cancel_left (congrArg Place.path (safe over) :
      q.path ++ d = q.path ++ (d ++ tail))
  have kept := ReferencesSelect.walk_led laws way walk write spare (by intro h; cases h)
  have loc := versionPath_projected (b := b) (ks := ks) projection base apart original
  exact ⟨address_of offset low picked loc (refTy := some tr) refers element
    (fun _ => List.cons_ne_nil _ _) atSlot kept,
    FormsProof.partAt_below atSlot (partAt_unmapped inside) (FormsProof.walk_ends_inside laws typed steps kept)
      (Writes.walk_ne_nil steps kept)⟩

end Kernel.DescribeProof
