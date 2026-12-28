import Whitefoot.DescribeProof.ClauseReads.PassedTyped
import Whitefoot.DescribeProof.ClauseReads.Shape

/-!
# What a reference argument holds at a call (part L8)

Chapter 7 gives a fit at every selected place, including descriptor words.
For a range, its distinct slots are also pairwise apart. The element type
comes from the range type even when no slot was selected.
-/

namespace Kernel.DescribeProof

private theorem slots_apart {b : Place} {es : List Place} (slots : SlotsOf b es) (distinct : es.Nodup) :
    placesApart es = true := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.1 distinct
    have rest : SlotsOf b ps := fun q hq => slots q (List.mem_cons_of_mem _ hq)
    rw [placesApart]
    refine Bool.and_eq_true.2 ⟨List.all_eq_true.2 ?_, ih rest tail⟩
    intro q hq
    obtain ⟨i, rfl⟩ := slots p List.mem_cons_self
    obtain ⟨j, rfl⟩ := rest q hq
    rcases ov_slots_eq_or_apart b i j with eq | apart
    · exact (fresh (eq.symm ▸ hq)).elim
    · rw [Bool.not_eq_true']
      exact apart

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env}
  {start : EntryStart} {received : start.Formed}

private theorem typed_target (h : DescribePremises w permits src env start received)
    {s : Store} {rty : (R.setting src).Ty} {t : R.BodyTy} {q : Place}
    (own : R.ownType src rty = some t) (fit : holdsFitExcept (R.cells src) s t q [] = true) :
    (ownedAt s q).any (fun u => typedHeld (R.setting src) (.owned u) rty) = true := by
  obtain ⟨u, there, shape⟩ := ClauseReads.fits_value fit
  refine Option.any_eq_true.2 ⟨u, by simp [ownedAt, there], StateProof.typedHeld_of_typed h.laws ?_⟩
  rw [h.typed rty t own u, shape]

theorem passed_capture (h : DescribePremises w permits src env start received)
    {s : Store} {rt : Root → Option R.BodyTy} {rty : (R.setting src).Ty} {t : R.BodyTy}
    {v : Held} {mode : Option RangeMode} (own : R.ownType src rty = some t)
    (ref : ReferenceAt (R.cells src) s rt t v)
    (kind : (v.base.isNone || ((R.cells src).rangeElem? t).isSome) = true)
    (matchesMode : v.base.isSome = mode.isSome) :
    ∃ q, captureTyped (R.setting src) rty mode s q v = true := by
  cases v with
  | owned => exact False.elim ref
  | ref p ks =>
    have none : mode.isNone = true := by
      cases mode with
      | none => rfl
      | some => cases matchesMode
    refine ⟨p, ?_⟩
    simp only [captureTyped, Bool.and_eq_true]
    refine ⟨⟨none, beq_iff_eq.2 rfl⟩, ?_⟩
    exact typed_target h own (ref.fits kind)
  | range b es ks =>
    obtain ⟨whole, e, elem, targets⟩ := ref
    have found : (R.cells src).rangeElem? t = some e := by
      cases he : (R.cells src).rangeElem? t with
      | none => simp [Held.base, he] at kind
      | some _ => exact (rangeElem_eq he).symm.trans elem
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 (h.types.ranges rty t e own found)
    obtain ⟨e', ownEl, elem'⟩ := h.types.elements rty el t own element
    obtain rfl : e = e' := Option.some.inj (elem.symm.trans elem')
    obtain ⟨slots, distinct⟩ := ov_range_ok whole
    refine ⟨b.toPlace, ?_⟩
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true]
    refine ⟨⟨⟨matchesMode.symm, beq_iff_eq.2 rfl⟩, slots_apart slots distinct⟩, el, element, fun p hp => ?_⟩
    refine ⟨?_, typed_target h ownEl (targets p hp).fits⟩
    obtain ⟨k, rfl⟩ := slots p hp
    exact ov_covers_below _ _

end Kernel.DescribeProof
