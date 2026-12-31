module

public import Whitefoot.StateProof.Header.Slots
public import Whitefoot.StateProof.TypedPath
public import Whitefoot.ChapterSettingProof.Values

/-! # Supplying the descriptor at an ordinary indexed base (WIN-1) -/

@[expose] public section


namespace Kernel.HeaderPaths
open StateProof.PlacesAgree

variable {I : ChapterInput} {w : Owned} {t : Ty}

/-- A storage row reads its length word. Even a constant capacity does
not change the result on a value admitted by the row. -/
private theorem length_read (row : (rowOf I.inv t).parts = .elementsOwned)
    (desc : I.describes t w = true) {n : Nat} (len : wordIn w Layout.len = some n)
    {m : Nat} (read : I.chapterSetting.measure (.owned t) "len" w = some (m : Int)) : m = n := by
  have noRun := rowOf_all (P := fun r => !(r.parts == .elementsOwned) ||
      !((r.measures.filter (· != .noMeasure)).contains .runLen)) (by decide +kernel) I.inv t
  have absent : MeasureCell.runLen ∉ measuresOf I.inv t := by
    simpa [measuresOf, row] using noRun
  have src : (I.measureNat (.owned t) "len" w).map Int.ofNat = some (m : Int) := read
  obtain ⟨k, hk, eq⟩ := Option.map_eq_some_iff.mp src
  have km : k = m := congrArg Int.toNat eq
  subst k
  obtain ⟨cell, hc, value⟩ := Option.bind_eq_some_iff.mp hk
  have find : (measuresOf I.inv t).find? (·.name == "len") = some cell := hc
  have name : cell.name = "len" := by simpa using List.find?_some find
  have mem := List.mem_of_find?_eq_some find
  simp only [ChapterInput.describes, Bool.and_eq_true] at desc
  have admits := List.all_eq_true.mp desc.1.2 cell mem
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp desc.1.1.1
  have same : l = n := by
    unfold Owned.wordAt at hl
    split at hl
    · next z hz =>
      split at hl
      · unfold wordIn at len
        rw [hz] at len
        exact Option.some.inj (hl.symm.trans len)
      · contradiction
    · contradiction
  subst l
  have number := Owned.wordAt_number hl
  cases cell <;> try exact absurd name (by decide)
  case runLen => exact absurd mem absent
  all_goals
    cases cap : constCapacityOf t <;>
      simp [MeasureCell.admits, MeasureCell.part, MeasureCell.read, MeasureCell.bounded,
        cap, hl, number] at admits value
    all_goals first | exact value.symm | exact value.symm.trans admits | grind

/-- Derive the facts used by slotStep from the type of the physical
address, the value's fit, and the storage row of its declared type. -/
theorem chapterBase [DecidableEq Ty] {s : Store} {rt : Root → Option Ty} {p : Place} {e : Ty}
    (storage : RowEdit.storageAt I.cells s rt p = some t) (atBase : ownedAt s p = some w)
    (row : (rowOf I.inv t).parts = .elementsOwned) (elem : I.cells.elem t = some e)
    (plain : (I.cells.primitive t || I.cells.handle t) = false) (keyed : I.cells.keyed t = false)
    (seg : I.cells.segmented t = false) (typed : I.typed w (.owned t) = true) :
    Base I.chapterSetting I.cells s rt p w (.owned t) t := by
  refine ⟨storage, ?_, ?_⟩
  · change (if (MT.owned t).isRun then [] else [Layout.slots]) = _
    rw [ChapterInput.typed_no_run typed]
    rfl
  have shape := StateProof.TypedPath.shaped_of_fit (m := w.size + 1) elem plain keyed typed
  have proper := ChapterInput.proper_of_typed typed
  unfold RegionReads.Shaped windowShapedExcept at shape
  split at shape
  · rename_i heap tag bl sl l bc sc c bh sh h hp k slots rest
    simp only [Bool.and_eq_true, decide_eq_true_eq, filledEnd, seg, Bool.false_eq_true, ↓reduceIte] at shape
    simp only [ChapterInput.proper, elem, Bool.and_eq_true] at proper
    refine ⟨l.toNat, h.toNat, c.toNat, ?_, shape.1.1.2, ?_⟩
    · rw [descriptor, wordAt_eq atBase, wordAt_eq atBase, wordAt_eq atBase]
      rfl
    · intro m read
      exact Nat.le_of_eq (length_read row proper.2.1.2 rfl read)
  · contradiction

end Kernel.HeaderPaths
