module

public import Whitefoot.ChapterSettingProof.Measures
public import Whitefoot.ChapterSettingProof.Occupied
public import Whitefoot.OwnProofs.SlotOfFit

/-! # Presence of each part reached by a single observation -/

@[expose] public section


namespace Kernel.ChapterInput

variable {I : ChapterInput} {t : Ty} {a : Owned}

/-- For storage with a value, the length read agrees with its stored word,
including when the read uses the type's constant. -/
private theorem read_length (row : (rowOf I.inv t).parts = .elementsOwned)
    (desc : I.describes t a = true) {l : Nat} (len : a.wordAt Layout.len = some l) :
    I.measureNat (.owned t) "len" a = some l := by
  have all := rowOf_all (P := fun r => !(r.parts == .elementsOwned) ||
    ((r.measures.filter (· != .noMeasure)).find? (·.name == "len")).any
      (fun c => decide (c.part = some Layout.len ∧ c ≠ .pageCount))) (by decide +kernel) I.inv t
  rw [row] at all
  have found : ((measuresOf I.inv t).find? (·.name == "len")).any
      (fun c => decide (c.part = some Layout.len ∧ c ≠ .pageCount)) = true := all
  obtain ⟨c, hc, ok⟩ := (Option.any_eq_true _ _).1 found
  obtain ⟨part, ordinary⟩ := of_decide_eq_true ok
  simp only [describes, Bool.and_eq_true] at desc
  have admit := List.all_eq_true.mp desc.1.2 c (List.mem_of_find?_eq_some hc)
  simp only [measureNat]
  rw [show I.measureCell (.owned t) "len" = some c from hc, Option.bind_some,
    read_admitted part len admit, ite_eq_right ordinary]

/-- An admitted offset has a physical slot and that slot is occupied. -/
private theorem filled {el : MT} {z : Int} {n : Nat}
    (typed : I.typed a (.owned t) = true) (elem : I.element (.owned t) = some el)
    (single : I.cells.segmented t = false) (len : I.measureNat (.owned t) "len" a = some n)
    (lo : 0 ≤ z) (hi : z.toNat < n) :
    ∃ k, I.slot (.owned t) a z = some k ∧ (a.at? [Layout.slots, k]).isSome = true := by
  obtain ⟨row, e, he, _⟩ := element_spec elem
  have element := Option.isSome_iff_exists.mpr ⟨e, he⟩
  obtain ⟨r, shape, desc⟩ := storage_shape typed row element
  have length := @read_length I t a r desc
  simp only [describes, Bool.and_eq_true] at desc
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp desc.1.1.1
  obtain ⟨h, hh, rest⟩ := (Option.any_eq_true _ _).1 desc.1.1.2
  obtain ⟨c, hc, _⟩ := (Option.any_eq_true _ _).1 rest
  have eq := Option.some.inj (len.symm.trans (length hl))
  subst n
  obtain ⟨sh, tag, xs, slots, _, bound, _, holds⟩ := WaysKept.shaped_slots shape hh hc hl
  have end_ : filledEnd I.cells t l c = l := by simp [filledEnd, single]
  rw [end_] at bound holds
  have below := Nat.lt_of_lt_of_le hi bound
  have inside := (cells_lawful (I := I)).slot_lt t element h c z.toNat below
  refine ⟨(I.cells.subscript t).slot h c z.toNat, ?_, ?_⟩
  · cases reads : (I.cells.subscript t).reads with
    | false => simp [slot, elem, single, len, lo, reads, plain_slot reads] <;> omega
    | true => simp [slot, elem, single, len, lo, reads, hc, hh] <;> omega
  · obtain ⟨w, got⟩ := holds _ inside
      (List.mem_map.mpr ⟨_, mem_offsets.mpr ⟨Nat.zero_le _, hi⟩, rfl⟩)
    rw [show [Layout.slots, (I.cells.subscript t).slot h c z.toNat] =
      [Layout.slots] ++ [(I.cells.subscript t).slot h c z.toNat] from rfl,
      ov_at?_append, slots, Option.bind_some]
    simp [Owned.at?, got]

theorem slot_inside (ty el : MT) (a : Owned) (z n : Int)
    (typed : I.typed a ty = true) (elem : I.element ty = some el)
    (single : I.chapterSetting.selectsElement ty = true)
    (len : (I.measureNat ty "len" a).map Int.ofNat = some n)
    (lo : 0 ≤ z) (hi : z < n) : (I.slot ty a z).isSome = true := by
  cases ty with
  | owned t =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp len
    have one : (!I.cells.segmented t) = true := single
    rw [Bool.not_eq_true'] at one
    obtain ⟨j, hj, _⟩ := filled typed elem one hk lo (by change z < (k : Int) at hi; omega)
    rw [hj]
    rfl
  | _ => cases typed

private theorem one_field (plain : StructsPlain I) {ty el : MT} {i : Nat}
    (typed : I.typed a ty = true) (step : TypeStep I.chapterSetting (tagsIn a []) ty [i] el) :
    (a.at? [i]).isSome = true := by
  obtain ⟨s, known, fit⟩ := value_root typed
  obtain ⟨v, _, open_, how⟩ := valueSteps plain _ _ _ _ _ known step
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp open_
  obtain ⟨hp, tag, ps, rfl⟩ := FitEdit.agg_of_fit (m := a.size + 1) np nh fit
  rcases how with ⟨j, eq, none_, get⟩ | ⟨_, bad, _⟩
  · cases eq
    obtain ⟨w, got, _⟩ := part_fit_except (n := (Owned.agg hp tag ps).size) (ex := []) fit rfl none_
      (get (.agg hp tag ps) rfl rfl) rfl
    exact Option.isSome_iff_exists.mpr ⟨w, got⟩
  · cases bad

theorem part_present (plain : StructsPlain I) (ty el : MT) (a : Owned) (s : ObservationStep) (p : Path)
    (typed : I.typed a ty = true) (part : s.part I.chapterSetting a ty = some (p, el)) :
    (a.at? p).isSome = true := by
  have step := DescribeProof.ReferencesSelect.typeStep_of_part part
  cases s with
  | index z =>
    cases ty with
    | owned t =>
      simp only [ObservationStep.part] at part
      split at part
      · rename_i u k elem slotAt
        cases part
        have slotAt : I.slot (.owned t) a z = some k := slotAt
        obtain ⟨n, len, lo, hi, _⟩ := slot_spec slotAt
        have single : I.cells.segmented t = false := by
          cases h : I.cells.segmented t with
          | true => simp [slot, h] at slotAt
          | false => rfl
        obtain ⟨j, hj, holds⟩ := filled typed elem single len lo hi
        cases Option.some.inj (hj.symm.trans slotAt)
        rw [slotPath_stored (typed_no_run typed)]
        exact holds
      · cases part
    | _ => cases typed
  | field f =>
    obtain ⟨⟨i, _⟩, _, eq⟩ := Option.map_eq_some_iff.1
      (show (I.field ty f).map (fun e => ([e.1], e.2)) = some (p, el) from part)
    cases eq
    exact one_field plain typed step
  | payload vn f =>
    simp only [ObservationStep.part] at part
    split at part
    · split at part
      · cases part
        exact one_field plain typed step
      · cases part
    · cases part
  | _ => simp [ObservationStep.part] at part

end Kernel.ChapterInput
