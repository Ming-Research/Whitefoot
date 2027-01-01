module

public import Whitefoot.ChapterSettingProof.Layout
public import Whitefoot.TypeProof.Cells
public import Whitefoot.OwnProofs.Overlap

/-!
# The laws of the chapters' setting on the elements of windows and runs

An offset's slot is the cell's at the head and the capacity, or the offset
itself (`slot_spec`), so the length only bounds the offsets. A type that forms
ranges is no circular window, so its slots are its offsets (`range_plain`). A
window's parts are those WIN-2 names by offset (`partOffsets`), and the slots of
different offsets below the capacity differ (`slot_offset`).
-/

@[expose] public section


namespace Kernel

theorem Owned.wordAt_number {w : Owned} {i n : Nat} (h : w.wordAt i = some n) : w.numberAt i = some n := by
  unfold Owned.wordAt at h
  split at h
  · next z hz =>
    split at h
    · next inside =>
      unfold Owned.numberAt
      rw [hz]
      show (if 0 ≤ z then some z.toNat else none) = some n
      rw [ite_eq_left inside.1]
      exact h
    · cases h
  · cases h

namespace ChapterInput

variable {I : ChapterInput}

/-- A borrow of a fixed array's length reads exactly the measure given by
the type. The storage check rules out a different word [TYPE-12, MSR-1]. -/
theorem array_length_word {t : Ty} {w : Owned} {n : Nat}
    (cell : I.measureCell (.owned t) "len" = some .lenConstant)
    (size : constCapacityOf t = some n) (fits : I.describes t w = true) :
    w.at? [Layout.len] = some (u64V n) ∧ I.measureNat (.owned t) "len" w = some n := by
  have mem : MeasureCell.lenConstant ∈ measuresOf I.inv t := by
    unfold measureCell at cell
    exact List.mem_of_find?_eq_some cell
  simp only [describes, Bool.and_eq_true] at fits
  have ok := List.all_eq_true.mp fits.1.2 _ mem
  have word : w.wordAt Layout.len = some n := by
    cases h : w.wordAt Layout.len with
    | none => simp [MeasureCell.admits, MeasureCell.part, h] at ok
    | some k =>
      simp [MeasureCell.admits, MeasureCell.part, MeasureCell.bounded, size, h] at ok
      rw [ok]
  constructor
  · unfold Owned.wordAt at word
    split at word
    · next z hz =>
      split at word
      · next inside =>
        rw [hz, ← Option.some.inj word, u64V, Int.toNat_of_nonneg inside.1]
      · cases word
    · cases word
  · simp [measureNat, cell, MeasureCell.read, size]

theorem slot_element {t : Ty} {a : Owned} {z : Int} {k : Nat} (h : I.slot (.owned t) a z = some k) :
    ∃ el, I.element (.owned t) = some el := by
  cases he : I.element (.owned t) with
  | some el => exact ⟨el, rfl⟩
  | none => simp [slot, he] at h

/-- The slot of an offset where the type is no circular window. -/
theorem plain_slot {t : Ty} (h : (I.cells.subscript t).reads = false) (hd c j : Nat) :
    (I.cells.subscript t).slot hd c j = j := by
  have h' : (rowOf I.inv t).measures.contains .headBounded = false := h
  show (if (rowOf I.inv t).measures.contains .headBounded = true then slotOf (some hd) (some c) else slotOf none none) j = j
  rw [ite_eq_right fun e => by rw [h'] at e; cases e]
  rfl

/-- A type that forms ranges is no circular window [REF-4]. -/
theorem range_plain {t : Ty} (h : I.cells.rangeKind t ≠ none) : (I.cells.subscript t).reads = false := by
  have all := rowOf_all (P := fun r => decide (r.origin = .noOrigin) || !r.measures.contains .headBounded)
    (by decide +kernel) I.inv t
  have some_ : (rowOf I.inv t).origin ≠ .noOrigin := by
    intro e
    refine h ?_
    show L3.rowRange I.inv t = none
    unfold L3.rowRange
    rw [e]
  have h1 : (!(rowOf I.inv t).measures.contains .headBounded) = true := by
    simpa only [decide_eq_false some_, Bool.false_or] using all
  show (rowOf I.inv t).measures.contains .headBounded = false
  simpa using h1

/-- No value is of the type of a run, which has none (`rowNoValue`). -/
theorem typed_no_run {ty : MT} {a : Owned} (h : I.typed a ty = true) : ty.isRun = false := by
  cases ty with
  | owned t =>
    cases t with
    | run p u =>
      have fit : fitsF I.cells (a.size + 1) (.run p u) a [] = true := h
      cases a with
      | agg heap tag parts =>
        have none : I.cells.noValue (.run p u) = true := rfl
        simp [fitsF, nodeFits, flagsFit, none] at fit
      | handle o =>
        have none : I.cells.handle (.run p u) = false := by cases p <;> rfl
        exact absurd (none.symm.trans fit) Bool.false_ne_true
      | keyed s => exact absurd (show false = true from fit) Bool.false_ne_true
      | int b s z =>
        exact absurd (show false = true from (Bool.and_eq_true_iff.1 fit).2) Bool.false_ne_true
      | float b x =>
        exact absurd (show false = true from (Bool.and_eq_true_iff.1 fit).2) Bool.false_ne_true
      | unit => exact absurd (show false = true from (Bool.and_eq_true_iff.1 fit).2) Bool.false_ne_true
    | _ => rfl
  | _ => rfl

theorem segment_order (tc : TypeCells MT) (ty : MT) (h : I.chapterSetting.rangeCells = some tc) :
    OrderedExtents (tc.segmentExtent ty) := by
  have e : I.cells.overModes = tc := Option.some.inj h
  subst tc
  cases ty with
  | owned t => exact L3.actualCells_ordered I.inv L3.segmentOps.lengths t
  | _ => intro _ _ _ _ _ _ _ _ bad; cases bad

theorem descriptor_slots (tc : TypeCells MT) (ty : MT) (h : I.chapterSetting.rangeCells = some tc)
    (kind : 0 < tc.pageSize ty ∨ tc.segmented ty = true) : ∀ hd c j, (tc.subscript ty).slot hd c j = j := by
  have e : I.cells.overModes = tc := Option.some.inj h
  subst tc
  cases ty with
  | owned t =>
    apply plain_slot (I := I) (t := t)
    have all := rowOf_all (P := fun r =>
      !(r.subscript.contains .page || r.subscript.contains .segmentOffset) || !r.measures.contains .headBounded)
      (by decide +kernel) I.inv t
    have yes : ((rowOf I.inv t).subscript.contains .page ||
        (rowOf I.inv t).subscript.contains .segmentOffset) = true := by
      rcases kind with page | segment
      · change 0 < (if (rowOf I.inv t).subscript.contains .page then L3.pageFor I.inv t else 0) at page
        split at page
        · next hp => exact Bool.or_eq_true_iff.2 (.inl hp)
        · omega
      · exact Bool.or_eq_true_iff.2 (.inr segment)
    show (rowOf I.inv t).measures.contains .headBounded = false
    rw [yes] at all
    simpa using all
  | _ => intros; rfl

theorem run_slots (tc : TypeCells MT) (ty : MT) (h : I.chapterSetting.rangeCells = some tc) :
    (tc.rangeKind ty ≠ none ∨ 0 < tc.pageSize ty ∨ tc.segmented ty = true →
      (∃ a, I.chapterSetting.typed a ty = true) → I.chapterSetting.slotsPath ty = [Layout.slots]) ∧
    (tc.rangeKind ty ≠ none →
      (∀ (a : Owned) (z : Int) (i : Nat), I.chapterSetting.slot ty a z = some i → Int.ofNat i = z) ∧
        ∀ h c j, (tc.subscript ty).slot h c j = j) := by
  have e : I.cells.overModes = tc := Option.some.inj h
  subst e
  constructor
  · rintro _ ⟨a, ha⟩
    show (if ty.isRun then [] else [Layout.slots]) = [Layout.slots]
    rw [typed_no_run ha]
    rfl
  · intro hk
    cases ty with
    | owned t =>
      have plain : (I.cells.subscript t).reads = false := range_plain hk
      refine ⟨fun a z i hs => ?_, plain_slot plain⟩
      obtain ⟨_, _, low, _, at_⟩ := slot_spec (show I.slot (.owned t) a z = some i from hs)
      rcases at_ with ⟨_, rfl⟩ | ⟨reads, _⟩
      · exact Int.toNat_of_nonneg low
      · rw [plain] at reads
        cases reads
    | _ => exact (hk rfl).elim

theorem headWords_word {ty : MT} {d : Path} (h : d ∈ I.headWords ty) : d = [Layout.cap] ∨ d = [Layout.head] := by
  cases ty with
  | owned t =>
    unfold headWords at h
    dsimp only at h
    split at h
    · simpa using h
    · cases h
  | _ => cases h

theorem support_beside_len (ty : MT) (a : Owned) (z : Int) (p : Path)
    (h : I.chapterSetting.measurePath ty a "len" = some p) :
    ∀ d ∈ I.chapterSetting.layoutSupport ty a (.slot z), pathsApart p d = true := by
  intro d hd
  have hp : p = [Layout.len] := len_word (I := I) (ty := ty) h
  subst hp
  have hd' : d ∈ I.layoutWords ty (.slot z) := hd
  unfold layoutWords at hd'
  split at hd'
  · cases hd'
  · rcases headWords_word hd' with rfl | rfl
    · exact pathsApart_ne (by decide) _ _
    · exact pathsApart_ne (by decide) _ _

theorem toNat_same {i z : Int} (hi : 0 ≤ i) (hz : 0 ≤ z) : i.toNat = z.toNat ↔ i = z :=
  ⟨fun h => by rw [← Int.toNat_of_nonneg hi, ← Int.toNat_of_nonneg hz, h], fun h => by rw [h]⟩

theorem slots_aligned (ty : MT) (a b : Owned) (i z : Int) (p q : Nat) (_ : a.tag? = b.tag?)
    (_ : a.partCount = b.partCount)
    (words : ∀ d ∈ I.chapterSetting.layoutSupport ty a (.slot i), a.at? d = b.at? d)
    (hp : I.chapterSetting.slot ty a i = some p) (hq : I.chapterSetting.slot ty b z = some q) : p = q ↔ i = z := by
  cases ty with
  | owned t =>
    have hp : I.slot (.owned t) a i = some p := hp
    have hq : I.slot (.owned t) b z = some q := hq
    obtain ⟨el, he⟩ := slot_element hp
    obtain ⟨_, _, i0, _, sp⟩ := slot_spec hp
    obtain ⟨_, _, z0, _, sq⟩ := slot_spec hq
    have key : p = q ↔ i.toNat = z.toNat := by
      rcases sp with ⟨ra, ep⟩ | ⟨ra, c, h, hc, hh, below, ep⟩
      · rcases sq with ⟨_, eq⟩ | ⟨rb, _⟩
        · rw [ep, eq]
        · rw [ra] at rb
          cases rb
      · rcases sq with ⟨rb, _⟩ | ⟨_, c', h', hc', hh', below', eq⟩
        · rw [ra] at rb
          cases rb
        · have at_ : ∀ d ∈ [[Layout.cap], [Layout.head]], a.at? d = b.at? d := fun d hd => words d (by
            show d ∈ I.layoutWords (.owned t) (.slot i)
            rw [slot_words he ra]
            exact hd)
          have hcb := (Owned.wordAt_eq (at_ [Layout.cap] (by simp))).symm.trans hc
          have hhb := (Owned.wordAt_eq (at_ [Layout.head] (by simp))).symm.trans hh
          cases hcb.symm.trans hc'
          cases hhb.symm.trans hh'
          obtain ⟨_, e, elem, _⟩ := element_spec he
          rw [ep, eq]
          exact ⟨fun same => ((cells_lawful (I := I)).2.1 t (by rw [elem]; rfl) h c).2 _ _ below below' same,
            fun same => by rw [same]⟩
    exact key.trans (toNat_same i0 z0)
  | _ => cases hp

theorem slot_within_both (ty : MT) (a b : Owned) (z n n' : Int) (_ : a.tag? = b.tag?)
    (_ : a.partCount = b.partCount)
    (words : ∀ d ∈ I.chapterSetting.layoutSupport ty a (.slot z), a.at? d = b.at? d)
    (hn : I.chapterSetting.measure ty "len" a = some n) (hn' : I.chapterSetting.measure ty "len" b = some n')
    (below : z < n) (below' : z < n') : I.chapterSetting.slot ty a z = I.chapterSetting.slot ty b z := by
  cases ty with
  | owned t =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (show (I.measureNat (.owned t) "len" a).map Int.ofNat = some n from hn)
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 (show (I.measureNat (.owned t) "len" b).map Int.ofNat = some n' from hn')
    have below : z < (m : Int) := below
    have below' : z < (m' : Int) := below'
    have same : (I.measureNat (.owned t) "len" a).any (offsetBelow z) =
        (I.measureNat (.owned t) "len" b).any (offsetBelow z) := by
      rw [hm, hm']
      show decide (0 ≤ z ∧ z.toNat < m) = decide (0 ≤ z ∧ z.toNat < m')
      exact decide_eq_decide.2 (by omega)
    show I.slot (.owned t) a z = I.slot (.owned t) b z
    rw [slot_below, slot_below, same]
    cases he : I.element (.owned t) with
    | none => rfl
    | some el =>
      cases hr : (I.cells.subscript t).reads with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        have at_ : ∀ p ∈ [[Layout.cap], [Layout.head]], a.at? p = b.at? p := fun p hp => words p (by
          show p ∈ I.layoutWords (.owned t) (.slot z)
          rw [slot_words he hr]
          exact hp)
        rw [Owned.wordAt_eq (at_ [Layout.cap] (by simp)), Owned.wordAt_eq (at_ [Layout.head] (by simp))]
  | _ => rfl

/-! ## The parts of a window -/

/-- The length of a window is at most the number its word holds. -/
theorem window_len {t : Ty} (h : I.cells.window t = true) {a : Owned} {m l : Nat}
    (hm : I.measureNat (.owned t) "len" a = some m) (hl : a.wordAt Layout.len = some l) : m ≤ l := by
  have all := rowOf_all (P := fun r => !L3.rowWindow r ||
      decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "len") = some .lenExact))
    (by decide +kernel) I.inv t
  have win : L3.rowWindow (rowOf I.inv t) = true := h
  simp only [win, Bool.not_true, Bool.false_or, decide_eq_true_eq] at all
  have cell : I.measureCell (.owned t) "len" = some .lenExact := all
  have hm' : (I.measureCell (.owned t) "len").bind (fun c =>
      c.read (measuresOf I.inv t) (constCapacityOf t) (I.measurePage t) a) = some m := hm
  rw [cell] at hm'
  have hm' : (a.numberAt Layout.len).map (fun n =>
      MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) n .lenExact) = some m := hm'
  rw [Owned.wordAt_number hl] at hm'
  have e : MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) l .lenExact = m := Option.some.inj hm'
  rw [← e]
  show (if (measuresOf I.inv t).contains .capConstant = true then ((constCapacityOf t).map (min l)).getD l else l) ≤ l
  split
  · cases constCapacityOf t with
    | none => exact Nat.le_refl l
    | some c => exact Nat.min_le_left l c
  · exact Nat.le_refl l

/-- An offset below the capacity whose slot is an element's is the element's. -/
theorem slot_offset {t : Ty} {a : Owned} {z : Int} {k c h o : Nat} (hs : I.slot (.owned t) a z = some k)
    (hc : a.wordAt Layout.cap = some c) (hh : a.wordAt Layout.head = some h) (ho : o < c)
    (eq : (I.cells.subscript t).slot h c o = k) : o = z.toNat := by
  obtain ⟨el, he⟩ := slot_element hs
  obtain ⟨_, _, _, _, sp⟩ := slot_spec hs
  rcases sp with ⟨ra, ek⟩ | ⟨_, c', h', hc', hh', below, ek⟩
  · rw [plain_slot ra] at eq
    exact eq.trans ek
  · cases hc.symm.trans hc'
    cases hh.symm.trans hh'
    obtain ⟨_, e, elem, _⟩ := element_spec he
    exact ((cells_lawful (I := I)).2.1 t (by rw [elem]; rfl) h c).2 _ _ ho below (eq.trans ek)

theorem window_parts (ty : MT) (a : Owned) (part : String) (idx : String → Option Int) (ks : List Nat) (z n : Int)
    (k : Nat) (hr : I.chapterSetting.rowSlots ty a (.window part) idx = some ks)
    (hn : I.chapterSetting.measure ty "len" a = some n) (hs : I.chapterSetting.slot ty a z = some k) (hk : k ∈ ks) :
    part ≠ "next" ∧ part ≠ "free" ∧ (part = "last" → z = n - 1) := by
  cases ty with
  | owned t =>
    have hs : I.slot (.owned t) a z = some k := hs
    have hr : I.rowSlots (.owned t) a (.window part) idx = some ks := hr
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (show (I.measureNat (.owned t) "len" a).map Int.ofNat = some n from hn)
    obtain ⟨el, he⟩ := slot_element hs
    obtain ⟨m', hm', low, high, _⟩ := slot_spec hs
    cases hm.symm.trans hm'
    cases run : (MT.owned t).isRun with
    | true => simp [rowSlots, he, run] at hr
    | false =>
      simp only [rowSlots, he, run, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨h, hh, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨os, hos, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨l, hl, hos⟩ := Option.bind_eq_some_iff.1 (show (a.wordAt Layout.len).bind (fun n =>
        if (I.cells.window t && decide (n ≤ c)) = true then (windowPart? part).map fun w => partOffsets w n c else none) =
          some os from hos)
      obtain ⟨o, ho, eq⟩ := List.mem_map.1 hk
      split at hos
      · next inside =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at inside
        have short := window_len inside.1 hm hl
        have fits := inside.2
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hos
        have same := slot_offset (o := o) hs hc hh
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
        · subst e
          rw [show windowPart? "next" = some .next by decide +kernel] at hw
          cases hw
          have ho : o ∈ (if l < c then [l] else []) := ho
          split at ho
          · have at_ := List.mem_singleton.1 ho
            have := same (by omega) eq
            omega
          · cases ho
        · subst e
          rw [show windowPart? "free" = some .free by decide +kernel] at hw
          cases hw
          have ho : o ∈ offsets l c := ho
          have ⟨past, inCap⟩ := mem_offsets.1 ho
          have := same inCap eq
          omega
        · subst e
          rw [show windowPart? "last" = some .last by decide +kernel] at hw
          cases hw
          have ho : o ∈ (if 0 < l then [l - 1] else []) := ho
          split at ho
          · have at_ := List.mem_singleton.1 ho
            have := same (by omega) eq
            show z = (m : Int) - 1
            omega
          · cases ho
      · cases hos
  | _ => cases hs

end ChapterInput
end Kernel
