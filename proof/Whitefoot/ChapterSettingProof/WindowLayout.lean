import Whitefoot.ChapterSettingProof.Inside
import Whitefoot.ChapterSettingProof.WindowOverlay

/-! # Reading the operand window in the chapter setting -/

namespace Kernel.ChapterInput
open WinFacts StateProof.WindowChanges

variable {I : ChapterInput} {t : Ty} {s : WinShape} {a : Owned}

/-- The layout facts common to the inline and runtime windows. -/
structure WindowCells (I : ChapterInput) (t : Ty) (s : WinShape) : Prop where
  layout : MachineWindow I.chapterSetting (.owned t)
  ring : (I.cells.subscript t).reads = s.isRing
  head : s.isRing = true → ∀ w, I.chapterSetting.measurePath (.owned t) w "head" = some [Layout.head]
  window : I.cells.window t = true
  plain : I.cells.segmented t = false
  noKey : I.cells.keyed t = false
  noRun : (MT.owned t).isRun = false

theorem window_cells (shape : shapeOf t = some s) (el : (I.element (.owned t)).isSome = true) :
    WindowCells I t s := by
  unfold shapeOf at shape
  split at shape <;> cases shape
  all_goals
    refine ⟨⟨rfl, el, fun _ => rfl, fun _ => rfl⟩, rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro h _
    first | rfl | cases h

/-- The actual descriptor words of a typed window, including the unused
origin word in a linear layout. -/
structure WindowWords (a : Owned) : Prop where
  stored : StoredWords a
  head : ∃ n, a.at? [Layout.head] = some (u64V n)
  valid : ∀ i ∈ [Layout.len, Layout.cap, Layout.head], (a.wordAt i).isSome = true

theorem window_words (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) :
    WindowWords a := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp cells.layout.element
  obtain ⟨parts, e, elem, _⟩ := element_spec (I := I) (t := t) he
  have agg : ∃ hp tag ps, a = .agg hp tag ps := by
    cases t with
    | named id ts cs fs => exact named_aggregate (I := I) typed (parts_no_handle (by rw [parts, Bool.or_true]))
    | run .. => cases cells.noRun
    | _ => change L3.slotType I.inv _ = some e at elem; rw [scalar_elem (by intros; contradiction) (by intros; contradiction)] at elem; cases elem
  obtain ⟨hp, tag, ps, rfl⟩ := agg
  have fit : fitsF I.cells ((Owned.agg hp tag ps).size + 1) t (.agg hp tag ps) [] = true := typed
  simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, elem, cells.noKey, Bool.and_eq_true] at fit
  obtain ⟨l, c, d, hl, hc, hd, ⟨l0, c0, d0⟩, rest, rfl⟩ :=
    words_there (I := I) (heap := hp) (tag := tag) fit.2.2.2
  refine ⟨⟨⟨l.toNat, ?_⟩, ⟨c.toNat, ?_⟩, by intros; contradiction⟩, ⟨d.toNat, ?_⟩, ?_⟩
  · unfold u64V
    rw [Int.toNat_of_nonneg l0]
    rfl
  · unfold u64V
    rw [Int.toNat_of_nonneg c0]
    rfl
  · unfold u64V
    rw [Int.toNat_of_nonneg d0]
    rfl
  · intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> first | rw [hl]; rfl | rw [hc]; rfl | rw [hd]; rfl

theorem view_head {v : View} (view : (WindowLayout.machine true).view a = some v)
    (words : WindowWords a) : a.at? [Layout.head] = some (u64V v.head) := by
  rw [view_split] at view
  obtain ⟨_, _, view⟩ := bind_some view
  obtain ⟨_, _, view⟩ := bind_some view
  obtain ⟨hd, h, view⟩ := bind_some view
  obtain ⟨_, _, view⟩ := bind_some view
  rw [(viewCore_wf view).2.2]
  exact word_at h words.head

end Kernel.ChapterInput
