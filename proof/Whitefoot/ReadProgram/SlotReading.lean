import Whitefoot.ChapterSettingProof.RangeWords
import Whitefoot.ChapterSettingProof.Inside
import Whitefoot.ReadProgram.SelectionReading

/-! # From a storage subscript to the slot of a typed value -/

namespace Kernel.ReadProgram.Laws

variable {I : ChapterInput} {t : Ty} {el : MT}

private theorem circularWords {w : Owned} (typed : I.typed w (.owned t) = true)
    (element : I.element (.owned t) = some el) (reads : (I.cells.subscript t).reads = true) :
    ∃ h c, w.wordAt Layout.head = some h ∧ w.wordAt Layout.cap = some c := by
  have head : (rowOf I.inv t).measures.contains .headBounded = true := reads
  have plain := rowOf_all (P := fun r => !r.measures.contains .headBounded ||
    (!(r.parts == .entriesOwned) && !(r.release == .handle))) (by decide +kernel) I.inv t
  rw [head,Bool.not_true,Bool.false_or] at plain
  have keyed : I.cells.keyed t = false := by simpa [ChapterInput.cells,L3.actualCells] using (Bool.and_eq_true_iff.mp plain).1
  have no : L3.rowHandle I.inv t = false := by simpa [L3.rowHandle] using (Bool.and_eq_true_iff.mp plain).2
  obtain ⟨_,e,elem,_⟩ := ChapterInput.element_spec element
  have agg : ∃ hp tag ps, w = .agg hp tag ps := by
    have named : ∃ id ts cs fs, t = .named id ts cs fs := by
      apply Classical.byContradiction
      intro neg
      have run := ChapterInput.typed_no_run typed
      have miss : I.cells.elem t = none :=
        ChapterInput.scalar_elem (fun i ts cs fs eq => neg ⟨i,ts,cs,fs,eq⟩)
          (fun p u eq => by rw [eq] at run; cases run)
      rw [miss] at elem
      cases elem
    obtain ⟨id,ts,cs,fs,rfl⟩ := named
    exact ChapterInput.named_aggregate typed no
  obtain ⟨hp,tag,ps,rfl⟩ := agg
  have fit := ChapterInput.proper_of_typed typed
  unfold ChapterInput.proper at fit
  simp only [elem] at fit
  have held := (Bool.and_eq_true_iff.mp fit).2
  split at held
  · rw [keyed,Bool.false_and] at held; contradiction
  · have desc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2
    have words := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp desc).1).1).2
    obtain ⟨h,hh,hc⟩ := (Option.any_eq_true _ _).mp words
    obtain ⟨c,cc,_⟩ := (Option.any_eq_true _ _).mp hc
    exact ⟨h,c,hh,cc⟩
  · contradiction

/-- A non-segmented bracket with an element uses the same offset,
including wraparound at a circular window's capacity. -/
theorem slotSelects (laws : StateLaws I.chapterSetting) (element : I.element (.owned t) = some el)
    (plain : I.cells.segmented t = false) :
    SlotSelects I.chapterSetting (.owned t) (I.cells.subscript t) := by
  intro w typed
  change I.typed w (.owned t) = true at typed
  obtain ⟨z,len,_⟩ := laws.measure_present (MT.owned t) "len" w typed (laws.element_len (MT.owned t) el element)
  obtain ⟨n,measured,rfl⟩ := Option.map_eq_some_iff.mp
    (show (I.measureNat (.owned t) "len" w).map Int.ofNat = some z from len)
  have here : I.chapterSetting.selectsElement (.owned t) = true := by
    change (!I.cells.segmented t) = true
    rw [plain]; rfl
  have selected (j : Nat) (lt : j < n) : ∃ k, I.slot (.owned t) w j = some k :=
    Option.isSome_iff_exists.mp (laws.slot_inside (MT.owned t) el w j n typed element here len (by omega) (by omega))
  have path (j : Nat) : I.chapterSetting.toRelSetting.slotPath (.owned t) j = Layout.slotPath j := by
    change (if (MT.owned t).isRun then [] else [Layout.slots]) ++ [j] = _
    rw [ChapterInput.typed_no_run (I := I) typed]; rfl
  cases reads : (I.cells.subscript t).reads with
  | false =>
    refine ⟨n,0,0,len,by simp,fun _ => ⟨rfl,rfl⟩,?_⟩
    intro j lt
    obtain ⟨k,h⟩ := selected j lt
    refine ⟨k,h,?_⟩
    simp [ChapterInput.slot,element,plain,measured,lt,reads] at h
    rw [path,ChapterInput.plain_slot reads,h]
  | true =>
    obtain ⟨h,c,head,cap⟩ := circularWords typed element reads
    refine ⟨n,h,c,len,fun _ => ⟨Owned.at_of_wordAt head,Owned.at_of_wordAt cap⟩,by simp,?_⟩
    intro j lt
    obtain ⟨k,e⟩ := selected j lt
    refine ⟨k,e,?_⟩
    simp [ChapterInput.slot,element,plain,measured,lt,reads,head,cap] at e
    rw [path,e.2]

end Kernel.ReadProgram.Laws
