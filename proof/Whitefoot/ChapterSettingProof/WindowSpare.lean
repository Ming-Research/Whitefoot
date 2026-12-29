import Whitefoot.ChapterSettingProof.WindowLayout

/-! # What a window record leaves in place -/

namespace Kernel.ChapterInput
open WinFacts StateProof.WindowChanges

variable {σ : StateSetting} {rows : List RowRegion} {ty : σ.Ty} {a b : Owned}

theorem written_length (layout : MachineWindow σ ty)
    (mem : { path := [], selection := .measure "len" : RowRegion } ∈ rows)
    (spare : rowsSpare σ rows ty a [Layout.len] = true) : False := by
  have h := List.all_eq_true.mp spare _ mem
  simp [RowRegion.parts, RowRegion.region, observePath, layout.len, pathsApart] at h

theorem written_slot {k : Nat} {ks : List Nat} {el : σ.Ty}
    (mem : { path := [], selection := .window "filled" : RowRegion } ∈ rows)
    (he : σ.element ty = some el)
    (slots : σ.rowSlots ty a (.window "filled") (fun _ => none) = some ks) (hk : k ∈ ks)
    (spare : rowsSpare σ rows ty a (σ.toRelSetting.slotPath ty k) = true) : False := by
  have h := List.all_eq_true.mp spare _ mem
  simp only [RowRegion.parts, RowRegion.region, List.map_nil, List.nil_append, List.append_nil,
    observePath, Bool.false_eq_true, ↓reduceIte, Option.bind_some, slots, he, List.all_append,
    Bool.and_eq_true, List.all_cons, List.all_flatMap, List.all_eq_true] at h
  have step := h.2.2 k hk
  simp [pathsApart] at step

theorem written_filled {I : ChapterInput} {t : Ty} {s : WinShape} {v : View} {z : Int} {k : Nat}
    (cells : WindowCells I t s) (view : (WindowLayout.machine s.isRing).view a = some v)
    (words : WindowWords a) (slot : I.slot (.owned t) a z = some k)
    (mem : { path := [], selection := .window "filled" : RowRegion } ∈ rows)
    (spare : rowsSpare I.chapterSetting rows (.owned t) a
      (I.chapterSetting.toRelSetting.slotPath (.owned t) k) = true) : False := by
  obtain ⟨el, he⟩ := slot_element slot
  obtain ⟨n, hn, _, high, sel⟩ := slot_spec slot
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (words.valid Layout.len (by simp))
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (words.valid Layout.cap (by simp))
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (words.valid Layout.head (by simp))
  obtain ⟨len, cap, _⟩ := machine_view view
  have le : l ≤ c := by
    rw [Option.some.inj ((Owned.wordAt_number hl).symm.trans len),
      Option.some.inj ((Owned.wordAt_number hc).symm.trans cap)]
    exact (view_wf view).1
  have ks : I.rowSlots (.owned t) a (.window "filled") (fun _ => none) =
      some ((offsets 0 l).map ((I.cells.subscript t).slot d c)) := by
    simp [rowSlots, he, cells.noRun, hd, hc, rowOffsets, hl, cells.window, le,
      show windowPart? "filled" = some .filled by decide +kernel, partOffsets]
  refine written_slot (σ := I.chapterSetting) mem he ks (List.mem_map.mpr ⟨z.toNat, ?_, ?_⟩) spare
  · have less := Nat.lt_of_lt_of_le high (window_len cells.window hn hl)
    simpa [offsets] using less
  · rcases sel with ⟨plain, rfl⟩ | ⟨_, c', d', hc', hd', _, eq⟩
    · exact plain_slot plain d c _
    · cases hc.symm.trans hc'
      cases hd.symm.trans hd'
      exact eq.symm

theorem shell_kept {i : Nat} {o : Option Owned} (notMap : ∀ m, a ≠ .keyed m)
    (set : a.setAt [i] o = some b) :
    a.tag?.isSome = true ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount := by
  cases a with
  | keyed m => exact absurd rfl (notMap m)
  | agg hp tag ps =>
    obtain ⟨_, hs, rfl⟩ := setAt_one_agg set
    exact ⟨rfl, rfl, (set?_length hs).symm⟩
  | _ => cases set

end Kernel.ChapterInput
