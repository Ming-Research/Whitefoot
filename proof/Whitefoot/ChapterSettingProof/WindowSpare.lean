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
  exact Bool.false_ne_true (step.2.symm.trans (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)))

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
  refine written_slot (σ := I.chapterSetting) (ty := .owned t) (a := a) (el := el) (k := k) mem he ks (List.mem_map.mpr ⟨z.toNat, ?_, ?_⟩) spare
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
    exact ⟨rfl, rfl, set?_length hs⟩
  | _ => cases set


open WindowRecords

/-- Each partial write either declares the old filled slots or preserves
all elements still in range in both versions. -/
theorem partial_window {I : ChapterInput} {t : Ty} {s : WinShape} {op : WinOp} {x : String}
    {L : WindowLayout} {v : View} {es : List Owned}
    (shape : shapeOf t = some s) (element : (I.element (.owned t)).isSome = true)
    (typed : I.typed a (.owned t) = true) (read : viewOf Layouts.machine t a = some (L, v))
    (store : L.store a { v with elems := es } = some b) (fits : es.length ≤ v.cap)
    (len : { path := [], selection := .measure "len" : RowRegion } ∈ writes op x)
    (kept : { path := [], selection := .window "filled" : RowRegion } ∈ writes op x ∨
      ∀ i, i < v.len → i < es.length → v.elems[i]? = es[i]?)
    (order : changes op x = [lengthChange, slotsChange] ∨ changes op x = [slotsChange, lengthChange] ∨
      changes op x = [slotsChange, lengthChange, slotsChange]) :
  headerOverlay I.chapterSetting false a b (.owned t) (changes op x) = b ∧
  ((∀ row ∈ writes op x, row ≠ { path := [], selection := .whole, suffix := [] }) →
  (a.tag?.isSome = true ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount) ∧
  (∀ (c : Owned) (q : LayoutQuery), c.tag? = a.tag? → c.partCount = a.partCount → ∀ d ∈ layoutPaths I.chapterSetting (.owned t) c q,
    rowsSpare I.chapterSetting (writes op x) (.owned t) a d = true → a.at? d = b.at? d) ∧
  (∀ (s : ObservationStep) (p q : Path) (el el' : I.chapterSetting.Ty), s.part I.chapterSetting a (.owned t) = some (p, el) →
    s.part I.chapterSetting b (.owned t) = some (q, el') → rowsSpare I.chapterSetting (writes op x) (.owned t) a p = true → a.at? p = b.at? q) ∧
  ∀ (z n n' : Int), (I.chapterSetting.element (.owned t)).isSome = true → I.chapterSetting.measure (.owned t) "len" a = some n → I.chapterSetting.measure (.owned t) "len" b = some n' →
    0 ≤ z → z < n → z < n' → (I.chapterSetting.slot (.owned t) a z).isSome = true ∧ (I.chapterSetting.slot (.owned t) b z).isSome = true) := by
  have cells := window_cells shape element
  have words := window_words cells typed
  obtain ⟨layout, view⟩ := viewOf_some read
  have machine := layout_of layout shape
  subst L
  let next := { v with elems := es }
  have stored : (WindowLayout.machine s.isRing).view b = some next :=
    machine_readsBack t _ a b v next layout view fits (view_wf view).2.1 (view_wf view).2.2 store
  have head : s.isRing = true → a.at? [Layout.head] = some (u64V next.head) := by
    intro ring
    rw [ring] at view
    exact view_head (v := v) view words
  obtain ⟨mid, hp, tag, ps, old, size, h₁, h₂⟩ := boundary_steps view store words.stored head rfl
  have same : ∀ i, i ≠ Layout.len → i ≠ Layout.slots → a.at? [i] = b.at? [i] := by
    intro i nl ns
    rw [at_other h₂ ns, at_other h₁ nl]
  have before := viewed cells view (fun i mem => words.valid i (List.mem_cons_of_mem _ mem))
  have after := viewed cells stored (by
    intro i mem
    have good := words.valid i (List.mem_cons_of_mem _ mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rw [← Owned.wordAt_eq (same _ (by decide) (by decide))] <;> exact good)
  refine ⟨boundary_overlay cells.layout words.stored old size h₁ h₂ order, fun _ => ?_⟩
  obtain ⟨tagged, tag₁, count₁⟩ := shell_kept words.stored.2.2 h₁
  obtain ⟨_, tag₂, count₂⟩ := shell_kept (still_unkeyed h₁ words.stored.2.2) h₂
  refine ⟨⟨tagged, tag₁.trans tag₂, count₁.trans count₂⟩, ?_, ?_, ?_⟩
  · intro c q _ _ d mem spare
    obtain ⟨i, rfl, ns⟩ := lookupPaths_words (I := I) (ty := .owned t) (q := q) mem
    exact same i (fun eq => by subst i; exact written_length cells.layout len spare) ns
  · intro step p q el el' ha hb spare
    have none_ : (rowOf I.inv t).parts.hasFields = true → False := by
      intro fields
      rw [element_none fields] at element
      cases element
    cases part_reaches (I := I) ha with
    | field hf => exact (none_ (field_spec hf).1).elim
    | payload _ hp _ _ =>
      obtain ⟨_, _, _, hv, _⟩ := payload_spec hp
      exact (none_ (by rw [(tagged_spec hv).1]; rfl)).elim
    | @index z k _ _ hs =>
      cases part_reaches (I := I) hb with
      | @index _ j _ _ hs' =>
        rcases kept with filled | kept
        · exact (written_filled cells view words hs filled spare).elim
        obtain ⟨low, lhs⟩ := before.entry z k hs
        obtain ⟨high, rhs⟩ := after.entry z j hs'
        unfold RelSetting.slotPath
        rw [cells.layout.slots]
        exact lhs.trans ((kept _ low high).trans rhs.symm)
  · intro z n n' _ hn hn' low high high'
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp
      (show (I.measureNat (.owned t) "len" a).map Int.ofNat = some n from hn)
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp
      (show (I.measureNat (.owned t) "len" b).map Int.ofNat = some n' from hn')
    change (I.slot (.owned t) a z).isSome = true ∧ (I.slot (.owned t) b z).isSome = true
    change z < (m : Int) at high
    change z < (m' : Int) at high'
    rw [before.below z m hm low (by omega), after.below z m' hm' low (by omega)]
    exact ⟨rfl, rfl⟩

end Kernel.ChapterInput
