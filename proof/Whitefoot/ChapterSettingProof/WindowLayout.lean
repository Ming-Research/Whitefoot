module

public import Whitefoot.ChapterSettingProof.Inside
public import Whitefoot.ChapterSettingProof.WindowOverlay

/-! # Reading the operand window in the chapter setting -/

@[expose] public section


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
  named : ∃ id ts cs fs, t = .named id ts cs fs
  noRun : (MT.owned t).isRun = false

theorem window_cells (shape : shapeOf t = some s) (el : (I.element (.owned t)).isSome = true) :
    WindowCells I t s := by
  unfold shapeOf at shape
  split at shape <;> cases shape
  all_goals
    refine ⟨⟨rfl, el, fun _ => rfl, fun _ => rfl⟩, rfl, ?_, rfl, rfl, rfl, ⟨_, _, _, _, rfl⟩, rfl⟩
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
    obtain ⟨id, ts, cs, fs, rfl⟩ := cells.named
    exact named_aggregate (I := I) typed (parts_no_handle (by rw [parts, Bool.or_true]))
  obtain ⟨hp, tag, ps, rfl⟩ := agg
  have fit : fitsF I.cells ((Owned.agg hp tag ps).size + 1) t (.agg hp tag ps) [] = true := typed
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte, elem, cells.noKey, Bool.and_eq_true] at fit
  obtain ⟨l, c, d, hl, hc, hd, ⟨l0, c0, d0⟩, rest, rfl⟩ :=
    words_there (I := I) (heap := hp) (tag := tag) fit.2.2.2
  refine ⟨⟨⟨l.toNat, ?_⟩, ⟨c.toNat, ?_⟩, by intro m eq; cases eq⟩, ⟨d.toNat, ?_⟩, ?_⟩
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


/-- A view lists the filled slots in logical order, including across a wrap. -/
theorem view_at {ring : Bool} {v : View} (view : (WindowLayout.machine ring).view a = some v)
    (k : Nat) (hk : k < v.len) :
    a.at? [Layout.slots, (v.head + k) % v.cap] = v.elems[k]? := by
  rw [view_split] at view
  obtain ⟨n, _, view⟩ := bind_some view
  obtain ⟨c, _, view⟩ := bind_some view
  obtain ⟨hd, _, view⟩ := bind_some view
  obtain ⟨ss, hs, core⟩ := bind_some view
  obtain ⟨hp, tag, ps, atSlots, rfl⟩ : ∃ hp tag ps, a.at? [Layout.slots] = some (.agg hp tag ps) ∧
      ps.toList = ss := by
    unfold WinFacts.slotsAt at hs
    generalize h : a.at? (WindowLayout.machine ring).slots = o at hs
    cases o with
    | none => cases hs
    | some x =>
      cases x
      case agg hp tag ps => exact ⟨hp, tag, ps, h, Option.some.inj hs⟩
      all_goals cases hs
  have cap := (viewCore_wf core).1
  have pos : max v.cap 1 = v.cap := by omega
  unfold viewCore at core
  split at core
  · split at core
    · rename_i full
      have eq := Option.some.inj core
      subst v
      have size := eq_of_beq (Bool.and_eq_true_iff.mp full).1
      change max c 1 = c at pos
      unfold View.len at hk
      rw [size] at hk
      dsimp only
      rw [filterMap_full _ n size k hk, pos, get?_toList]
      rw [show [Layout.slots, (hd + k) % c] = [Layout.slots] ++ [(hd + k) % c] from rfl,
        rel_at?_append, atSlots]
      simp only [Option.bind_some, Owned.at?]
      cases ps.get? ((hd + k) % c) with
      | none => rfl
      | some o => cases o <;> rfl
    · cases core
  · cases core

/-- What a slot lookup needs from either version. Only the old length
must fit in a word for reading a row selection. -/
structure Viewed (I : ChapterInput) (t : Ty) (a : Owned) (v : View) : Prop where
  short : ∀ n, I.measureNat (.owned t) "len" a = some n → n ≤ v.len
  below : ∀ z : Int, ∀ n, I.measureNat (.owned t) "len" a = some n → 0 ≤ z → z.toNat < n →
    I.slot (.owned t) a z = some ((v.head + z.toNat) % v.cap)
  entry : ∀ z k, I.slot (.owned t) a z = some k →
    z.toNat < v.len ∧ a.at? [Layout.slots, k] = v.elems[z.toNat]?

theorem viewed {v : View} (cells : WindowCells I t s)
    (view : (WindowLayout.machine s.isRing).view a = some v)
    (valid : ∀ i ∈ [Layout.cap, Layout.head], (a.wordAt i).isSome = true) :
    Viewed I t a v := by
  obtain ⟨le, _, plain⟩ := view_wf view
  obtain ⟨hl, hc, _⟩ := machine_view view
  have short : ∀ n, I.measureNat (.owned t) "len" a = some n → n ≤ v.len := by
    intro n hn
    have cell : I.measureCell (.owned t) "len" = some .lenExact := by
      have all := rowOf_all (P := fun r => !L3.rowWindow r ||
        decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "len") = some .lenExact))
        (by decide +kernel) I.inv t
      have win : L3.rowWindow (rowOf I.inv t) = true := cells.window
      simp only [win, Bool.not_true, Bool.false_or, decide_eq_true_eq] at all
      exact all
    simp only [measureNat, cell] at hn
    have h : (a.numberAt Layout.len).map (fun m =>
      MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) m .lenExact) = some n := hn
    rw [show a.numberAt Layout.len = some v.len from hl] at h
    have eq : MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) v.len .lenExact = n := Option.some.inj h
    rw [← eq]
    show (if (measuresOf I.inv t).contains .capConstant = true then
      ((constCapacityOf t).map (min v.len)).getD v.len else v.len) ≤ v.len
    split
    · cases constCapacityOf t with
      | none => exact Nat.le_refl _
      | some c => exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  have below : ∀ z : Int, ∀ n, I.measureNat (.owned t) "len" a = some n → 0 ≤ z → z.toNat < n →
      I.slot (.owned t) a z = some ((v.head + z.toNat) % v.cap) := by
    intro z n hn low high
    have bound := Nat.lt_of_lt_of_le high (Nat.le_trans (short n hn) le)
    obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp cells.layout.element
    have he : I.element (.owned t) = some el := he
    simp only [slot, he, cells.plain, ↓reduceIte,
      hn, Option.bind_some, low, high, and_self, cells.ring]
    cases ring : s.isRing with
    | false =>
      rw [ring] at plain
      rw [plain rfl, Nat.zero_add, Nat.mod_eq_of_lt bound]
      rfl
    | true =>
      rw [ring] at view
      obtain ⟨c, cap⟩ := Option.isSome_iff_exists.mp (valid Layout.cap (by simp))
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (valid Layout.head (by simp))
      have ec : c = v.cap := Option.some.inj ((Owned.wordAt_number cap).symm.trans hc)
      have ed : d = v.head := by
        rw [view_split] at view
        obtain ⟨_, _, view⟩ := bind_some view
        obtain ⟨_, _, view⟩ := bind_some view
        obtain ⟨_, hh, view⟩ := bind_some view
        obtain ⟨_, _, core⟩ := bind_some view
        exact (Option.some.inj ((Owned.wordAt_number hd).symm.trans hh)).trans (viewCore_wf core).2.2.symm
      subst c d
      have read : (I.cells.subscript t).reads = true := cells.ring.trans ring
      have slotEq : (I.cells.subscript t).slot v.head v.cap z.toNat = (v.head + z.toNat) % v.cap := by
        change (if (I.cells.subscript t).reads then slotOf (some v.head) (some v.cap) else slotOf none none) z.toNat = _
        rw [read]
        rfl
      simp [cap, hd, bound, slotEq]
      rfl
  refine ⟨short, below, ?_⟩
  intro z k hs
  obtain ⟨n, hn, low, high, _⟩ := slot_spec hs
  have inside := Nat.lt_of_lt_of_le high (short n hn)
  rw [Option.some.inj (hs.symm.trans (below z n hn low high))]
  exact ⟨inside, view_at view _ inside⟩

end Kernel.ChapterInput
