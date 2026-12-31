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

private theorem window_length_cell (cells : WindowCells I t s) :
    I.measureCell (.owned t) "len" = some .lenExact := by
  have all := rowOf_all (P := fun r => !L3.rowWindow r ||
    decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "len") = some .lenExact))
    (by decide +kernel) I.inv t
  have win : L3.rowWindow (rowOf I.inv t) = true := cells.window
  simp only [win, Bool.not_true, Bool.false_or, decide_eq_true_eq] at all
  exact all

theorem viewed {v : View} (cells : WindowCells I t s)
    (view : (WindowLayout.machine s.isRing).view a = some v)
    (valid : ∀ i ∈ [Layout.cap, Layout.head], (a.wordAt i).isSome = true) :
    Viewed I t a v := by
  obtain ⟨le, _, plain⟩ := view_wf view
  obtain ⟨hl, hc, _⟩ := machine_view view
  have short : ∀ n, I.measureNat (.owned t) "len" a = some n → n ≤ v.len := by
    intro n hn
    have cell := window_length_cell cells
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

private theorem read_all_slots (f : Nat → Option Owned) (n : Nat)
    (full : ∀ k, k < n → (f k).isSome = true) :
    ((List.range n).filterMap f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (full n (Nat.lt_succ_self n))
    rw [List.range_succ, List.filterMap_append, List.length_append,
      ih (fun k hk => full k (Nat.lt_succ_of_lt hk))]
    simp [hx]

/-- Invert the slot map only for an actual physical position. In particular
a zero-capacity window never needs a positive modulus. -/
private theorem occupied_iff {h j n c : Nat} (head : h < c) (pos : j < c) (bound : n ≤ c) :
    (∃ k, k < n ∧ (h + k) % c = j) ↔ (j + c - h) % c < n := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rwa [rot_inv head (Nat.lt_of_lt_of_le hk bound)]
  · intro inside
    refine ⟨_, inside, ?_⟩
    rw [mod_back head pos]
    split
    · rw [show h + (j - h) = j by omega, Nat.mod_eq_of_lt pos]
    · rw [show h + (j + c - h) = j + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt pos]

/-- The physical occupancy test of WIN-1 suffices for both counts in
the row reader. No equality between distinct elements is needed. -/
theorem viewCore_of_occupied {ss : List (Option Owned)} {n c h : Nat}
    (size : ss.length = c) (bound : n ≤ c) (head : h = 0 ∨ h < c)
    (filled : ∀ j, j < c → ((ss[j]?).join.isSome = true ↔ ∃ k, k < n ∧ (h + k) % c = j)) :
    ∃ v, viewCore n c h ss = some v ∧ v.len = n ∧ v.cap = c ∧ v.head = h := by
  have logical := read_all_slots (fun k => (ss[(h + k) % max c 1]?).join) n (by
    intro k hk
    have pos : 0 < c := by omega
    rw [show max c 1 = c by omega]
    exact (filled _ (Nat.mod_lt _ pos)).2 ⟨k, hk, rfl⟩)
  have physical : ((List.range c).filter fun j => (ss[j]?).join.isSome).length = n := by
    rcases Nat.eq_zero_or_pos c with zero | pos
    · rw [show n = 0 by omega, zero]
      rfl
    have hh : h < c := by omega
    refine Eq.trans ?_ (count_rot hh bound)
    apply congrArg List.length
    apply filter_congr_mem
    intro j mem
    have hj := List.mem_range.mp mem
    change (ss[j]?).join.isSome = decide ((j + c - h) % c < n)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, filled j hj, occupied_iff hh hj bound]
  unfold viewCore
  have ok : (decide (n ≤ c) && ss.length == c && (h == 0 || decide (h < c))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨⟨bound, size⟩, head⟩
  simp only [ok, logical, physical, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact ⟨_, rfl, logical, rfl, rfl⟩

/-- Recover the operation table's input from a fully typed storage.
A length observation alone does not supply the occupancy premise. -/
theorem typed_window_view (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) :
    (∃ v, (WindowLayout.machine s.isRing).view a = some v) ∧
    ∀ out, ∃ w, (WindowLayout.machine s.isRing).store a out = some w := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp cells.layout.element
  obtain ⟨parts, e, elem, _⟩ := element_spec (I := I) (t := t) he
  have agg : ∃ hp tag ps, a = .agg hp tag ps := by
    obtain ⟨id, ts, cs, fs, rfl⟩ := cells.named
    exact named_aggregate (I := I) typed (parts_no_handle (by rw [parts, Bool.or_true]))
  obtain ⟨hp, tag, ps, rfl⟩ := agg
  have fit : fitsF I.cells ((Owned.agg hp tag ps).size + 1) t (.agg hp tag ps) [] = true := typed
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true,
    ↓reduceIte, elem, cells.noKey, Bool.and_eq_true] at fit
  have header := fit.1.2.2
  simp only [nodeFits, elem, cells.noKey, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at header
  obtain ⟨shape, _, words⟩ := fit.2
  obtain ⟨l, c, d, hl, hc, hd, ⟨_, _, d0⟩, _, rfl⟩ := words_there (I := I) (heap := hp) (tag := tag) words
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sh, st, xs, after, eq⟩ :=
    letI := Ty.decEq
    window_form shape
  cases eq
  obtain ⟨⟨size, bound, _⟩, test⟩ := (letI := Ty.decEq; window_iff.1 shape)
  simp only [filledEnd, cells.plain, Bool.false_eq_true, ↓reduceIte] at bound test
  have desc := header.2
  simp only [headerFits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at desc
  have origin := desc.1.1.2
  have head : d.toNat = 0 ∨ d.toNat < c.toNat := by
    rcases origin with rfl | ⟨_, lt⟩ <;> omega
  have linear : (I.cells.subscript t).reads = false → d.toNat = 0 := by
    intro no
    rcases origin with rfl | ⟨yes, _⟩
    · rfl
    · rw [no] at yes
      cases yes
  have slot : ∀ k, k < l.toNat →
      (I.cells.subscript t).slot d.toNat c.toNat k = (d.toNat + k) % c.toNat := by
    intro k hk
    change (if (I.cells.subscript t).reads then slotOf (some d.toNat) (some c.toNat)
      else slotOf none none) k = _
    cases read : (I.cells.subscript t).reads with
    | true => rfl
    | false =>
      rw [linear read, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk bound)]
      rfl
  obtain ⟨v, core, _⟩ := viewCore_of_occupied ((length_toList xs).trans size) bound head (by
    intro j hj
    have check := test j hj
    let filled := (offsets 0 l.toNat).map ((I.cells.subscript t).slot d.toNat c.toNat)
    have member : j ∈ filled ↔ ∃ k, k < l.toNat ∧ (d.toNat + k) % c.toNat = j := by
      constructor
      · intro mem
        obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
        have lt := (mem_offsets.mp hk).2
        exact ⟨k, lt, (slot k lt).symm.trans eq⟩
      · rintro ⟨k, hk, rfl⟩
        exact List.mem_map.mpr ⟨k, mem_offsets.mpr ⟨Nat.zero_le _, hk⟩, slot k hk⟩
    rw [← member, ← List.contains_iff_mem, get?_toList]
    cases get : xs.get? j with
    | none => rw [get] at check; cases check
    | some x =>
      rw [get] at check
      cases x with
      | none =>
        change (!filled.contains j) = true at check
        simp only [Bool.not_eq_true'] at check
        have out : j ∉ filled := fun mem => by
          rw [List.contains_iff_mem.mpr mem] at check
          cases check
        simp [out]
      | some x =>
        change filled.contains j = true at check
        simp [List.contains_iff_mem.mp check])
  refine ⟨⟨v, ?_⟩, fun out => by
    cases s.isRing <;> exact ⟨_, rfl⟩⟩
  rw [view_split]
  refine bind_of (a := l.toNat) (Owned.wordAt_number hl)
    (bind_of (a := c.toNat) (Owned.wordAt_number hc)
      (bind_of (a := d.toNat) ?_ (bind_of (a := xs.toList) rfl core)))
  cases ring : s.isRing with
  | true => exact Owned.wordAt_number hd
  | false =>
    rw [linear (cells.ring.trans ring)]
    rfl

/-- The words of a typed window are the ones its type admits. -/
theorem typed_describes (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) :
    I.describes t a = true := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp cells.layout.element
  obtain ⟨parts, _, elem, _⟩ := element_spec (I := I) (t := t) he
  obtain ⟨id, ts, cs, fs, rfl⟩ := cells.named
  obtain ⟨hp, tag, ps, rfl⟩ := named_aggregate (I := I) typed (parts_no_handle (by rw [parts, Bool.or_true]))
  have fit := proper_of_typed typed
  unfold proper at fit
  simp only [elem] at fit
  have held := (Bool.and_eq_true_iff.1 fit).2
  split at held
  · rw [cells.noKey, Bool.false_and] at held
    cases held
  · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 held).1).2
  · cases held

/-- A complete typed window reads the physical length without clamping
it to a smaller value. The same descriptor witnesses its capacity bound. -/
theorem window_length_words (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) :
    ∃ n c, a.numberAt Layout.len = some n ∧ a.numberAt Layout.cap = some c ∧ n ≤ c ∧
      I.chapterSetting.measure (.owned t) "len" a = some (n : Int) := by
  have desc := typed_describes cells typed
  obtain ⟨⟨v, view⟩, _⟩ := typed_window_view cells typed
  obtain ⟨len, cap, _⟩ := machine_view view
  change a.numberAt Layout.len = some v.len at len
  refine ⟨v.len, v.cap, len, cap, (view_wf view).1, ?_⟩
  have cell := window_length_cell cells
  have member := List.mem_of_find?_eq_some
    (show (measuresOf I.inv t).find? (·.name == "len") = some .lenExact from cell)
  unfold describes at desc
  simp only [Bool.and_eq_true] at desc
  have admitted := List.all_eq_true.mp desc.1.2 _ member
  obtain ⟨k, word⟩ := Option.isSome_iff_exists.mp desc.1.1.1
  have eq : k = v.len := Option.some.inj ((Owned.wordAt_number word).symm.trans len)
  subst k
  change ((a.wordAt Layout.len).any fun n =>
    MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) n .lenExact == n) = true at admitted
  rw [word] at admitted
  change (MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) v.len .lenExact == v.len) = true at admitted
  have exactLen : I.measureNat (.owned t) "len" a = some v.len := by
    simp only [measureNat, cell]
    change (a.numberAt Layout.len).map (fun n =>
      MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) n .lenExact) = some v.len
    rw [len]
    exact congrArg some (eq_of_beq admitted)
  change (I.measureNat (.owned t) "len" a).map Int.ofNat = _
  rw [exactLen]
  rfl

private theorem window_capacity_cell (cells : WindowCells I t s) :
    I.measureCell (.owned t) "cap" = some .capConstant ∨ I.measureCell (.owned t) "cap" = some .capExact := by
  have all := rowOf_all (P := fun r => !L3.rowWindow r ||
    (decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "cap") = some .capConstant) ||
      decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "cap") = some .capExact)))
    (by decide +kernel) I.inv t
  have win : L3.rowWindow (rowOf I.inv t) = true := cells.window
  simp only [win, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at all
  exact all

/-- The measure `cap` of a typed window is its capacity word, which a constant capacity
fixes. -/
theorem window_capacity (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) {c : Nat}
    (cap : a.numberAt Layout.cap = some c) : I.chapterSetting.measure (.owned t) "cap" a = some (c : Int) := by
  have desc := typed_describes cells typed
  unfold describes at desc
  simp only [Bool.and_eq_true] at desc
  suffices read : I.measureNat (.owned t) "cap" a = some c by
    change (I.measureNat (.owned t) "cap" a).map Int.ofNat = _
    rw [read]
    rfl
  rcases window_capacity_cell cells with cell | cell
  · have member := List.mem_of_find?_eq_some
      (show (measuresOf I.inv t).find? (·.name == "cap") = some .capConstant from cell)
    have admitted := List.all_eq_true.mp desc.1.2 _ member
    change ((a.wordAt Layout.cap).any fun n => (constCapacityOf t).getD n == n) = true at admitted
    cases word : a.wordAt Layout.cap with
    | none => rw [word] at admitted; cases admitted
    | some n =>
      rw [word] at admitted
      have eq : n = c := Option.some.inj ((Owned.wordAt_number word).symm.trans cap)
      subst n
      simp only [measureNat, cell]
      change (constCapacityOf t).or ((a.numberAt Layout.cap).map fun n => (constCapacityOf t).getD n) = some c
      rw [cap]
      cases const : constCapacityOf t with
      | none => rfl
      | some k =>
        rw [const] at admitted
        have fixed : (k == c) = true := admitted
        exact congrArg some (beq_iff_eq.mp fixed)
  · simp only [measureNat, cell]
    change ((a.numberAt Layout.cap).map fun n => n) = some c
    rw [cap]
    rfl

/-- The elements a view lists are those the state finds at the offsets below the length
[TYPE-12, WIN-1]. -/
theorem window_elements (shape : shapeOf t = some s) (el : (I.element (.owned t)).isSome = true) :
    ElementsRead I.chapterSetting (.owned t) (viewElems Layouts.machine t) := by
  intro w typed
  have typed : I.typed w (.owned t) = true := typed
  have cells := window_cells shape el
  obtain ⟨⟨v, view⟩, _⟩ := typed_window_view cells typed
  have words := window_words cells typed
  have lookup := viewed cells view (fun i mem => words.valid i (List.mem_cons_of_mem _ mem))
  have elems : viewElems Layouts.machine t w = v.elems := by
    simp [viewElems, viewOf, Layouts.machine, shape, view]
  obtain ⟨n, _, len, _, _, measured⟩ := window_length_words cells typed
  have size : n = v.elems.length := Option.some.inj (len.symm.trans (machine_view view).1)
  subst n
  rw [elems]
  refine ⟨measured, fun i low => ?_⟩
  have number : I.measureNat (.owned t) "len" w = some v.elems.length := by
    obtain ⟨n, h, eq⟩ := Option.map_eq_some_iff.mp
      (show (I.measureNat (.owned t) "len" w).map Int.ofNat = some ((v.elems.length : Nat) : Int) from measured)
    rw [h]
    exact congrArg some (Int.ofNat.inj eq)
  have slot := lookup.below (i : Int) _ number (Int.natCast_nonneg i) (by simpa using low)
  have held := (lookup.entry _ _ slot).2
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp el
  have slot' : I.chapterSetting.slot (.owned t) w (i : Int) = some ((v.head + (i : Int).toNat) % v.cap) := slot
  have he' : I.chapterSetting.element (.owned t) = some e := he
  unfold StateSetting.elementAt
  simp only [ObservationStep.part, he', slot', Option.bind_some]
  unfold RelSetting.slotPath
  rw [cells.layout.slots]
  exact held

end Kernel.ChapterInput
