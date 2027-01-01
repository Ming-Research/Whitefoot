module

public import Whitefoot.ArgumentPaths
public import Whitefoot.OwnProofs.PresentSteps
public import Whitefoot.RegionReads
public import Whitefoot.StateProof.PlacesAgree

/-!
# Every part a state observes lies where chapter 9's path goes

A state observes the paths of a row by the setting's fields, elements and slots,
also a path that does not meet its bounds: an element past the length, a payload
of a variant the value does not hold, a range some of whose elements are gone.
This file says where each observed part lies (`seen_held`, `run_held`). It is
support at the storage a beginning of chapter 9's path ends at, or it lies at or
below what the whole path selects now (`WalkNow`). So a place that is apart from the second and does not cover
the first (`RowApartOn`, `RowRangesApartOn`) can be written (`LiesOn.away`).

The words of a layout are not in question here: `word_away` (`AwayMidRow.lean`)
has them.

A window is taken to fit its type only where a step goes through it (`AlongTo`), since
a value has holes while a statement runs, and a path is followed no further than a
place it stops at, as one written since.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace PlacesSeen

open Writes PlacesAgree RegionReads

variable {σ : StateSetting} {T : Type}

section Lies

variable (tc : TypeCells T) (val : Valuation) (st : Store)

/-- The place is where a beginning of the path ends, for a part that is
support, or lies at or below what the whole path selects now. -/
def LiesOn (x : Sel) (ts : List (StepR T)) (support : Bool) (z : Place) : Prop :=
  (support = true ∧ ∃ k, WalkNow tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one z)) ∨
    ∃ y, WalkNow tc val st false x ts y ∧ ∃ e ∈ y.places, e.covers z = true

/-- `LiesOn` of a path whose values hold the variants it is taken of, as far as
it goes. -/
def Lies (x : Sel) (ts : List (StepR T)) (support : Bool) (z : Place) : Prop :=
  (support = true ∧ ∃ k, HeldWalk tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one z)) ∨
    ∃ y, HeldWalk tc val st false x ts y ∧ ∃ e ∈ y.places, e.covers z = true

/-- The offset whose admission the lookup tests. A negative index never
selects a slot, so only a natural index identifies a frozen position. -/
def LookupPosition (r : StepR T) (i : Int) : Prop :=
  match r with
  | .index _ s => ∀ j : Nat, i = j → val s = j
  | .range _ l h => ∃ j : Nat, i = j ∧ val l ≤ j ∧ j < val h
  | .segment b s => tc.segmented b = true ∧ i = (val s : Int)
  | _ => False

/-- How a state came to observe the word `wd` of a window in the part `y`, `r` being
the step that is taken from the window. Where it is the length, an element or a
segment is looked up by it, or the step selects by it or is its measure. -/
def LengthRead (y : ObservedPart) (r : StepR T) (wd : Path) : Prop :=
  wd.head? = some Layout.len →
    (∃ i bit, y.lookup = some (i, bit) ∧ LookupPosition tc val r i) ∨
    lengthStep r = true ∨ ∃ k, r = .measure k ∧ wd = [k]

/-- The place is a word of the layout of a window the path passes: the value a
beginning of the path ends at, which the next step counts slots in or takes a
measure of. The word is outside the window's slots. -/
def WordOn (x : Sel) (ts : List (StepR T)) (y : ObservedPart) (z : Place) : Prop :=
  ∃ k c r a i rest, HeldWalk tc val st true x (ts.take k) (.one c) ∧
    ts[k]? = some r ∧ (r.baseTy?.isSome = true ∨ ∃ m, r = .measure m) ∧ ownedAt st c = some a ∧ i ≠ Layout.slots ∧
    LengthRead tc val y r (i :: rest) ∧ z = c.below (i :: rest)

/-- The part `y`, observed at the place `z`, lies on the path, or is a word of the
layout of a window the path passes. -/
def FoundOn (x : Sel) (ts : List (StepR T)) (y : ObservedPart) (z : Place) : Prop :=
  Lies tc val st x ts y.prefixOnly z ∨ y.descriptor = true ∧ WordOn tc val st x ts y z

/-- The path comes to a place of `stop` at or above `z`. -/
def Stopped (stop : Place → Prop) (x : Sel) (ts : List (StepR T)) (z : Place) : Prop :=
  ∃ k c, HeldWalk tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one c) ∧ stop c ∧ c.covers z = true

/-- The part `y` is found on the path (`FoundOn`), or at or below a place of `stop` the
path comes to. -/
def FoundTo (stop : Place → Prop) (x : Sel) (ts : List (StepR T)) (y : ObservedPart) (z : Place) : Prop :=
  FoundOn tc val st x ts y z ∨ Stopped tc val st stop x ts z

/-- `P` holds of each place the path comes to and of the step it takes there. The path is
followed in each of the slots it goes on in, and as far as the values hold the variants
it is taken of, and no further than a place of `stop`. -/
def AlongTo (stop : Place → Prop) (P : Place → StepR T → Prop) : Sel → List (StepR T) → Prop
  | _, [] => True
  | x, r :: ts => (∃ c, x = .one c ∧ stop c) ∨ ((∀ c, x = .one c → P c r) ∧
      (tagHeld st x r → ∀ y, StepNow tc val st (!ts.isEmpty) x r y → AlongTo stop P y ts))

end Lies

section Walk

variable {tc : TypeCells T} {val : Valuation} {st : Store} {Fit : T → Owned → Prop} {stop : Place → Prop}
  {idx : String → Option Int}

theorem _root_.Kernel.StandsFrom.cons [DecidableEq T] {x x' y : Sel} {s : StepR T} {ts : List (StepR T)}
    (bound : x.stepBound tc val st s = true)
    (shaped : x.stepShaped tc val st s = true) (hx : selStep tc val st x s = some x')
    (h : StandsFrom tc val st x' ts y) : StandsFrom tc val st x (s :: ts) y := by
  refine ⟨?_, ?_⟩
  · simp only [stepsHeld, bound, shaped, hx, Bool.true_and]
    exact h.1
  · rw [walk_cons, hx]
    exact h.2

theorem Lies.on {x : Sel} {ts : List (StepR T)} {support : Bool} {z : Place} (h : Lies tc val st x ts support z) :
    LiesOn tc val st x ts support z :=
  h.imp (fun ⟨hs, k, h⟩ => ⟨hs, k, h.now⟩) fun ⟨y, h, e, he, hc⟩ => ⟨y, h.now, e, he, hc⟩

theorem cut_flag {α : Type} (ts : List α) (k : Nat) :
    (!(ts.drop k).isEmpty || !(ts.take k).isEmpty) = !ts.isEmpty := by
  cases ts with
  | nil => cases k <;> rfl
  | cons a ts =>
    cases k with
    | zero => rfl
    | succ k => exact Bool.or_true _

theorem join_flag {α : Type} (rs ts : List α) : (!ts.isEmpty || !rs.isEmpty) = !(rs ++ ts).isEmpty := by
  cases rs with
  | nil => exact Bool.or_false _
  | cons a rs => exact Bool.or_true _

theorem held_cons {x x' y : Sel} {s : StepR T} {ss : List (StepR T)} {more more' : Bool} (variant : tagHeld st x s)
    (hx : StepNow tc val st more' x s x') (flag : (more || !ss.isEmpty) = more') (h : HeldWalk tc val st more x' ss y) :
    HeldWalk tc val st more x (s :: ss) y :=
  ⟨variant, x', by rw [flag]; exact hx, h⟩

theorem Lies.cons {x x' : Sel} {s : StepR T} {ts : List (StepR T)} {support : Bool} {z : Place}
    (variant : tagHeld st x s) (hx : StepNow tc val st (!ts.isEmpty) x s x') (h : Lies tc val st x' ts support z) :
    Lies tc val st x (s :: ts) support z := by
  rcases h with ⟨hs, k, h⟩ | ⟨y, h, e, he, hc⟩
  · exact Or.inl ⟨hs, k + 1, held_cons variant hx (cut_flag ts k) h⟩
  · exact Or.inr ⟨y, held_cons variant hx (Bool.false_or _) h, e, he, hc⟩

theorem FoundOn.cons {x x' : Sel} {s : StepR T} {ts : List (StepR T)} {y : ObservedPart} {z : Place}
    (variant : tagHeld st x s) (hx : StepNow tc val st (!ts.isEmpty) x s x') (h : FoundOn tc val st x' ts y z) :
    FoundOn tc val st x (s :: ts) y z := by
  rcases h with h | ⟨word, k, c, r, a, i, rest, hc, hr, hw, ha, hi, read, e⟩
  · exact Or.inl (h.cons variant hx)
  · refine Or.inr ⟨word, k + 1, c, r, a, i, rest, held_cons variant hx ?_ hc, hr, hw, ha, hi, read, e⟩
    cases ts with
    | nil => cases hr
    | cons => exact Bool.true_or _

theorem FoundTo.cons {x x' : Sel} {s : StepR T} {ts : List (StepR T)} {y : ObservedPart}
    {z : Place} (variant : tagHeld st x s) (hx : StepNow tc val st (!ts.isEmpty) x s x')
    (h : FoundTo tc val st stop x' ts y z) : FoundTo tc val st stop x (s :: ts) y z := by
  rcases h with h | ⟨k, c, hc, at_, cov⟩
  · exact Or.inl (h.cons variant hx)
  · exact Or.inr ⟨k + 1, c, held_cons variant hx (cut_flag ts k) hc, at_, cov⟩

theorem FoundTo.walk {ts : List (StepR T)} {y : ObservedPart} {z : Place} {x' : Sel} :
    ∀ {rs : List (StepR T)} {x : Sel}, HeldWalk tc val st (!ts.isEmpty) x rs x' →
      FoundTo tc val st stop x' ts y z → FoundTo tc val st stop x (rs ++ ts) y z
  | [], x, h, found => by
    have e : x' = x := h
    rw [← e]
    exact found
  | r :: rs, x, ⟨variant, u, hu, h⟩, found => by
    rw [join_flag] at hu
    exact (FoundTo.walk h found).cons variant hu

/-- A step that looks an element or a segment up reads the length for that alone. -/
theorem looked_up {t : σ.Ty} (words : WordsBesideSlots σ t) {a : Owned} {wd : Path} {q : LayoutQuery}
    (hwd : wd ∈ layoutPaths σ t a q) {x : ObservedPart} (hl : x.lookup = lookupOf σ t a q wd)
    (r : StepR T) {z : Int} (query : q = .slot z ∨ q = .segment z)
    (pos : LookupPosition tc val r z) : LengthRead tc val x r wd := by
  intro head
  obtain ⟨i, rest, rfl, _, read⟩ := words a q wd hwd
  rcases read (Option.some.inj head) with h | ⟨sel, h⟩ | ⟨m, h, _⟩
  · obtain ⟨⟨j, bit⟩, eq⟩ := Option.isSome_iff_exists.mp h
    have same : z = j := by
      rcases query with rfl | rfl <;> simp only [lookupOf] at eq <;> split at eq <;> cases eq <;> rfl
    exact Or.inl ⟨j, bit, hl.trans eq, same ▸ pos⟩
  · rcases query with rfl | rfl <;> cases h
  · rcases query with rfl | rfl <;> cases h

/-- A word of the layout of the value the path starts from. -/
theorem word_here {t : σ.Ty} (words : WordsBesideSlots σ t) {p : Place} {a : Owned} (ha : ownedAt st p = some a)
    {s : StepR T} {ts : List (StepR T)} (hs : s.baseTy?.isSome = true ∨ ∃ m, s = .measure m) {base wd : Path}
    {q : LayoutQuery} (hwd : wd ∈ layoutPaths σ t a q) {x : ObservedPart} (hd : x.descriptor = true)
    (read : LengthRead tc val x s wd) (hx : x.path = base ++ wd) :
    ∃ r, x.path = base ++ r ∧ FoundTo tc val st stop (.one p) (s :: ts) x (p.below r) := by
  obtain ⟨i, rest, rfl, hi, _⟩ := words a q wd hwd
  exact ⟨_, hx, Or.inl (Or.inr ⟨hd, 0, p, s, a, i, rest, rfl, rfl, hs, ha, hi, read, rfl⟩)⟩

/-- A mark at the value the path starts from. -/
theorem Lies.here (p : Place) (ts : List (StepR T)) : Lies tc val st (.one p) ts true p :=
  Or.inl ⟨rfl, 0, rfl⟩

/-- One step that selects the elements below which the place lies. -/
theorem Lies.last {x y : Sel} {s : StepR T} {support : Bool} {z e : Place} (variant : tagHeld st x s)
    (hx : StepNow tc val st false x s y) (he : e ∈ y.places) (hc : e.covers z = true) :
    Lies tc val st x [s] support z :=
  Or.inr ⟨y, held_cons variant hx rfl rfl, e, he, hc⟩

theorem untyped {x y : ObservedPart} (e : x = y) (h : y.typed = false) : ¬ x.typed = true := by
  rw [e, h]
  exact Bool.false_ne_true

theorem below_nil (p : Place) : p.below [] = p := by
  unfold Place.below
  rw [List.append_nil]

theorem mem_offsets {j lo hi : Nat} : j ∈ offsets lo hi ↔ lo ≤ j ∧ j < hi := by
  rw [offsets_range, List.mem_range'_1]
  omega

theorem slot_at {b : T} {t u : σ.Ty} (alike : WindowAlike σ tc Fit b t u) (k : Nat) :
    σ.toRelSetting.slotPath t k = Layout.slotPath k := by
  unfold RelSetting.slotPath
  rw [alike.sequence]
  rfl

/-- The descriptor of a value that fits is its words. -/
theorem described {p : Place} {a : Owned} {n h c : Nat} (ha : ownedAt st p = some a)
    (wn : wordIn a Layout.len = some n) (wh : wordIn a Layout.head = some h) (wc : wordIn a Layout.cap = some c) :
    descriptor st p = some (n, h, c) := by
  unfold descriptor
  rw [wordAt_eq ha, wordAt_eq ha, wordAt_eq ha, wn, wh, wc]

theorem shaped_of {p : Place} {b : T} {n h c : Nat} (plain : tc.segmented b = false)
    (hd : descriptor st p = some (n, h, c)) (le : n ≤ c) : (Sel.one p).lenShaped tc st b = true := by
  show (!tc.segmented b && (descriptor st p).any fun (n, _, c) => decide (n ≤ c)) = true
  rw [plain, hd]
  exact decide_eq_true le

theorem length_of {p : Place} {a : Owned} {n : Nat} (ha : ownedAt st p = some a) (wn : wordIn a Layout.len = some n) :
    (Sel.one p).len? st = some n := by
  show wordAt st p Layout.len = some n
  rw [wordAt_eq ha, wn]

/-- What a subscript observes: a word of the layout, a mark at the value, or what
lies at or below the slot of the offset. -/
theorem index_parts {t u : σ.Ty} (he : σ.element t = some u) {a : Owned} {z : Int} {o : ObservationPath} {base : Path}
    {x : ObservedPart} (hx : x ∈ observePath σ idx (.index z :: o) base t (some a) false) :
    (x.descriptor = true ∧ ∃ wd, wd ∈ layoutPaths σ t a (.slot z) ∧ x.lookup = lookupOf σ t a (.slot z) wd ∧
        x.path = base ++ wd) ∨
      (x.prefixOnly = true ∧ x.path = base) ∨
      ∃ k, σ.slot t a z = some k ∧ x ∈ observePath σ idx o (base ++ σ.toRelSetting.slotPath t k) u
        (a.at? (σ.toRelSetting.slotPath t k)) false := by
  rw [observe_index idx z o base t u a he] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨rfl, p, hp, rfl, rfl⟩
  · refine Or.inr ?_
    cases hk : σ.slot t a z with
    | none =>
      rw [hk, List.mem_singleton] at hx
      rw [hx]
      exact Or.inl ⟨rfl, rfl⟩
    | some k =>
      rw [hk] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨k, rfl, hx⟩

/-- What a selector of slots observes, in the same way. -/
theorem group_parts {t u : σ.Ty} (he : σ.element t = some u) {a : Owned} {sel : SRowSelection}
    (hs : ∀ lo hi, sel ≠ .interval lo hi) {picks : List (RunPick (Option Int))} {o : ObservationPath} {base : Path}
    {x : ObservedPart} (hx : x ∈ observePath σ idx (.group sel picks :: o) base t (some a) false)
    (ht : x.typed = true) :
    (x.descriptor = true ∧ ∃ wd, wd ∈ layoutPaths σ t a (.group idx sel) ∧
        x.lookup = lookupOf σ t a (.group idx sel) wd ∧ x.path = base ++ wd) ∨
      (x.prefixOnly = true ∧ x.path = base) ∨ ∃ ks out, σ.rowSlots t a sel idx = some ks ∧
      pickRun picks ks = some out ∧ ∃ k ∈ out.1, x ∈ observePath σ idx o (base ++ σ.toRelSetting.slotPath t k) u
        (a.at? (σ.toRelSetting.slotPath t k)) false := by
  rw [observe_group idx sel picks o base t a hs] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [layoutWords_list] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨rfl, p, hp, rfl, rfl⟩
  · refine Or.inr ?_
    cases hk : (σ.rowSlots t a sel idx).bind (pickRun picks) with
    | none =>
      rw [hk] at hx
      exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
    | some out =>
      obtain ⟨ks, hks, picked⟩ := Option.bind_eq_some_iff.1 hk
      rw [hk] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨k, hk', hx⟩ := List.mem_flatMap.1 hx
        rw [stored_whole idx o base t u a k he] at hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨ks, out, hks, picked, k, hk', hx⟩

theorem page_counted {B n z : Nat} (hB : 0 < B) (h : z * B < n) : z < pageCount B n := by
  unfold pageCount
  show z + 1 ≤ _
  refine (Nat.le_div_iff_mul_le hB).2 ?_
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### A selection of a run of elements -/

/-- A part of an observation that starts at a value, taken by its path `q` from there:
a mark at the value, or a word of its layout that the step `r` reads. -/
def Beside (tc : TypeCells T) (val : Valuation) (x : ObservedPart) (r : StepR T) (q : Path) : Prop :=
  x.prefixOnly = true ∧ q = [] ∨
    x.descriptor = true ∧ ∃ i rest, q = i :: rest ∧ i ≠ Layout.slots ∧ LengthRead tc val x r q

theorem Beside.found {x : ObservedPart} {r : StepR T} {q : Path} (h : Beside tc val x r q) {p : Place} {a : Owned}
    (ha : ownedAt st p = some a) (typed : r.baseTy?.isSome = true) (ts : List (StepR T)) :
    FoundTo tc val st stop (.one p) (r :: ts) x (p.below q) := by
  rcases h with ⟨mark, rfl⟩ | ⟨word, i, rest, rfl, hi, read⟩
  · refine Or.inl (Or.inl ?_)
    rw [mark, below_nil]
    exact Lies.here p _
  · exact Or.inl (Or.inr ⟨word, 0, p, r, a, i, rest, rfl, rfl, Or.inl typed, ha, hi, read, rfl⟩)

theorem beside_word {t : σ.Ty} (words : WordsBesideSlots σ t) {a : Owned} {wd : Path} {q : LayoutQuery}
    (hwd : wd ∈ layoutPaths σ t a q) {x : ObservedPart} (hd : x.descriptor = true) {r : StepR T}
    (read : LengthRead tc val x r wd) : Beside tc val x r wd := by
  obtain ⟨i, rest, rfl, hi, _⟩ := words a q wd hwd
  exact Or.inr ⟨hd, i, rest, rfl, hi, read⟩

/-- A part's words are read by every part of the window alike. -/
theorem Beside.part {x : ObservedPart} {b c : T} {w w' : WinPart} {q : Path} (h : Beside tc val x (.part b w') q) :
    Beside tc val x (.part c w) q :=
  h.imp id fun ⟨hd, i, rest, e, hi, _⟩ => ⟨hd, i, rest, e, hi, fun _ => Or.inr (Or.inl rfl)⟩

theorem range_at (lo n i : Nat) : (List.range' lo n)[i]? = if i < n then some (lo + i) else none := by
  by_cases h : i < n
  · rw [ite_eq_left h, List.getElem?_eq_getElem (by rw [List.length_range']; exact h), List.getElem_range',
      Nat.one_mul]
  · rw [ite_eq_right h]
    exact List.getElem?_eq_none (by rw [List.length_range']; omega)

/-- The elements at the slots of a list of offsets, by the slots. -/
theorem places_at (p : Place) (f : Nat → Nat) (offs : List Nat) (i : Nat) :
    (offs.map fun j => p.below (Layout.slotPath (f j)))[i]? =
      (offs.map f)[i]?.bind fun k => some (p.below (Layout.slotPath k)) := by
  rw [List.getElem?_map, List.getElem?_map]
  cases offs[i]? <;> rfl

/-- The last step of a path selects what it selects where it stands alone. -/
theorem alone_part {x y : Sel} {b : T} {w : WinPart} :
    StepNow tc val st false x (.part b w) y ↔ formationStep tc val st x (.part b w) = some y := by
  show (if (false && w.oneSlot) = true then
      ∃ z, formationStep tc val st x (.part b w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
    else formationStep tc val st x (.part b w) = some y) ↔ _
  rw [Bool.false_and, ite_eq_right Bool.false_ne_true]

/-- Each slot of a part is among those a call reaches by it. -/
theorem part_reached {p e : Place} {b : T} {w : WinPart} {y : Sel}
    (h : formationStep tc val st (.one p) (.part b w) = some y) (he : e ∈ y.places) :
    ∃ z, formationStep tc val st (.one p) (.part b w.duringCall) = some z ∧ e ∈ z.places := by
  unfold formationStep at h
  split at h
  · rename_i ok
    cases hd : descriptor st p with
    | none => simp [selStep, hd] at h
    | some d =>
      obtain ⟨n, d, c⟩ := d
      have ok : (Sel.one p).lenShaped tc st b = true := (Bool.and_eq_true_iff.1 ok).2
      have h' : (some (n, d, c)).map (fun (n, h, c) =>
          Sel.elems p.run (slotPlaces (tc.subscript b) p h c (partOffsets w n c))) = some y := by
        rw [← hd]
        exact h
      have h' := Option.some.inj h'
      rw [← h'] at he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show e ∈ slotPlaces (tc.subscript b) p d c (partOffsets w n c) from he)
      refine ⟨.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w.duringCall n c)), ?_,
        List.mem_map.2 ⟨j, ?_, rfl⟩⟩
      · unfold formationStep
        have bound : (Sel.one p).stepBound tc val st (.part b w.duringCall) = true := rfl
        have shaped : (Sel.one p).stepShaped tc val st (.part b w.duringCall) = true := ok
        rw [bound, shaped]
        show (descriptor st p).map (fun (n, h, c) =>
          Sel.elems p.run (slotPlaces (tc.subscript b) p h c (partOffsets w.duringCall n c))) = _
        rw [hd]
        rfl
      · cases w with
        | next =>
          have hj : j ∈ (if n < c then [n] else []) := hj
          show j ∈ offsets n c
          split at hj
          · rename_i lt
            rw [List.mem_singleton.1 hj]
            exact mem_offsets.2 ⟨Nat.le_refl _, lt⟩
          · cases hj
        | last =>
          have hj : j ∈ (if 0 < n then [n - 1] else []) := hj
          show j ∈ offsets 0 n
          split at hj
          · rename_i pos
            rw [List.mem_singleton.1 hj]
            exact mem_offsets.2 ⟨Nat.zero_le _, by omega⟩
          · cases hj
        | filled => exact hj
        | free => exact hj
  · cases h

/-- The elements a path selects of a run, by the positions a state has for them: the
element at each place of the list is the one of the state's position there. -/
def Tracks (ks : List Nat) (es : List Place) (P : Nat → Option Place) : Prop := ∀ i : Nat, es[i]? = ks[i]?.bind P

/-- A part a state observes of a selection of slots is a mark or a word of the layout
of the value, or a part of one of the elements the picks leave of those chapter 9's
step selects. -/
theorem group_found {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r)
    {p : Place} {base : Path} {a : Owned} (ha : ownedAt st p = some a) (fit : ∀ b, r.baseTy? = some b → Fit b a)
    {picks : List (RunPick (Option Int))} {o : ObservationPath} {x : ObservedPart}
    (hx : x ∈ observePath σ idx (.group sel picks :: o) base t (some a) false) (ht : x.typed = true) :
    (∃ q, x.path = base ++ q ∧ Beside tc val x r q) ∨
      ∃ (ks : List Nat) (es : List Place) (P : Nat → Option Place) (out : List Nat × Option Nat) (k : Nat) (q : Path),
        pickRun picks ks = some out ∧ StepNow tc val st false (.one p) r (.elems p.run es) ∧ Tracks ks es P ∧
        k ∈ out.1 ∧ P k = some (p.below q) ∧ x ∈ observePath σ idx o (base ++ q) u (ownedAt st (p.below q)) false := by
  have mark : ∀ {y : ObservedPart}, x = y → y.prefixOnly = true → y.path = base →
      ∃ q, x.path = base ++ q ∧ Beside tc val x r q := by
    intro y e hs hp
    rw [e]
    exact ⟨[], by rw [hp, List.append_nil], Or.inl ⟨hs, rfl⟩⟩
  have slots : ∀ {b : T} {d c : Nat} {offs : List Nat} {out : List Nat × Option Nat} {k : Nat},
      WindowAlike σ tc Fit b t u →
      pickRun picks (offs.map ((tc.subscript b).slot d c)) = some out → k ∈ out.1 →
      StepNow tc val st false (.one p) r (.elems p.run (slotPlaces (tc.subscript b) p d c offs)) →
      x ∈ observePath σ idx o (base ++ σ.toRelSetting.slotPath t k) u (a.at? (σ.toRelSetting.slotPath t k)) false →
      ∃ (ks : List Nat) (es : List Place) (P : Nat → Option Place) (out : List Nat × Option Nat) (k : Nat) (q : Path),
        pickRun picks ks = some out ∧ StepNow tc val st false (.one p) r (.elems p.run es) ∧ Tracks ks es P ∧
        k ∈ out.1 ∧ P k = some (p.below q) ∧
        x ∈ observePath σ idx o (base ++ q) u (ownedAt st (p.below q)) false := by
    intro b d c offs out k alike picked hk step hx
    rw [slot_at alike] at hx
    refine ⟨_, _, fun k => some (p.below (Layout.slotPath k)), out, k, Layout.slotPath k, picked, step,
      places_at p ((tc.subscript b).slot d c) offs, hk, rfl, ?_⟩
    rw [owned_below ha]
    exact hx
  cases seen with
  | @interval lo hi b l h plain hl hh he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
    have hdesc := described ha wn wh wc
    rw [observe_interval, interval_offsets (idx := idx) (val := val)
      (pos := fun x s => idx x = some ((val s : Nat) : Int)) (fun _ _ e => e) hl hh, Option.bind_some] at hx
    cases hpick : pickRun picks (List.range' (val l) (val h - val l)) with
    | none =>
      rw [hpick] at hx
      exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
    | some out =>
      rw [hpick] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · exact Or.inl (mark hx rfl rfl)
      · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        have inside := List.mem_range'_1.1 (pickRun_mem (n := out.2) hpick j hj)
        rcases index_parts he.element hx with ⟨hd, wd, hq, hl, hp⟩ | ⟨hs, hp⟩ | ⟨k, hk, hx'⟩
        · exact Or.inl ⟨wd, hp, beside_word he.layout hq hd
            (looked_up he.layout hq hl (.range b l h) (z := (j : Int)) (.inl rfl) ⟨j, rfl, inside.1, by omega⟩)⟩
        · exact Or.inl (mark rfl hs hp)
        · obtain ⟨i, hi', below, rfl⟩ := he.slot plain a n d c fit wn wh wc _ _ hk
          have e : i = j := by
            have h' : (j : Int) = (i : Int) := hi'
            omega
          subst e
          rw [slot_at he.toWindowAlike] at hx'
          have cut : StepNow tc val st false (.one p) (.range b l h)
              (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets (val l) (min (val h) n)))) := by
            show (Sel.one p).rangeBelow tc st b (val l) (val h) = _
            simp only [Sel.rangeBelow, hdesc, Option.bind_some, plain, le plain, Bool.not_false, Bool.true_and,
              decide_true, ↓reduceIte]
          refine Or.inr ⟨_, _, fun j => if j < n then
              some (p.below (Layout.slotPath ((tc.subscript b).slot d c j))) else none, out, i,
            Layout.slotPath ((tc.subscript b).slot d c i), hpick, cut, fun m => ?_, hj, ite_eq_left below, ?_⟩
          · show ((offsets (val l) (min (val h) n)).map
              fun j => p.below (Layout.slotPath ((tc.subscript b).slot d c j)))[m]? = _
            rw [List.getElem?_map, offsets_range, range_at, range_at]
            by_cases first : m < min (val h) n - val l
            · have second : m < val h - val l := by omega
              have inN : val l + m < n := by omega
              rw [ite_eq_left first, ite_eq_left second]
              exact (ite_eq_left inN).symm
            · rw [ite_eq_right first]
              by_cases second : m < val h - val l
              · have outN : ¬ val l + m < n := by omega
                rw [ite_eq_left second]
                exact (ite_eq_right outN).symm
              · simp only [ite_eq_right second, Option.map_none, Option.bind_none]
          · rw [owned_below ha]
            exact hx'
  | @page y b s plain hy he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
    have hdesc := described ha wn wh wc
    rcases group_parts he.element (fun _ _ e => by cases e) hx ht with
      ⟨hd, wd, hq, hl, hp⟩ | ⟨hs, hp⟩ | ⟨ks, out, hks, picked, k, hk, hx⟩
    · exact Or.inl ⟨wd, hp, beside_word he.layout hq hd (fun _ => Or.inr (Or.inl rfl))⟩
    · exact Or.inl (mark rfl hs hp)
    · obtain ⟨size, rfl⟩ := he.page plain a n d c fit wn wh wc y idx (val s) ks hy hks
      obtain ⟨j, hj, _⟩ := List.mem_map.1 (pickRun_mem (n := out.2) picked k hk)
      have inside := mem_offsets.1 hj
      have bound : (Sel.one p).stepBound tc val st (.page b s) = true := by
        show (decide (0 < tc.pageSize b) &&
          (wordAt st p Layout.len).any fun n => decide (val s < pageCount (tc.pageSize b) n)) = true
        rw [wordAt_eq ha, wn, decide_eq_true size]
        exact decide_eq_true (page_counted size (by omega))
      have shaped : (Sel.one p).stepShaped tc val st (.page b s) = true := by
        show ((Sel.one p).lenShaped tc st b && decide (0 < tc.pageSize b)) = true
        rw [shaped_of plain hdesc (le plain), decide_eq_true size]
        rfl
      have sel : selStep tc val st (.one p) (.page b s) = some (.elems p.run (slotPlaces (tc.subscript b) p d c
          (offsets (val s * tc.pageSize b) (min ((val s + 1) * tc.pageSize b) n)))) := by
        simp only [selStep, hdesc, Option.map_some]
      exact Or.inr (slots he.toWindowAlike picked hk (formed_of bound shaped sel) hx)
  | @segment y b s runs hy he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, _⟩ := he.words a fit
    have hdesc := described ha wn wh wc
    have got := held_of_owned ha
    rcases group_parts he.element (fun _ _ e => by cases e) hx ht with
      ⟨hd, wd, hq, hl, hp⟩ | ⟨hs, hp⟩ | ⟨ks, out, hks, picked, k, hk, hx⟩
    · refine Or.inl ⟨wd, hp, beside_word he.layout hq hd ?_⟩
      have query : LayoutQuery.group idx (.segment y) = .segment ((val s : Nat) : Int) := by
        simp only [LayoutQuery.group, hy]
      rw [query] at hq hl
      exact looked_up he.layout hq hl (.segment b s) (z := (val s : Int)) (.inr rfl) ⟨runs, rfl⟩
    · exact Or.inl (mark rfl hs hp)
    · have mem := pickRun_mem (n := out.2) picked k hk
      rcases he.segment runs a n d c fit wn wh wc y idx (val s) ks hy hks with
        ⟨_, none_⟩ | ⟨below, lo, hi, ext, ord, top, rfl⟩
      · rw [none_] at mem
        cases mem
      · have bound : (Sel.one p).stepBound tc val st (.segment b s) = true := by
          show ((Sel.one p).len? st).any (fun n => decide (val s < n)) = true
          rw [length_of ha wn]
          exact decide_eq_true below
        have shaped : (Sel.one p).stepShaped tc val st (.segment b s) = true := by
          simp only [Sel.stepShaped, got, hdesc, runs, ext, Option.any_some, Bool.true_and]
          exact decide_eq_true ⟨ord, top⟩
        have sel : selStep tc val st (.one p) (.segment b s) =
            some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets lo hi))) := by
          simp only [selStep, got, hdesc, ext, Option.map_some]
        exact Or.inr (slots he.toWindowAlike picked hk (formed_of bound shaped sel) hx)
  | @window b w plain he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
    have hdesc := described ha wn wh wc
    rcases group_parts he.element (fun _ _ e => by cases e) hx ht with
      ⟨hd, wd, hq, hl, hp⟩ | ⟨hs, hp⟩ | ⟨ks, out, hks, picked, k, hk, hx⟩
    · exact Or.inl ⟨wd, hp, beside_word he.layout hq hd (fun _ => Or.inr (Or.inl rfl))⟩
    · exact Or.inl (mark rfl hs hp)
    · cases he.window plain a n d c fit wn wh wc w idx ks hks
      have shaped : (Sel.one p).stepShaped tc val st (.part b w) = true := shaped_of plain hdesc (le plain)
      have sel : selStep tc val st (.one p) (.part b w) =
          some (.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w n c))) := by
        simp only [selStep, hdesc, Option.map_some]
      exact Or.inr (slots he picked hk (alone_part.2 (formed_of rfl shaped sel)) hx)

/-- The ranges a path takes of a run leave the elements the state's picks leave. -/
theorem narrowed {picks rest : List (RunPick (Option Int))} {rs : List (StepR T)} (n : Narrows val picks rs rest)
    {b : RunBase} (keyed : b.keyed = false) {P : Nat → Option Place} {out : List Nat × Option Nat} :
    ∀ {ks : List Nat} {es : List Place}, pickRun picks ks = some out → Tracks ks es P →
      ∃ ks' es', pickRun rest ks' = some out ∧ Tracks ks' es' P ∧
        (∀ more, HeldWalk tc val st more (.elems b es) rs (.elems b es')) ∧
        ∀ (P : Place → StepR T → Prop) (ts : List (StepR T)), AlongTo tc val st stop P (.elems b es) (rs ++ ts) →
          AlongTo tc val st stop P (.elems b es') ts := by
  induction n with
  | nil picks => exact fun {ks es} h track => ⟨ks, es, h, track, fun _ => rfl, fun _ _ along => along⟩
  | @within lo hi c l h picks rest rs hl hh _ ih =>
    intro ks es picked track
    subst hl
    subst hh
    have t1 : ((val l : Nat) : Int).toNat = val l := by omega
    have t2 : (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat = val h - val l := by omega
    have picked : (if 0 ≤ ((val l : Nat) : Int) ∧ 0 ≤ ((val h : Nat) : Int) then
        pickRun picks ((ks.drop ((val l : Nat) : Int).toNat).take (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat)
      else none) = some out := picked
    have pos : 0 ≤ ((val l : Nat) : Int) ∧ 0 ≤ ((val h : Nat) : Int) := ⟨by omega, by omega⟩
    rw [ite_eq_left pos, t1, t2] at picked
    have track' : Tracks ((ks.drop (val l)).take (val h - val l)) ((es.drop (val l)).take (val h - val l)) P := by
      intro i
      rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
      by_cases inside : i < val h - val l
      · simp only [ite_eq_left inside]
        exact track _
      · simp only [ite_eq_right inside, Option.bind_none]
    obtain ⟨ks', es', left, kept, walk, next⟩ := ih picked track'
    have step : ∀ more, StepNow tc val st more (.elems b es) (.range c l h)
        (.elems b ((es.drop (val l)).take (val h - val l))) := by
      intro more
      show (if b.keyed = true then none else some (Sel.elems b ((es.drop (val l)).take (val h - val l)))) = some _
      rw [keyed]
      rfl
    refine ⟨ks', es', left, kept, fun more => ⟨trivial, _, step _, walk more⟩, fun P ts along => ?_⟩
    rcases along with ⟨c, e, _⟩ | along
    · cases e
    · exact next P ts (along.2 trivial _ (step _))

/-- An element the picks leave is one of the elements the path selects. -/
theorem tracked {ks : List Nat} {es : List Place} {P : Nat → Option Place} (track : Tracks ks es P) {k : Nat}
    {e : Place}
    (hk : k ∈ ks) (at_ : P k = some e) : e ∈ es := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
  refine List.mem_of_getElem? (i := i) ?_
  rw [track i, hi, Option.bind_some, at_]

/-- The one element a last subscript picks of a run is the one chapter 9's subscript
selects. -/
theorem pick_one {ks : List Nat} {es : List Place} {P : Nat → Option Place} (track : Tracks ks es P) {z : Int}
    {out : List Nat × Option Nat} {k : Nat} {e : Place} (picked : pickRun [.at (some z)] ks = some out) (hk : k ∈ out.1)
    (at_ : P k = some e) {s : Sym} (named : ∀ j : Nat, z = j → val s = j) : es[val s]? = some e := by
  have picked : some ((if 0 ≤ z then ks[z.toNat]?.toList else []), (none : Option Nat)) = some out := picked
  rw [← Option.some.inj picked] at hk
  have hk : k ∈ (if 0 ≤ z then ks[z.toNat]?.toList else []) := hk
  split at hk
  · rename_i pos
    rw [named z.toNat (Int.toNat_of_nonneg pos).symm, track _, Option.mem_toList.1 hk, Option.bind_some, at_]
  · cases hk

theorem step_element {b : RunBase} {es : List Place} {c : T} {s : Sym} {e : Place} {more : Bool}
    (at_ : es[val s]? = some e) : StepNow tc val st more (.elems b es) (.index c s) (.one e) := by
  have bound : (Sel.elems b es).stepBound tc val st (.index c s) = true :=
    decide_eq_true (List.getElem?_eq_some_iff.1 at_).1
  have sel : selStep tc val st (.elems b es) (.index c s) = some (.one e) := by
    show es[val s]?.map Sel.one = _
    rw [at_]
    rfl
  exact formed_of bound rfl sel

theorem group_base {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r) :
    r.baseTy?.isSome = true ∧ ∀ p, tagHeld st (.one p) r := by
  cases seen <;> exact ⟨rfl, fun _ => trivial⟩

/-- Each part a state observes of the value at `p` is where chapter 9's path from `p`
goes, or a word of a window the path passes, or below a place the path stops at
(`FoundTo`). -/
theorem seen_found {Keeps : Place → StepR T → Prop}
    (has : ∀ c r b a, Keeps c r → r.baseTy? = some b → ownedAt st c = some a → Fit b a)
    {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : Seen σ tc Fit idx val t o ts) :
    ∀ {p : Place} {base : Path}, AlongTo tc val st stop Keeps (.one p) ts →
      ∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.typed = true →
        ∃ r, x.path = base ++ r ∧ FoundTo tc val st stop (.one p) ts x (p.below r) := by
  have mark : ∀ {x y : ObservedPart} {p : Place} {base : Path} (ts : List (StepR T)), x = y → y.prefixOnly = true →
      y.path = base → ∃ r, x.path = base ++ r ∧ FoundTo tc val st stop (.one p) ts x (p.below r) := by
    intro x y p base ts e hs hp
    rw [e]
    refine ⟨[], by rw [hp, List.append_nil], ?_⟩
    unfold FoundTo FoundOn
    rw [hs, below_nil]
    exact Or.inl (Or.inl (Lies.here p ts))
  have halt : ∀ {t : σ.Ty} {o : ObservationPath} {x : ObservedPart} {p : Place} {base : Path} {ts : List (StepR T)},
      (∃ c, Sel.one p = .one c ∧ stop c) → x ∈ observePath σ idx o base t (ownedAt st p) false →
      ∃ r, x.path = base ++ r ∧ FoundTo tc val st stop (.one p) ts x (p.below r) := by
    intro t o x p base ts ⟨c, e, at_⟩ hx
    cases e
    obtain ⟨r, hr⟩ := observe_prefix idx o base t _ x hx
    exact ⟨r, hr.symm, Or.inr ⟨0, p, rfl, at_, ov_covers_below p r⟩⟩
  have part : ∀ (p : Place) (i : Nat), ownedAt st (p.below [i]) = (ownedAt st p).bind fun a => a.at? [i] :=
    fun p i => ownedAt_suffix st p [i]
  induction alike with
  | cut t o =>
    intro p base _ x hx _
    obtain ⟨r, hr⟩ := observe_prefix idx o base t _ x hx
    exact ⟨r, hr.symm, Or.inl (Or.inl (Or.inr ⟨.one p, rfl, p, List.mem_singleton.2 rfl, ov_covers_below p r⟩))⟩
  | @field t u f i o ts hf _ ih =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    rw [observe_field idx f o base t u i _ hf] at hx
    split at hx
    · rw [← part p i] at hx
      obtain ⟨r, hr, held⟩ := ih (fits.2 trivial (.one (p.below [i])) rfl) x hx ht
      rw [below_twice] at held
      exact ⟨[i] ++ r, by rw [hr, List.append_assoc], held.cons trivial rfl⟩
    · exact mark _ (List.mem_singleton.1 hx) rfl rfl
  | @payload t u vn f vs v i o ts hv named hf _ ih =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    rw [observe_payload idx vn f o base t u i vs _ hv hf] at hx
    rcases List.mem_cons.1 hx with hx | hx
    · exact mark _ hx rfl rfl
    · split at hx
      · rename_i tagged
        have variant : tagHeld st (.one p) (.payload v i : StepR T) := by
          have e := beq_iff_eq.1 (Bool.and_eq_true_iff.1 tagged).2
          rw [named] at e
          exact Option.bind_eq_some_iff.1 e.symm
        rw [← part p i] at hx
        obtain ⟨r, hr, held⟩ := ih (fits.2 variant (.one (p.below [i])) rfl) x hx ht
        rw [below_twice] at held
        exact ⟨[i] ++ r, by rw [hr, List.append_assoc], held.cons variant rfl⟩
      · cases hx
  | @index t u b s z o ts plain named he _ ih =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_index_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      have fit := has p _ b a (fits.1 p rfl) rfl ha
      obtain ⟨n, h, c, wn, wh, wc, le⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      rw [ha, observe_index idx _ o base t u a he.element] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact word_here he.layout ha (Or.inl rfl) hq rfl
          (looked_up he.layout hq rfl (.index b s) (z := z) (.inl rfl) named) rfl
      · cases hk : σ.slot t a z with
        | none =>
          rw [hk, List.mem_singleton] at hx
          exact mark _ hx rfl rfl
        | some k =>
          rw [hk] at hx
          rcases List.mem_cons.1 hx with hx | hx
          · exact mark _ hx rfl rfl
          · obtain ⟨j, hj, below, rfl⟩ := he.slot plain a n h c fit wn wh wc _ _ hk
            have e : val s = j := named j hj
            subst e
            have bound : (Sel.one p).stepBound tc val st (.index b s) = true := by
              show ((Sel.one p).len? st).any (fun n => decide (val s < n)) = true
              rw [length_of ha wn]
              exact decide_eq_true below
            have shaped : (Sel.one p).stepShaped tc val st (.index b s) = true := shaped_of plain hdesc (le plain)
            have sel : selStep tc val st (.one p) (.index b s) =
                some (.one (p.below (Layout.slotPath ((tc.subscript b).slot h c (val s))))) := by
              simp only [selStep, hdesc, Option.bind_some]
              rfl
            rw [slot_at he.toWindowAlike] at hx
            have value : a.at? (Layout.slotPath ((tc.subscript b).slot h c (val s))) =
                ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot h c (val s)))) := (owned_below ha _).symm
            rw [value] at hx
            have step : ∀ more, StepNow tc val st more (.one p) (.index b s)
                (.one (p.below (Layout.slotPath ((tc.subscript b).slot h c (val s))))) := fun _ =>
              formed_of bound shaped sel
            obtain ⟨r, hr, held⟩ := ih (fits.2 trivial _ (step _)) x hx ht
            rw [below_twice] at held
            exact ⟨_ ++ r, by rw [hr, List.append_assoc], held.cons trivial (step _)⟩
  | @measure t m k o hm words =>
    intro p base _ x hx _
    rw [step_measure] at hx
    rcases List.mem_append.1 hx with hx | hx
    · cases ha : ownedAt st p with
      | none =>
        rw [ha] at hx
        exact absurd (show x ∈ ([] : List ObservedPart) from hx) List.not_mem_nil
      | some a =>
        rw [ha, layoutWords_list] at hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        refine word_here words ha (Or.inr ⟨k, rfl⟩) hq rfl (fun head => ?_) rfl
        obtain ⟨i, rest, rfl, _, read⟩ := words a _ q hq
        rcases read (Option.some.inj head) with h | ⟨_, h⟩ | ⟨m', h, at_⟩
        · cases h
        · cases h
        · cases h
          exact Or.inr (Or.inr ⟨k, rfl, hm a _ at_⟩)
    · have e := List.mem_singleton.1 hx
      cases hp : (ownedAt st p).bind fun a => σ.measurePath t a m with
      | none =>
        rw [hp] at e
        exact mark _ e rfl (List.append_nil base)
      | some q =>
        obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.1 hp
        rw [hp, hm a q ha] at e
        exact ⟨[k], congrArg ObservedPart.path e,
          Or.inl (Or.inl (Lies.last (y := .one (p.below [k])) trivial rfl (List.mem_singleton.2 rfl)
            (ov_covers_refl _)))⟩
  | @group t u sel r picks rest rs o seen front narrows =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    obtain ⟨typed, variant⟩ := group_base (st := st) seen
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      rw [ha] at hx
      rcases group_found seen ha (fun b hb => has p _ b a (fits.1 p rfl) hb ha) hx ht with
        ⟨q, hp, beside⟩ | ⟨ks, es, P, out, k, q, picked, step, track, hk, at_, hx⟩
      · exact ⟨q, hp, beside.found ha typed rs⟩
      · obtain ⟨ks', es', left, kept, walk, next⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows
          (b := p.run) rfl picked track
        obtain ⟨r', hr⟩ := observe_prefix idx o _ _ _ x hx
        have mem := tracked kept (pickRun_mem (n := out.2) left k hk) at_
        refine ⟨q ++ r', by rw [← hr, List.append_assoc], Or.inl (Or.inl (Or.inr ⟨.elems p.run es',
          held_cons (variant p) (now_ordered (m := false) ?_ step) rfl (walk false), _, mem, ?_⟩))⟩
        · rcases front with front | front
          · exact Or.inl front
          · rw [front]
            exact Or.inr rfl
        · rw [← below_twice]
          exact ov_covers_below _ _
  | @picked t u sel r picks rs o b s z ts seen front narrows named _ ih =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    obtain ⟨typed, variant⟩ := group_base (st := st) seen
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      rw [ha] at hx
      rcases group_found seen ha (fun b hb => has p _ b a (fits.1 p rfl) hb ha) hx ht with
        ⟨q, hp, beside⟩ | ⟨ks, es, P, out, k, q, picked, step, track, hk, at_, hx⟩
      · exact ⟨q, hp, beside.found ha typed _⟩
      · obtain ⟨ks', es', left, kept, walk, next⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows
          (b := p.run) rfl picked track
        have at_ := pick_one kept left hk at_ named
        have step := fun more => now_ordered (m' := more) (Or.inl front) step
        have here := next Keeps _ (fits.2 (variant p) _ (step _))
        rcases here with ⟨_, e, _⟩ | here
        · cases e
        obtain ⟨r', hr, held⟩ := ih (here.2 trivial _ (step_element at_)) x hx ht
        rw [below_twice] at held
        exact ⟨q ++ r', by rw [hr, List.append_assoc],
          ((FoundTo.cons (x := .elems p.run es') (s := .index b s) trivial (step_element at_) held).walk (walk _)).cons
            (variant p) (step _)⟩
  | @counted t u sel r picks rest rs o ts seen _ narrows =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    obtain ⟨typed, variant⟩ := group_base (st := st) seen
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      rw [ha] at hx
      rcases group_found seen ha (fun b hb => has p _ b a (fits.1 p rfl) hb ha) hx ht with
        ⟨q, hp, beside⟩ | ⟨ks, es, P, out, k, q, picked, step, track, hk, at_, hx⟩
      · exact ⟨q, hp, beside.found ha typed _⟩
      · obtain ⟨ks', es', left, _, _, _⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows (b := p.run) rfl
          picked track
        have left : some (([] : List Nat), some ks'.length) = some out := left
        rw [← Option.some.inj left] at hk
        cases hk
  | @each t u b w w' o ts plain he one either more _ ih =>
    intro p base fits x hx ht
    rcases fits with stopped | fits
    · exact halt stopped hx
    have flag : (!ts.isEmpty) = true := by
      cases ts with
      | nil => exact absurd rfl more
      | cons => rfl
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      rw [ha] at hx
      have seen : GroupSeen σ tc Fit idx val t u (.window (partWord w')) (.part b w') := .window plain he
      rcases group_found seen ha (fun c hb => has p _ c a (fits.1 p rfl) hb ha) hx ht with
        ⟨q, hp, beside⟩ | ⟨ks, es, P, out, k, q, picked, step, track, hk, at_, hx⟩
      · exact ⟨q, hp, (beside.part (c := b) (w := w)).found ha rfl ts⟩
      · have mem := tracked track (pickRun_mem (n := out.2) picked k hk) at_
        have reach : ∃ z, formationStep tc val st (.one p) (.part b w.duringCall) = some z ∧ p.below q ∈ z.places := by
          rcases either with rfl | rfl
          · exact part_reached (alone_part.1 step) mem
          · exact ⟨_, alone_part.1 step, mem⟩
        obtain ⟨z, formed, inside⟩ := reach
        have slot : StepNow tc val st (!ts.isEmpty) (.one p) (.part b w) (.one (p.below q)) := by
          rw [flag]
          exact now_slot one formed inside
        obtain ⟨r, hr, held⟩ := ih (fits.2 trivial _ slot) x hx ht
        rw [below_twice] at held
        exact ⟨q ++ r, by rw [hr, List.append_assoc], held.cons trivial slot⟩

/-! ## Through a reference to a range -/

/-- A subscript of a range observes a mark of the range, or what lies at or
below the element there. -/
theorem run_index {t u : σ.Ty} (he : σ.element t = some u) {es : List Place} {z : Int} {o : ObservationPath}
    {x : ObservedPart} (hx : x ∈ observePath σ idx (.index z :: o) [] t (some (projectRange st es)) true) :
    x.path = [] ∨ ∃ (j : Nat) (e : Place), z = (j : Int) ∧ es[j]? = some e ∧
      x ∈ observePath σ idx o [j] u (ownedAt st e) false := by
  rw [observe_slot idx z o [] t u _ he] at hx
  by_cases inside : 0 ≤ z ∧ z.toNat < (projectRange st es).partCount
  · rw [ite_eq_left inside] at hx
    rw [projectRange_count] at inside
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]
      exact Or.inl rfl
    · have at_ : es[z.toNat]? = some es[z.toNat] := List.getElem?_eq_getElem inside.2
      rw [List.nil_append, run_part, at_, Option.bind_some] at hx
      exact Or.inr ⟨z.toNat, _, (Int.toNat_of_nonneg inside.1).symm, at_, hx⟩
  · rw [ite_eq_right inside] at hx
    rw [List.mem_singleton.1 hx]
    exact Or.inl rfl

/-- `seen_found` through a reference to a range: the parts that lie in a place,
as a mark of the range itself does not. -/
theorem run_found {Keeps : Place → StepR T → Prop}
    (has : ∀ c r b a, Keeps c r → r.baseTy? = some b → ownedAt st c = some a → Fit b a)
    {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : RunSeen σ tc Fit idx val t o ts)
    {b : RunBase} {es ks : List Place} (ranged : ∀ c l h rest, ts = .range c l h :: rest → b.keyed = false)
    (fits : AlongTo tc val st stop Keeps (.elems b es) ts) :
    ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.typed = true →
      ∀ z, physicalObservation (.range b es ks) x = some z → FoundTo tc val st stop (.elems b es) ts x z := by
  have at_none : ∀ {x : ObservedPart} {z : Place}, x.path = [] → physicalObservation (.range b es ks) x = some z →
      False := by
    intro x z hp hz
    unfold physicalObservation at hz
    rw [hp] at hz
    cases hz
  have placed : ∀ {x : ObservedPart} {z e : Place} {j : Nat} {r : Path}, x.path = j :: r → es[j]? = some e →
      physicalObservation (.range b es ks) x = some z → z = e.below r := by
    intro x z e j r hp he hz
    unfold physicalObservation at hz
    rw [hp] at hz
    have hz' : es[j]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z := hz
    rw [he] at hz'
    exact (Option.some.inj hz').symm
  intro x hx ht z hz
  have between : ∀ {u : σ.Ty} {lo hi : String} {l h : Sym} {picks : List (RunPick (Option Int))} {o : ObservationPath},
      σ.element t = some u → idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      x ∈ observePath σ idx (.group (.interval lo hi) picks :: o) [] t (some (projectRange st es)) true →
      ∃ (out : List Nat × Option Nat) (k : Nat) (e : Place),
        pickRun picks (List.range' (val l) (val h - val l)) = some out ∧ k ∈ out.1 ∧ es[k]? = some e ∧
        x ∈ observePath σ idx o [k] u (ownedAt st e) false := by
    intro u lo hi l h picks o he hl hh hx
    rw [observe_interval, interval_offsets (idx := idx) (val := val)
      (pos := fun x s => idx x = some ((val s : Nat) : Int)) (fun _ _ e => e) hl hh, Option.bind_some] at hx
    cases hpick : pickRun picks (List.range' (val l) (val h - val l)) with
    | none =>
      rw [hpick] at hx
      exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
    | some out =>
      rw [hpick] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx] at hz
        exact absurd hz (at_none rfl)
      · obtain ⟨i, hi', hx⟩ := List.mem_flatMap.1 hx
        rcases run_index he hx with hp | ⟨j, e, hj, hej, hx⟩
        · exact absurd hz (at_none hp)
        · have same : i = j := by
            have h' : (i : Int) = (j : Int) := hj
            omega
          subst same
          exact ⟨out, i, e, rfl, hi', hej, hx⟩
  have front : ∀ {c : T} {l h : Sym}, b.keyed = false →
      (∀ more, StepNow tc val st more (.elems b es) (.range c l h)
        (.elems b ((es.drop (val l)).take (val h - val l)))) ∧
      Tracks (List.range' (val l) (val h - val l)) ((es.drop (val l)).take (val h - val l)) fun k => es[k]? := by
    intro c l h keyed
    refine ⟨fun _ => ?_, fun i => ?_⟩
    · show (if b.keyed = true then none else some (Sel.elems b ((es.drop (val l)).take (val h - val l)))) = some _
      rw [keyed]
      rfl
    · rw [List.getElem?_take, List.getElem?_drop, range_at]
      by_cases inside : i < val h - val l
      · simp only [ite_eq_left inside, Option.bind_some]
      · simp only [ite_eq_right inside, Option.bind_none]
  cases alike with
  | cut =>
    cases hp : x.path with
    | nil => exact absurd hz (at_none hp)
    | cons j r =>
      cases he : es[j]? with
      | none =>
        unfold physicalObservation at hz
        rw [hp] at hz
        have hz' : es[j]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z := hz
        rw [he] at hz'
        cases hz'
      | some e =>
        rw [placed hp he hz]
        exact Or.inl (Or.inl (Or.inr ⟨.elems b es, rfl, e, List.mem_of_getElem? he, ov_covers_below e r⟩))
  | measure m o ts =>
    rw [step_length, List.mem_singleton] at hx
    rw [hx] at hz
    exact absurd hz (at_none rfl)
  | @index u c s z' o ts he named rest =>
    rcases fits with ⟨_, e, _⟩ | fits
    · cases e
    rcases run_index he hx with hp | ⟨j, e, hj, hej, hx⟩
    · exact absurd hz (at_none hp)
    · have e : val s = j := named j hj
      subst e
      obtain ⟨r, hr, held⟩ := seen_found has rest (fits.2 trivial _ (step_element hej)) x hx ht
      rw [placed hr hej hz]
      exact held.cons trivial (step_element hej)
  | @group u lo hi c l h picks rest rs o he hl hh narrows =>
    obtain ⟨out, k, e, picked, hk, at_, hx⟩ := between he hl hh hx
    obtain ⟨step, track⟩ := front (c := c) (l := l) (h := h) (ranged c l h rs rfl)
    obtain ⟨ks', es', left, kept, walk, next⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows
      (ranged c l h rs rfl) picked track
    obtain ⟨r, hr⟩ := observe_prefix idx o _ _ _ x hx
    rw [placed hr.symm at_ hz]
    exact Or.inl (Or.inl (Or.inr ⟨_, held_cons trivial (step _) rfl (walk false), e,
      tracked kept (pickRun_mem (n := out.2) left k hk) at_, ov_covers_below e r⟩))
  | @picked u lo hi c c' l h s z' picks rs ts o he hl hh narrows named rest =>
    rcases fits with ⟨_, e, _⟩ | fits
    · cases e
    obtain ⟨out, k, e, picked, hk, at_, hx⟩ := between he hl hh hx
    obtain ⟨step, track⟩ := front (c := c) (l := l) (h := h) (ranged c l h _ rfl)
    obtain ⟨ks', es', left, kept, walk, next⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows
      (ranged c l h _ rfl) picked track
    have one := pick_one kept left hk at_ named
    rcases next Keeps _ (fits.2 trivial _ (step _)) with ⟨_, e, _⟩ | here
    · cases e
    obtain ⟨r, hr, held⟩ := seen_found has rest (here.2 trivial _ (step_element one)) x hx ht
    rw [placed hr at_ hz]
    exact ((FoundTo.cons (x := .elems b es') (s := .index c' s) trivial (step_element one) held).walk (walk _)).cons
      trivial (step _)
  | @counted u lo hi c l h picks rest rs o ts he hl hh narrows =>
    obtain ⟨out, k, e, picked, hk, at_, hx⟩ := between he hl hh hx
    obtain ⟨step, track⟩ := front (c := c) (l := l) (h := h) (ranged c l h _ rfl)
    obtain ⟨ks', es', left, _, _, _⟩ := narrowed (tc := tc) (st := st) (stop := stop) narrows
      (ranged c l h _ rfl) picked track
    have left : some (([] : List Nat), some ks'.length) = some out := left
    rw [← Option.some.inj left] at hk
    cases hk

/-! ## A place apart from the path -/

/-- A place apart from what the path selects now, which covers the storage of
none of its beginnings, covers no support and overlaps no other part the state
observes of the path. -/
theorem LiesOn.away {x : Sel} {ts : List (StepR T)} {support : Bool} {z q : Place} (h : LiesOn tc val st x ts support z)
    (apart : ∀ y, WalkNow tc val st false x ts y → ∀ e ∈ y.places, q.overlaps e = false)
    (clears : ∀ k w, WalkNow tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one w) → q.covers w = false) :
    q.covers z = false ∧ (support = false → q.overlaps z = false) := by
  rcases h with ⟨hs, k, h⟩ | ⟨y, h, e, he, hc⟩
  · exact ⟨clears k z h, fun hn => by rw [hs] at hn; cases hn⟩
  · have h1 := Bool.or_eq_false_iff.1 (apart y h e he)
    have under : q.overlaps z = false := by
      cases hq : q.overlaps z with
      | false => rfl
      | true =>
        exfalso
        rcases Bool.or_eq_true_iff.1 hq with hq | hq
        · obtain ⟨r1, p1⟩ := ov_covers_iff.1 hq
          obtain ⟨r2, p2⟩ := ov_covers_iff.1 hc
          rcases List.prefix_or_prefix_of_prefix p1 p2 with h2 | h2
          · rw [ov_covers_iff.2 ⟨r2.symm.trans r1, h2⟩] at h1
            cases h1.1
          · rw [ov_covers_iff.2 ⟨r1.symm.trans r2, h2⟩] at h1
            cases h1.2
        · rw [ov_covers_trans hc hq] at h1
          cases h1.2
    exact ⟨(Bool.or_eq_false_iff.1 under).1, fun _ => under⟩

end Walk

end PlacesSeen
end StateProof
end Kernel
