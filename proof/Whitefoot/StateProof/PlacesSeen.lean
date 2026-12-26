import Whitefoot.ArgumentPaths
import Whitefoot.OwnProofs.Overlap
import Whitefoot.StateProof.PlacesAgree

/-!
# Every part a state observes lies where chapter 9's path goes

`PlacesAgree` finds the places of a path that meets its bounds. A state also
observes a path that does not: an element past the length, a payload of a
variant the value does not hold, a range some of whose elements are gone. This
file says where each observed part lies then (`seen_held`, `run_held`). It is
support at the storage a beginning of chapter 9's path ends at, or it lies at or
below what the whole path selects now, a range cut at the present length
(`Sel.rangeBelow`). So a place that is apart from the second and does not cover
the first (`RowApartOn`, `RowRangesApartOn`) can be written (`LiesOn.away`).

The words of a layout are not in question here: `OwnWrite.lean` takes them from
the other parts.

A window is taken to fit its type only where a step goes through it
(`FitsAlong`), since a value has holes while a statement runs.
-/

namespace Kernel
namespace StateProof
namespace PlacesSeen

open Writes PlacesAgree

variable {σ : StateSetting} {T : Type}

/-! ## What has to agree -/

/-- The state's type `t`, with the elements `u`, and chapter 9's type `b` have
the same slots in each value that fits `b`: a slot the state finds for an
offset or for a row's selector is the one `b`'s cells give. -/
structure SlotsAlike (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (b : T) (t u : σ.Ty) : Prop where
  element : σ.element t = some u
  sequence : σ.slotsPath t = [Layout.slots]
  words : ∀ a, Fit b a → ∃ n h c, wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧
    wordIn a Layout.cap = some c ∧ (tc.segmented b = false → n ≤ c)
  slot : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (z : Int) (k : Nat), σ.slot t a z = some k → ∃ j : Nat, z = (j : Int) ∧ j < n ∧ k = (tc.subscript b).slot h c j
  page : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (x : String) (idx : String → Option Int) (z : Nat) (ks : List Nat), idx x = some (z : Int) →
      σ.rowSlots t a (.page x) idx = some ks → 0 < tc.pageSize b ∧
        ks = (offsets (z * tc.pageSize b) (min ((z + 1) * tc.pageSize b) n)).map ((tc.subscript b).slot h c)
  window : tc.segmented b = false → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (w : WinPart) (idx : String → Option Int) (ks : List Nat), σ.rowSlots t a (.window (partWord w)) idx = some ks →
      ks = (partOffsets w n c).map ((tc.subscript b).slot h c)
  segment : tc.segmented b = true → ∀ (a : Owned) (n h c : Nat), Fit b a → wordIn a Layout.len = some n →
    wordIn a Layout.head = some h → wordIn a Layout.cap = some c →
    ∀ (x : String) (idx : String → Option Int) (z : Nat) (ks : List Nat), idx x = some (z : Int) →
      σ.rowSlots t a (.segment x) idx = some ks → ks = [] ∨ z < n ∧ ∃ lo hi, tc.segmentExtent b a z = some (lo, hi) ∧
        lo ≤ hi ∧ hi ≤ c ∧ ks = (offsets lo hi).map ((tc.subscript b).slot h c)

/-- An observation of a value of the state's type and a path of chapter 9's
from the same value go the same way: step by step, to where chapter 9's path
ends. Where it ends in the elements of a group, each is observed whole or in
part. The positions have the values both read. -/
inductive Seen (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) : σ.Ty → ObservationPath → List (StepR T) → Prop
  | cut (t : σ.Ty) (o : ObservationPath) : Seen σ tc Fit idx val t o []
  | field {t u : σ.Ty} {f : String} {i : Nat} {o : ObservationPath} {ts : List (StepR T)} :
      σ.field t f = some (i, u) → Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.field f :: o) (.field i :: ts)
  | payload {t u : σ.Ty} {vn f : String} {vs : List String} {v i : Nat} {o : ObservationPath} {ts : List (StepR T)} :
      σ.variants t = some vs → indexIn vn vs = some v → σ.payloadField t vn f = some (i, u) →
      Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.payload vn f :: o) (.payload v i :: ts)
  | index {t u : σ.Ty} {b : T} {s : Sym} {o : ObservationPath} {ts : List (StepR T)} : tc.segmented b = false →
      SlotsAlike σ tc Fit b t u → Seen σ tc Fit idx val u o ts →
      Seen σ tc Fit idx val t (.index (val s : Nat) :: o) (.index b s :: ts)
  | measure {t : σ.Ty} {m : String} {k : Nat} {o : ObservationPath} :
      (∀ a p, σ.measurePath t a m = some p → p = [k]) → Seen σ tc Fit idx val t (.measure m :: o) [.measure k]
  | interval {t u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {o : ObservationPath} : tc.segmented b = false →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.interval lo hi) :: o) [.range b l h]
  | page {t u : σ.Ty} {x : String} {b : T} {s : Sym} {o : ObservationPath} : tc.segmented b = false →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.page x) :: o) [.page b s]
  | segment {t u : σ.Ty} {x : String} {b : T} {s : Sym} {o : ObservationPath} : tc.segmented b = true →
      idx x = some ((val s : Nat) : Int) → SlotsAlike σ tc Fit b t u →
      Seen σ tc Fit idx val t (.group (.segment x) :: o) [.segment b s]
  | window {t u : σ.Ty} {b : T} {w : WinPart} {o : ObservationPath} : tc.segmented b = false →
      SlotsAlike σ tc Fit b t u → Seen σ tc Fit idx val t (.group (.window (partWord w)) :: o) [.part b w]

/-- The same through a reference to a range of values of the type `t`: a
subscript and a part by its ends count the range's own elements. The length of
the range lies in no place. -/
inductive RunSeen (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (t : σ.Ty) : ObservationPath → List (StepR T) → Prop
  | cut (o : ObservationPath) : RunSeen σ tc Fit idx val t o []
  | measure (m : String) (o : ObservationPath) (ts : List (StepR T)) : RunSeen σ tc Fit idx val t (.measure m :: o) ts
  | index {u : σ.Ty} {b : T} {s : Sym} {o : ObservationPath} {ts : List (StepR T)} : σ.element t = some u →
      Seen σ tc Fit idx val u o ts → RunSeen σ tc Fit idx val t (.index (val s : Nat) :: o) (.index b s :: ts)
  | interval {u : σ.Ty} {lo hi : String} {b : T} {l h : Sym} {o : ObservationPath} : σ.element t = some u →
      idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      RunSeen σ tc Fit idx val t (.group (.interval lo hi) :: o) [.range b l h]

section Lies

variable (tc : TypeCells T) (val : Valuation) (st : Store)

/-- Each value a step of the path counts slots in fits the step's type, as far as
the values hold the variants the path is taken of. -/
def FitsAlong (Fit : T → Owned → Prop) : Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: ss => (∀ q b a, x = .one q → s.baseTy? = some b → ownedAt st q = some a → Fit b a) ∧
      (variantHeld st x s → ∀ y, selStep tc val st x s = some y → FitsAlong Fit y ss)

/-- The steps lead from `x` to `y`, each within its bounds and shape. -/
def StandsFrom [DecidableEq T] (x : Sel) (ts : List (StepR T)) (y : Sel) : Prop :=
  stepsHeld tc val st x ts = true ∧ walkFrom tc val st (some x) ts = some y

/-- What the steps select from `x` now, a range at their end cut at the present
length (`Sel.rangeBelow`). -/
def SelectsNow [DecidableEq T] (x : Sel) (ts : List (StepR T)) (y : Sel) : Prop :=
  StandsFrom tc val st x ts y ∨ ∃ front t lo hi z, ts = front ++ [.range t lo hi] ∧ StandsFrom tc val st x front z ∧
    z.rangeBelow tc st t (val lo) (val hi) = some y

/-- The place is where a beginning of the path ends, for a part that is
support, or lies at or below what the whole path selects now. -/
def LiesOn [DecidableEq T] (x : Sel) (ts : List (StepR T)) (support : Bool) (z : Place) : Prop :=
  (support = true ∧ ∃ k, StandsFrom tc val st x (ts.take k) (.one z)) ∨
    ∃ y, SelectsNow tc val st x ts y ∧ ∃ e ∈ y.places, e.covers z = true

/-- `LiesOn` of a path whose values hold the variants it is taken of, as far as
it goes. -/
def Lies [DecidableEq T] (x : Sel) (ts : List (StepR T)) (support : Bool) (z : Place) : Prop :=
  (support = true ∧ ∃ k, StandsFrom tc val st x (ts.take k) (.one z) ∧ VariantsHeld tc val st x (ts.take k)) ∨
    ∃ y, SelectsNow tc val st x ts y ∧ VariantsHeld tc val st x ts ∧ ∃ e ∈ y.places, e.covers z = true

end Lies

section Walk

variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {Fit : T → Owned → Prop}
  {idx : String → Option Int}

theorem StandsFrom.cons {x x' y : Sel} {s : StepR T} {ts : List (StepR T)} (bound : x.stepBound tc val st s = true)
    (shaped : x.stepShaped tc val st s = true) (hx : selStep tc val st x s = some x')
    (h : StandsFrom tc val st x' ts y) : StandsFrom tc val st x (s :: ts) y := by
  refine ⟨?_, ?_⟩
  · simp only [stepsHeld, bound, shaped, hx, Bool.true_and]
    exact h.1
  · rw [walk_cons, hx]
    exact h.2

theorem Lies.on {x : Sel} {ts : List (StepR T)} {support : Bool} {z : Place} (h : Lies tc val st x ts support z) :
    LiesOn tc val st x ts support z :=
  h.imp (fun ⟨hs, k, h, _⟩ => ⟨hs, k, h⟩) fun ⟨y, h, _, e, he, hc⟩ => ⟨y, h, e, he, hc⟩

omit [DecidableEq T] in
theorem variants_cons {x x' : Sel} {s : StepR T} {ts : List (StepR T)} (variant : variantHeld st x s)
    (hx : selStep tc val st x s = some x') (h : VariantsHeld tc val st x' ts) : VariantsHeld tc val st x (s :: ts) := by
  refine ⟨variant, fun y hy => ?_⟩
  rw [hx] at hy
  cases hy
  exact h

theorem Lies.cons {x x' : Sel} {s : StepR T} {ts : List (StepR T)} {support : Bool} {z : Place}
    (bound : x.stepBound tc val st s = true) (shaped : x.stepShaped tc val st s = true) (variant : variantHeld st x s)
    (hx : selStep tc val st x s = some x') (h : Lies tc val st x' ts support z) :
    Lies tc val st x (s :: ts) support z := by
  rcases h with ⟨hs, k, h, vs⟩ | ⟨y, h, vs, e, he, hc⟩
  · exact Or.inl ⟨hs, k + 1, h.cons bound shaped hx, variants_cons variant hx vs⟩
  · refine Or.inr ⟨y, ?_, variants_cons variant hx vs, e, he, hc⟩
    rcases h with h | ⟨front, t, lo, hi, w, rfl, h, hy⟩
    · exact Or.inl (h.cons bound shaped hx)
    · exact Or.inr ⟨s :: front, t, lo, hi, w, rfl, h.cons bound shaped hx, hy⟩

/-- A mark at the value the path starts from. -/
theorem Lies.here (p : Place) (ts : List (StepR T)) : Lies tc val st (.one p) ts true p :=
  Or.inl ⟨rfl, 0, ⟨rfl, rfl⟩, trivial⟩

/-- One step that selects the elements below which the place lies. -/
theorem Lies.last {x y : Sel} {s : StepR T} {support : Bool} {z e : Place} (bound : x.stepBound tc val st s = true)
    (shaped : x.stepShaped tc val st s = true) (variant : variantHeld st x s) (hx : selStep tc val st x s = some y)
    (he : e ∈ y.places) (hc : e.covers z = true) : Lies tc val st x [s] support z :=
  Or.inr ⟨y, Or.inl (StandsFrom.cons bound shaped hx ⟨rfl, rfl⟩), variants_cons variant hx trivial, e, he, hc⟩

theorem untyped {x y : ObservedPart} (e : x = y) (h : y.typed = false) : ¬ x.typed = true := by
  rw [e, h]
  exact Bool.false_ne_true

theorem below_nil (p : Place) : p.below [] = p := by
  unfold Place.below
  rw [List.append_nil]

theorem mem_offsets {j lo hi : Nat} : j ∈ offsets lo hi ↔ lo ≤ j ∧ j < hi := by
  rw [offsets_range, List.mem_range'_1]
  omega

omit [DecidableEq T] in
theorem slot_at {b : T} {t u : σ.Ty} (alike : SlotsAlike σ tc Fit b t u) (k : Nat) :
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

omit [DecidableEq T] in
theorem shaped_of {p : Place} {b : T} {n h c : Nat} (plain : tc.segmented b = false)
    (hd : descriptor st p = some (n, h, c)) (le : n ≤ c) : (Sel.one p).lenShaped tc st b = true := by
  show (!tc.segmented b && (descriptor st p).any fun (n, _, c) => decide (n ≤ c)) = true
  rw [plain, hd]
  exact decide_eq_true le

theorem length_of {p : Place} {a : Owned} {n : Nat} (ha : ownedAt st p = some a) (wn : wordIn a Layout.len = some n) :
    (Sel.one p).len? st = some n := by
  show wordAt st p Layout.len = some n
  rw [wordAt_eq ha, wn]

/-- What a subscript observes beside words of the layout: a mark at the value,
or what lies at or below the slot of the offset. -/
theorem index_parts {t u : σ.Ty} (he : σ.element t = some u) {a : Owned} {z : Int} {o : ObservationPath} {base : Path}
    {x : ObservedPart} (hx : x ∈ observePath σ idx (.index z :: o) base t (some a) false) (hd : x.descriptor = false) :
    (x.support = true ∧ x.path = base) ∨
      ∃ k, σ.slot t a z = some k ∧ (base ++ σ.toRelSetting.slotPath t k) <+: x.path := by
  rw [observe_index idx z o base t u a he] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    cases hd
  · cases hk : σ.slot t a z with
    | none =>
      rw [hk, List.mem_singleton] at hx
      rw [hx]
      exact Or.inl ⟨rfl, rfl⟩
    | some k =>
      rw [hk] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨k, rfl, observe_prefix idx o _ _ _ x hx⟩

/-- What a selector of slots observes beside words of the layout. -/
theorem group_parts {t u : σ.Ty} (he : σ.element t = some u) {a : Owned} {sel : SRowSelection}
    (hs : ∀ lo hi, sel ≠ .interval lo hi) {o : ObservationPath} {base : Path} {x : ObservedPart}
    (hx : x ∈ observePath σ idx (.group sel :: o) base t (some a) false) (hd : x.descriptor = false)
    (ht : x.typed = true) : (x.support = true ∧ x.path = base) ∨ ∃ ks, σ.rowSlots t a sel idx = some ks ∧
      ∃ k ∈ ks, (base ++ σ.toRelSetting.slotPath t k) <+: x.path := by
  rw [observe_group idx sel o base t a hs] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [(layoutWords_marks base t a _ x hx).1] at hd
    cases hd
  · cases hk : σ.rowSlots t a sel idx with
    | none =>
      rw [hk] at hx
      exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
    | some ks =>
      rw [hk] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨k, hk', hx⟩ := List.mem_flatMap.1 hx
        rw [stored_whole idx o base t u a k he] at hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨ks, rfl, k, hk', observe_prefix idx o _ _ _ x hx⟩

/-- A part at or below the slot `j` of a selection of slots. -/
theorem slot_covers {sub : Subscript} {p : Place} {h c j : Nat} {offs : List Nat} (hj : j ∈ offs) (r : Path) :
    ∃ e ∈ (Sel.elems p.run (slotPlaces sub p h c offs)).places,
      e.covers (p.below (Layout.slotPath (sub.slot h c j) ++ r)) = true := by
  refine ⟨p.below (Layout.slotPath (sub.slot h c j)), List.mem_map.2 ⟨j, hj, rfl⟩, ?_⟩
  rw [← below_twice]
  exact ov_covers_below _ _

theorem page_counted {B n z : Nat} (hB : 0 < B) (h : z * B < n) : z < pageCount B n := by
  unfold pageCount
  show z + 1 ≤ _
  refine (Nat.le_div_iff_mul_le hB).2 ?_
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Each part a state observes of the value at `p`, words of a layout apart, is
where chapter 9's path from `p` goes (`Lies`). -/
theorem seen_held {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : Seen σ tc Fit idx val t o ts) :
    ∀ {p : Place} {base : Path}, FitsAlong tc val st Fit (.one p) ts →
      ∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.descriptor = false → x.typed = true →
        ∃ r, x.path = base ++ r ∧ Lies tc val st (.one p) ts x.support (p.below r) := by
  have mark : ∀ {x y : ObservedPart} {p : Place} {base : Path} (ts : List (StepR T)), x = y → y.support = true →
      y.path = base → ∃ r, x.path = base ++ r ∧ Lies tc val st (.one p) ts x.support (p.below r) := by
    intro x y p base ts e hs hp
    rw [e]
    refine ⟨[], by rw [hp, List.append_nil], ?_⟩
    rw [hs, below_nil]
    exact Lies.here p ts
  have part : ∀ (p : Place) (i : Nat), ownedAt st (p.below [i]) = (ownedAt st p).bind fun a => a.at? [i] :=
    fun p i => ownedAt_suffix st p [i]
  induction alike with
  | cut t o =>
    intro p base _ x hx _ _
    obtain ⟨r, hr⟩ := observe_prefix idx o base t _ x hx
    exact ⟨r, hr.symm, Or.inr ⟨.one p, Or.inl ⟨rfl, rfl⟩, trivial, p, List.mem_singleton.2 rfl, ov_covers_below p r⟩⟩
  | @field t u f i o ts hf _ ih =>
    intro p base fits x hx hd ht
    rw [observe_field idx f o base t u i _ hf] at hx
    split at hx
    · rw [← part p i] at hx
      obtain ⟨r, hr, held⟩ := ih (fits.2 trivial (.one (p.below [i])) rfl) x hx hd ht
      rw [below_twice] at held
      exact ⟨[i] ++ r, by rw [hr, List.append_assoc], held.cons rfl rfl trivial rfl⟩
    · exact mark _ (List.mem_singleton.1 hx) rfl rfl
  | @payload t u vn f vs v i o ts hv named hf _ ih =>
    intro p base fits x hx hd ht
    rw [observe_payload idx vn f o base t u i vs _ hv hf] at hx
    rcases List.mem_cons.1 hx with hx | hx
    · exact mark _ hx rfl rfl
    · split at hx
      · rename_i tagged
        have variant : variantHeld st (.one p) (.payload v i : StepR T) := by
          have e := beq_iff_eq.1 (Bool.and_eq_true_iff.1 tagged).2
          rw [named] at e
          exact Option.bind_eq_some_iff.1 e.symm
        rw [← part p i] at hx
        obtain ⟨r, hr, held⟩ := ih (fits.2 variant (.one (p.below [i])) rfl) x hx hd ht
        rw [below_twice] at held
        exact ⟨[i] ++ r, by rw [hr, List.append_assoc], held.cons rfl rfl variant rfl⟩
      · cases hx
  | @index t u b s o ts plain he _ ih =>
    intro p base fits x hx hd ht
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_index_none, List.mem_singleton] at hx
      exact mark _ hx rfl rfl
    | some a =>
      have fit := fits.1 p b a rfl rfl ha
      obtain ⟨n, h, c, wn, wh, wc, le⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      rw [ha, observe_index idx _ o base t u a he.element] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
        cases hd
      · cases hk : σ.slot t a ((val s : Nat) : Int) with
        | none =>
          rw [hk, List.mem_singleton] at hx
          exact mark _ hx rfl rfl
        | some k =>
          rw [hk] at hx
          rcases List.mem_cons.1 hx with hx | hx
          · exact mark _ hx rfl rfl
          · obtain ⟨j, hj, below, rfl⟩ := he.slot plain a n h c fit wn wh wc _ _ hk
            have e : val s = j := by omega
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
            rw [slot_at he] at hx
            have value : a.at? (Layout.slotPath ((tc.subscript b).slot h c (val s))) =
                ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot h c (val s)))) := (owned_below ha _).symm
            rw [value] at hx
            obtain ⟨r, hr, held⟩ := ih (fits.2 trivial _ sel) x hx hd ht
            rw [below_twice] at held
            exact ⟨_ ++ r, by rw [hr, List.append_assoc], held.cons bound shaped trivial sel⟩
  | @measure t m k o hm =>
    intro p base _ x hx hd _
    rw [step_measure] at hx
    rcases List.mem_append.1 hx with hx | hx
    · cases ha : ownedAt st p with
      | none =>
        rw [ha] at hx
        exact absurd (show x ∈ ([] : List ObservedPart) from hx) List.not_mem_nil
      | some a =>
        rw [ha] at hx
        rw [(layoutWords_marks base t a _ x hx).1] at hd
        cases hd
    · have e := List.mem_singleton.1 hx
      cases hp : (ownedAt st p).bind fun a => σ.measurePath t a m with
      | none =>
        rw [hp] at e
        exact mark _ e rfl (List.append_nil base)
      | some q =>
        obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.1 hp
        rw [hp, hm a q ha] at e
        exact ⟨[k], congrArg ObservedPart.path e,
          Lies.last (y := .one (p.below [k])) rfl rfl trivial rfl (List.mem_singleton.2 rfl) (ov_covers_refl _)⟩
  | @interval t u lo hi b l h o plain hl hh he =>
    intro p base fits x hx hd ht
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact absurd ht (untyped hx rfl)
    | some a =>
      have fit := fits.1 p b a rfl rfl ha
      obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      rw [ha, observe_interval] at hx
      cases hoff : intervalOffsets idx lo hi with
      | none =>
        rw [hoff] at hx
        exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
      | some offs =>
        rw [hoff] at hx
        rcases List.mem_cons.1 hx with hx | hx
        · exact mark _ hx rfl rfl
        · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
          rcases index_parts he.element hx hd with ⟨hs, hp⟩ | ⟨k, hk, r, hr⟩
          · exact mark _ rfl hs hp
          · obtain ⟨i, hi', below, rfl⟩ := he.slot plain a n d c fit wn wh wc _ _ hk
            have e : i = j := by
              have h' : (j : Int) = (i : Int) := hi'
              omega
            subst e
            have inside : val l ≤ i ∧ i < val h := by
              have e : intervalOffsets idx lo hi =
                  if 0 ≤ ((val l : Nat) : Int) ∧ ((val l : Nat) : Int) ≤ ((val h : Nat) : Int) then
                    some (List.range' ((val l : Nat) : Int).toNat (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat)
                  else none := by
                unfold intervalOffsets
                rw [hl, hh]
                rfl
              rw [e] at hoff
              split at hoff
              · cases hoff
                have := List.mem_range'_1.1 hj
                omega
              · cases hoff
            rw [slot_at he] at hr
            have cut : (Sel.one p).rangeBelow tc st b (val l) (val h) =
                some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets (val l) (min (val h) n)))) := by
              simp only [Sel.rangeBelow, hdesc, Option.bind_some, plain, le plain, Bool.not_false, Bool.true_and,
                decide_true, ↓reduceIte]
            obtain ⟨e, mem, cov⟩ := slot_covers (sub := tc.subscript b) (p := p) (h := d) (c := c) (j := i)
              (offs := offsets (val l) (min (val h) n)) (mem_offsets.2 ⟨inside.1, by omega⟩) r
            exact ⟨_ ++ r, by rw [← hr, List.append_assoc],
              Or.inr ⟨_, Or.inr ⟨[], b, l, h, .one p, rfl, ⟨rfl, rfl⟩, cut⟩, ⟨trivial, fun _ _ => trivial⟩, e, mem, cov⟩⟩
  | @page t u y b s o plain hy he =>
    intro p base fits x hx hd ht
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact absurd ht (untyped hx rfl)
    | some a =>
      have fit := fits.1 p b a rfl rfl ha
      obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      rw [ha] at hx
      rcases group_parts he.element (fun _ _ e => by cases e) hx hd ht with ⟨hs, hp⟩ | ⟨ks, hks, k, hk, r, hr⟩
      · exact mark _ rfl hs hp
      · obtain ⟨size, rfl⟩ := he.page plain a n d c fit wn wh wc y idx (val s) ks hy hks
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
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
        rw [slot_at he] at hr
        obtain ⟨e, mem, cov⟩ := slot_covers (sub := tc.subscript b) (p := p) (h := d) (c := c) hj r
        exact ⟨_ ++ r, by rw [← hr, List.append_assoc], Lies.last bound shaped trivial sel mem cov⟩
  | @segment t u y b s o runs hy he =>
    intro p base fits x hx hd ht
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact absurd ht (untyped hx rfl)
    | some a =>
      have fit := fits.1 p b a rfl rfl ha
      obtain ⟨n, d, c, wn, wh, wc, _⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      have got := held_of_owned ha
      rw [ha] at hx
      rcases group_parts he.element (fun _ _ e => by cases e) hx hd ht with ⟨hs, hp⟩ | ⟨ks, hks, k, hk, r, hr⟩
      · exact mark _ rfl hs hp
      · rcases he.segment runs a n d c fit wn wh wc y idx (val s) ks hy hks with
          none_ | ⟨below, lo, hi, ext, ord, top, rfl⟩
        · rw [none_] at hk
          cases hk
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
          have bound : (Sel.one p).stepBound tc val st (.segment b s) = true := by
            show ((Sel.one p).len? st).any (fun n => decide (val s < n)) = true
            rw [length_of ha wn]
            exact decide_eq_true below
          have shaped : (Sel.one p).stepShaped tc val st (.segment b s) = true := by
            simp only [Sel.stepShaped, got, hdesc, runs, ext, Option.any_some, Bool.true_and]
            exact decide_eq_true ⟨ord, top⟩
          have sel : selStep tc val st (.one p) (.segment b s) =
              some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets lo hi))) := by
            simp only [selStep, got, hdesc, ext, Option.map_some]
          rw [slot_at he] at hr
          obtain ⟨e, mem, cov⟩ := slot_covers (sub := tc.subscript b) (p := p) (h := d) (c := c) hj r
          exact ⟨_ ++ r, by rw [← hr, List.append_assoc], Lies.last bound shaped trivial sel mem cov⟩
  | @window t u b w o plain he =>
    intro p base fits x hx hd ht
    cases ha : ownedAt st p with
    | none =>
      rw [ha, observe_group_none, List.mem_singleton] at hx
      exact absurd ht (untyped hx rfl)
    | some a =>
      have fit := fits.1 p b a rfl rfl ha
      obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
      have hdesc := described ha wn wh wc
      rw [ha] at hx
      rcases group_parts he.element (fun _ _ e => by cases e) hx hd ht with ⟨hs, hp⟩ | ⟨ks, hks, k, hk, r, hr⟩
      · exact mark _ rfl hs hp
      · cases he.window plain a n d c fit wn wh wc w idx ks hks
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        have shaped : (Sel.one p).stepShaped tc val st (.part b w) = true := shaped_of plain hdesc (le plain)
        have sel : selStep tc val st (.one p) (.part b w) =
            some (.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w n c))) := by
          simp only [selStep, hdesc, Option.map_some]
        rw [slot_at he] at hr
        obtain ⟨e, mem, cov⟩ := slot_covers (sub := tc.subscript b) (p := p) (h := d) (c := c) hj r
        exact ⟨_ ++ r, by rw [← hr, List.append_assoc], Lies.last rfl shaped trivial sel mem cov⟩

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

/-- `seen_held` through a reference to a range: the parts that lie in a place,
as a mark of the range itself does not. -/
theorem run_held {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : RunSeen σ tc Fit idx val t o ts)
    {b : RunBase} {es ks : List Place} (ranged : ∀ c l h, ts = [.range c l h] → b.keyed = false)
    (fits : FitsAlong tc val st Fit (.elems b es) ts) :
    ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.descriptor = false → x.typed = true →
      ∀ z, physicalObservation (.range b es ks) x = some z → Lies tc val st (.elems b es) ts x.support z := by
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
  intro x hx hd ht z hz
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
        exact Or.inr ⟨.elems b es, Or.inl ⟨rfl, rfl⟩, trivial, e, List.mem_of_getElem? he, ov_covers_below e r⟩
  | measure m o =>
    rw [step_length, List.mem_singleton] at hx
    rw [hx] at hz
    exact absurd hz (at_none rfl)
  | @index u c s o ts he rest =>
    rcases run_index he hx with hp | ⟨j, e, hj, hej, hx⟩
    · exact absurd hz (at_none hp)
    · have e : val s = j := by omega
      subst e
      have sel : selStep tc val st (.elems b es) (.index c s) = some (.one e) := by
        show es[val s]?.map Sel.one = _
        rw [hej]
        rfl
      have bound : (Sel.elems b es).stepBound tc val st (.index c s) = true :=
        decide_eq_true (List.getElem?_eq_some_iff.1 hej).1
      obtain ⟨r, hr, held⟩ := seen_held rest (fits.2 trivial _ sel) x hx hd ht
      rw [placed hr hej hz]
      exact held.cons bound rfl trivial sel
  | @interval u lo hi c l h o he hl hh =>
    rw [observe_interval] at hx
    cases hoff : intervalOffsets idx lo hi with
    | none =>
      rw [hoff] at hx
      exact absurd ht (untyped (List.mem_singleton.1 hx) rfl)
    | some offs =>
      rw [hoff] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx] at hz
        exact absurd hz (at_none rfl)
      · obtain ⟨i, hi', hx⟩ := List.mem_flatMap.1 hx
        rcases run_index he hx with hp | ⟨j, e, hj, hej, hx⟩
        · exact absurd hz (at_none hp)
        · have e : i = j := by
            have h' : (i : Int) = (j : Int) := hj
            omega
          subst e
          have inside : val l ≤ i ∧ i < val h := by
            have e : intervalOffsets idx lo hi =
                if 0 ≤ ((val l : Nat) : Int) ∧ ((val l : Nat) : Int) ≤ ((val h : Nat) : Int) then
                  some (List.range' ((val l : Nat) : Int).toNat (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat)
                else none := by
              unfold intervalOffsets
              rw [hl, hh]
              rfl
            rw [e] at hoff
            split at hoff
            · cases hoff
              have := List.mem_range'_1.1 hi'
              omega
            · cases hoff
          obtain ⟨r, hr⟩ := observe_prefix idx o _ _ _ x hx
          have cut : (Sel.elems b es).rangeBelow tc st c (val l) (val h) =
              some (.elems b ((es.drop (val l)).take (val h - val l))) := by
            simp only [Sel.rangeBelow, ranged c l h rfl, Bool.false_eq_true, ↓reduceIte]
          have mem : e ∈ (es.drop (val l)).take (val h - val l) := by
            refine List.mem_of_getElem? (i := i - val l) ?_
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' inside.1]
            exact hej
          rw [placed hr.symm hej hz]
          exact Or.inr ⟨_, Or.inr ⟨[], c, l, h, .elems b es, rfl, ⟨rfl, rfl⟩, cut⟩, ⟨trivial, fun _ _ => trivial⟩,
            e, mem, ov_covers_below e r⟩

/-! ## A place apart from the path -/

/-- A place apart from what the path selects now, which covers the storage of
none of its beginnings, covers no support and overlaps no other part the state
observes of the path. -/
theorem LiesOn.away {x : Sel} {ts : List (StepR T)} {support : Bool} {z q : Place} (h : LiesOn tc val st x ts support z)
    (apart : ∀ y, SelectsNow tc val st x ts y → ∀ e ∈ y.places, q.overlaps e = false)
    (clears : ∀ k w, StandsFrom tc val st x (ts.take k) (.one w) → q.covers w = false) :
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
