import Whitefoot.OwnProofs.RowComparison
import Whitefoot.StateProof.PlacesSeen
import Whitefoot.ViewsProof.Overlap

/-!
# A path read part of the way through a row

The machine that runs a row says what the row's entries select in its own store
(`RowApartOn`), and the row writes before it goes on, as an exchange of two
places does. So a state observes a parameter in a store that some of the row's
writes have changed. This file takes what a path selects there back to the
machine's store (`selects_before`): the path selects the same, or what it
selects lies below a place written since.

A step reads words of the value it starts from: the length, the start and the
capacity of a window, and the boundaries of a segment. So the two stores need
to agree at those of each value that no such write replaced (`SameHead`).
-/

namespace Kernel
namespace StateProof
namespace MidRow

open Writes PlacesAgree PlacesSeen

variable {T : Type}

/-- The segment `i` of the value at a place, as offsets. -/
def extentAt (tc : TypeCells T) (st : Store) (q : Place) (t : T) (i : Nat) : Option (Nat × Nat) :=
  match st.get? q with
  | some (.owned v) => tc.segmentExtent t v i
  | _ => none

/-- Two stores agree at what a step reads of the value at `q`. -/
structure SameHead (tc : TypeCells T) (s s' : Store) (q : Place) : Prop where
  words : ∀ k ∈ [Layout.len, Layout.head, Layout.cap], wordAt s q k = wordAt s' q k
  extents : ∀ t i, extentAt tc s q t i = extentAt tc s' q t i

theorem SameHead.descriptor {tc : TypeCells T} {s s' : Store} {q : Place} (h : SameHead tc s s' q) :
    Kernel.descriptor s q = Kernel.descriptor s' q := by
  unfold Kernel.descriptor
  rw [h.words _ List.mem_cons_self, h.words _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h.words _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]

theorem SameHead.length {tc : TypeCells T} {s s' : Store} {q : Place} (h : SameHead tc s s' q) :
    wordAt s q Layout.len = wordAt s' q Layout.len := h.words _ List.mem_cons_self

theorem SameHead.trans {tc : TypeCells T} {s s' s'' : Store} {q : Place} (h : SameHead tc s s' q)
    (h' : SameHead tc s' s'' q) : SameHead tc s s'' q :=
  ⟨fun k hk => (h.words k hk).trans (h'.words k hk), fun t i => (h.extents t i).trans (h'.extents t i)⟩

/-- A step that goes through no reference and looks no key up. -/
def plainStep : StepR T → Bool
  | .deref | .key _ | .keys _ => false
  | _ => true

theorem segment_step (tc : TypeCells T) (val : Valuation) (st : Store) (q : Place) (t : T) (i : Sym) :
    selStep tc val st (.one q) (.segment t i) = (descriptor st q).bind fun (_, h, c) =>
      (extentAt tc st q t (val i)).map fun (a, b) =>
        .elems q.run (slotPlaces (tc.subscript t) q h c (offsets a b)) := by
  simp only [selStep, extentAt]
  generalize st.get? q = g
  generalize descriptor st q = d
  cases d with
  | none =>
    cases g with
    | none => rfl
    | some g => cases g <;> rfl
  | some d =>
    cases g with
    | none => rfl
    | some g => cases g <;> rfl

theorem segment_shaped (tc : TypeCells T) (val : Valuation) (st : Store) (q : Place) (t : T) (i : Sym) :
    (Sel.one q).stepShaped tc val st (.segment t i) = (descriptor st q).any fun (_, _, total) =>
      (extentAt tc st q t (val i)).any fun (lo, hi) => tc.segmented t && decide (lo ≤ hi ∧ hi ≤ total) := by
  simp only [Sel.stepShaped, extentAt]
  generalize st.get? q = g
  generalize descriptor st q = d
  cases d with
  | none =>
    cases g with
    | none => rfl
    | some g => cases g <;> rfl
  | some d =>
    cases g with
    | none => rfl
    | some g =>
      cases g with
      | owned v =>
        show (tc.segmented t && (tc.segmentExtent t v (val i)).any _) = (tc.segmentExtent t v (val i)).any _
        cases tc.segmentExtent t v (val i) with
        | none => exact Bool.and_false _
        | some e => rfl
      | ref => rfl
      | range => rfl

/-- A step reads the same in two stores that agree at the value it starts
from. -/
theorem step_same {tc : TypeCells T} {val : Valuation} {s s' : Store} {x : Sel} {r : StepR T}
    (same : ∀ c, x = .one c → SameHead tc s s' c) (plain : plainStep r = true) :
    selStep tc val s x r = selStep tc val s' x r ∧ x.stepBound tc val s r = x.stepBound tc val s' r ∧
      x.stepShaped tc val s r = x.stepShaped tc val s' r := by
  cases x with
  | elems b es => cases r <;> exact ⟨rfl, rfl, rfl⟩
  | one c =>
    have h := same c rfl
    have hd := h.descriptor
    have hl := h.length
    cases r with
    | deref => cases plain
    | key => cases plain
    | keys => cases plain
    | segment t i =>
      refine ⟨?_, ?_, ?_⟩
      · rw [segment_step, segment_step, hd, h.extents]
      · simp only [Sel.stepBound, Sel.len?, hl]
      · rw [segment_shaped, segment_shaped, hd, h.extents]
    | field => exact ⟨rfl, rfl, rfl⟩
    | payload => exact ⟨rfl, rfl, rfl⟩
    | measure => exact ⟨rfl, rfl, rfl⟩
    | segAll => exact ⟨by simp only [selStep, hd], rfl, rfl⟩
    | index => exact ⟨by simp only [selStep, hd], by simp only [Sel.stepBound, Sel.len?, hl],
        by simp only [Sel.stepShaped, Sel.lenShaped, hd]⟩
    | range => exact ⟨by simp only [selStep, hd], by simp only [Sel.stepBound, Sel.len?, hl],
        by simp only [Sel.stepShaped, Sel.lenShaped, hd]⟩
    | page => exact ⟨by simp only [selStep, hd], by simp only [Sel.stepBound, Sel.pageBound, hl],
        by simp only [Sel.stepShaped, Sel.lenShaped, hd]⟩
    | part => exact ⟨by simp only [selStep, hd], rfl, by simp only [Sel.stepShaped, Sel.lenShaped, hd]⟩

theorem below_same {tc : TypeCells T} {s s' : Store} {x : Sel} (same : ∀ c, x = .one c → SameHead tc s s' c)
    (t : T) (lo hi : Nat) : x.rangeBelow tc s t lo hi = x.rangeBelow tc s' t lo hi := by
  cases x with
  | elems => rfl
  | one c => simp only [Sel.rangeBelow, (same c rfl).descriptor]

/-! ## Along a path -/

section Path

variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {s s' : Store} {D : List Place}

/-- What the steps select from one place lies below it. -/
theorem stands_under {st : Store} {c : Place} {ts : List (StepR T)} {y : Sel} (nd : .deref ∉ ts)
    (h : StandsFrom tc val st (.one c) ts y) : ∀ e ∈ y.places, c.covers e = true := by
  intro e he
  have self : Joins.Encloses (some (.one c)) (Sel.one c).places (Sel.one c).base? :=
    ⟨fun q hq => ⟨q, Or.inl hq, ov_covers_refl q⟩, fun b hb => by cases hb⟩
  obtain ⟨a, ha, cov⟩ := (RowComparison.encloses_steps nd (ViewsProof.stepsFrom_of_held h.1 h.2) self).1 e he
  rw [ov_cell_one.1 ha] at cov
  exact cov

/-- What a range of a selection holds below the length lies below what the
selection holds. -/
theorem below_under {st : Store} {x y : Sel} {t : T} {lo hi : Nat} (h : x.rangeBelow tc st t lo hi = some y)
    {q : Place} (hq : ∀ e ∈ x.places, q.covers e = true) : ∀ e ∈ y.places, q.covers e = true := by
  intro e he
  cases x with
  | one c =>
    obtain ⟨⟨n, h', c'⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      exact ov_covers_trans (hq c List.mem_cons_self) (ov_covers_below _ _)
    · cases h
  | elems b es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · cases h
      exact hq e (List.mem_of_mem_drop (List.mem_of_mem_take he))

/-- Steps that lead to a selection in the later store lead there in the
earlier one, or to below a place written since. -/
theorem stands_before (agree : ∀ c, SameHead tc s s' c ∨ ∃ d ∈ D, d.covers c = true) :
    ∀ {ts : List (StepR T)} {x y : Sel}, (∀ r ∈ ts, plainStep r = true) → StandsFrom tc val s' x ts y →
      StandsFrom tc val s x ts y ∨ ∃ d ∈ D, ∀ e ∈ y.places, d.covers e = true := by
  intro ts
  induction ts with
  | nil => exact fun _ h => Or.inl h
  | cons r ts ih =>
    intro x y plain h
    have nd : .deref ∉ r :: ts := fun hm => by
      have := plain _ hm
      cases this
    have go : (∀ c, x = .one c → SameHead tc s s' c) →
        StandsFrom tc val s x (r :: ts) y ∨ ∃ d ∈ D, ∀ e ∈ y.places, d.covers e = true := by
      intro same
      obtain ⟨sel, bound, shaped⟩ := step_same (val := val) same (plain r List.mem_cons_self)
      obtain ⟨held, walk⟩ := h
      simp only [stepsHeld, Bool.and_eq_true] at held
      rw [walk_cons] at walk
      cases hx : selStep tc val s' x r with
      | none =>
        rw [hx, walk_none] at walk
        cases walk
      | some z =>
        rw [hx] at walk held
        rcases ih (fun r hr => plain r (List.mem_cons_of_mem _ hr)) ⟨held.2, walk⟩ with h | h
        · exact Or.inl (h.cons (bound.trans held.1.1) (shaped.trans held.1.2) (sel.trans hx))
        · exact Or.inr h
    cases x with
    | elems b es => exact go fun c hc => by cases hc
    | one c =>
      rcases agree c with same | ⟨d, hd, cov⟩
      · exact go fun c' hc => by cases hc; exact same
      · exact Or.inr ⟨d, hd, fun e he => ov_covers_trans cov (stands_under nd h e he)⟩

/-- `stands_before` of what a path selects now, a range at its end cut at the
present length. -/
theorem selects_before (agree : ∀ c, SameHead tc s s' c ∨ ∃ d ∈ D, d.covers c = true) {ts : List (StepR T)}
    {x y : Sel} (plain : ∀ r ∈ ts, plainStep r = true) (h : SelectsNow tc val s' x ts y) :
    SelectsNow tc val s x ts y ∨ ∃ d ∈ D, ∀ e ∈ y.places, d.covers e = true := by
  rcases h with h | ⟨front, t, lo, hi, z, rfl, h, hy⟩
  · exact (stands_before agree plain h).imp Or.inl id
  · rcases stands_before agree (fun r hr => plain r (List.mem_append.2 (Or.inl hr))) h with h | ⟨d, hd, cov⟩
    · have go : (∀ c, z = .one c → SameHead tc s s' c) →
          SelectsNow tc val s x (front ++ [.range t lo hi]) y ∨ ∃ d ∈ D, ∀ e ∈ y.places, d.covers e = true :=
        fun same => Or.inl (Or.inr ⟨front, t, lo, hi, z, rfl, h, (below_same same t _ _).trans hy⟩)
      cases z with
      | elems b es => exact go fun c hc => by cases hc
      | one c =>
        rcases agree c with same | ⟨d, hd, cov⟩
        · exact go fun c' hc => by cases hc; exact same
        · refine Or.inr ⟨d, hd, below_under hy fun e he => ?_⟩
          rw [List.mem_singleton.1 he]
          exact cov
    · exact Or.inr ⟨d, hd, below_under hy cov⟩

/-- A part of the later store lies on the path in the earlier one, or below a
place written since. -/
theorem lies_before (agree : ∀ c, SameHead tc s s' c ∨ ∃ d ∈ D, d.covers c = true) {ts : List (StepR T)}
    {x : Sel} {support : Bool} {z : Place} (plain : ∀ r ∈ ts, plainStep r = true)
    (h : Lies tc val s' x ts support z) : Lies tc val s x ts support z ∨ ∃ d ∈ D, d.covers z = true := by
  rcases h with ⟨hs, k, h⟩ | ⟨y, h, e, he, hc⟩
  · rcases stands_before agree (fun r hr => plain r (List.mem_of_mem_take hr)) h with h | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inl ⟨hs, k, h⟩)
    · exact Or.inr ⟨d, hd, cov z List.mem_cons_self⟩
  · rcases selects_before agree plain h with h | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inr ⟨y, h, e, he, hc⟩)
    · exact Or.inr ⟨d, hd, ov_covers_trans (cov e he) hc⟩

end Path

end MidRow
end StateProof
end Kernel
