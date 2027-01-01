module

public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.CallProof.PresentApart
public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.ViewsProof.Overlap

/-!
# A path read part of the way through a row

The machine that runs a row says what the row's entries select in its own store
(`RowApartOn`), and the row writes before it goes on, as an exchange of two
places does. So a state observes a parameter in a store that some of the row's
writes have changed. This file takes what a path selects there back to the
machine's store (`walk_before`): the path selects the same, or what it
selects lies below a place written since.

A step reads words of the value it starts from: the length, the start and the
capacity of a window, and the boundaries of a segment. So the two stores need
to agree at those of each window that no such write replaced (`SameHead`).
A write of a step's own lies in a slot of a window or outside it, and so
changes none of them (`put_head`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace MidRow

open Writes PlacesAgree RegionReads PlacesSeen

variable {T : Type}

/-- The segment `i` of the value at a place, as offsets. -/
def extentAt (tc : TypeCells T) (st : Store) (q : Place) (t : T) (i : Nat) : Option (Nat × Nat) :=
  match st.get? q with
  | some (.owned v) => tc.segmentExtent t v i
  | _ => none

/-- Two stores agree at what a step reads of the window at `q`. -/
structure SameHead (tc : TypeCells T) (s s' : Store) (q : Place) : Prop where
  words : ∀ k ∈ [Layout.len, Layout.head, Layout.cap], wordAt s q k = wordAt s' q k
  extents : ∀ t, tc.segmented t = true → ∀ i, extentAt tc s q t i = extentAt tc s' q t i

theorem SameHead.descriptor {tc : TypeCells T} {s s' : Store} {q : Place} (h : SameHead tc s s' q) :
    Kernel.descriptor s q = Kernel.descriptor s' q := by
  unfold Kernel.descriptor
  rw [h.words _ List.mem_cons_self, h.words _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h.words _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]

theorem SameHead.length {tc : TypeCells T} {s s' : Store} {q : Place} (h : SameHead tc s s' q) :
    wordAt s q Layout.len = wordAt s' q Layout.len := h.words _ List.mem_cons_self

theorem SameHead.trans {tc : TypeCells T} {s s' s'' : Store} {q : Place} (h : SameHead tc s s' q)
    (h' : SameHead tc s' s'' q) : SameHead tc s s'' q :=
  ⟨fun k hk => (h.words k hk).trans (h'.words k hk), fun t ht i => (h.extents t ht i).trans (h'.extents t ht i)⟩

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

/-- A step that meets its shapes reads the same in two stores that agree at the
window it starts from. -/
theorem step_same {tc : TypeCells T} {val : Valuation} {s s' : Store} {x : Sel} {r : StepR T}
    (same : ∀ c, x = .one c → r.baseTy?.isSome = true → SameHead tc s s' c) (plain : plainStep r = true)
    (held : x.stepShaped tc val s' r = true) :
    selStep tc val s x r = selStep tc val s' x r ∧ x.stepBound tc val s r = x.stepBound tc val s' r ∧
      x.stepShaped tc val s r = x.stepShaped tc val s' r := by
  cases x with
  | elems b es => cases r <;> exact ⟨rfl, rfl, rfl⟩
  | one c =>
    cases r with
    | deref => cases plain
    | key => cases plain
    | keys => cases plain
    | field => exact ⟨rfl, rfl, rfl⟩
    | payload => exact ⟨rfl, rfl, rfl⟩
    | measure => exact ⟨rfl, rfl, rfl⟩
    | segment t i =>
      have h := same c rfl rfl
      have seg : tc.segmented t = true := by
        rw [segment_shaped] at held
        obtain ⟨_, _, held⟩ := (Option.any_eq_true _ _).1 held
        obtain ⟨_, _, held⟩ := (Option.any_eq_true _ _).1 held
        exact (Bool.and_eq_true_iff.1 held).1
      refine ⟨?_, ?_, ?_⟩
      · rw [segment_step, segment_step, h.descriptor, h.extents t seg]
      · simp only [Sel.stepBound, Sel.len?, h.length]
      · rw [segment_shaped, segment_shaped, h.descriptor, h.extents t seg]
    | segAll => exact ⟨by simp only [selStep, (same c rfl rfl).descriptor], rfl, rfl⟩
    | index => exact ⟨by simp only [selStep, (same c rfl rfl).descriptor],
        by simp only [Sel.stepBound, Sel.len?, (same c rfl rfl).length],
        by simp only [Sel.stepShaped, Sel.lenShaped, (same c rfl rfl).descriptor]⟩
    | range => exact ⟨by simp only [selStep, (same c rfl rfl).descriptor],
        by simp only [Sel.stepBound, Sel.len?, (same c rfl rfl).length],
        by simp only [Sel.stepShaped, Sel.lenShaped, (same c rfl rfl).descriptor]⟩
    | page => exact ⟨by simp only [selStep, (same c rfl rfl).descriptor],
        by simp only [Sel.stepBound, Sel.pageBound, (same c rfl rfl).length],
        by simp only [Sel.stepShaped, Sel.lenShaped, (same c rfl rfl).descriptor]⟩
    | part => exact ⟨by simp only [selStep, (same c rfl rfl).descriptor], rfl,
        by simp only [Sel.stepShaped, Sel.lenShaped, (same c rfl rfl).descriptor]⟩

theorem below_same {tc : TypeCells T} {s s' : Store} {x : Sel} (same : ∀ c, x = .one c → SameHead tc s s' c)
    (t : T) (lo hi : Nat) : x.rangeBelow tc s t lo hi = x.rangeBelow tc s' t lo hi := by
  cases x with
  | elems => rfl
  | one c => simp only [Sel.rangeBelow, (same c rfl).descriptor]

/-- A write in a slot of the window at `c`, or apart from the window, leaves
what a step reads of it. -/
theorem put_head {tc : TypeCells T} (lawful : LawfulCells tc) {s s' : Store} {c d : Place} {h : Option Held}
    (put : s.put d h = some s')
    (at_ : d.overlaps c = false ∨ ∃ j rest, d = c.below (Layout.slots :: j :: rest)) : SameHead tc s s' c := by
  rcases at_ with apart | ⟨j, rest, rfl⟩
  · refine ⟨fun k _ => ?_, fun t _ i => ?_⟩
    · unfold wordAt
      rw [get?_put_apart put (ov_apart_of_covers apart (ov_covers_refl d) (ov_covers_below c [k]))]
    · unfold extentAt
      rw [get?_put_apart put apart]
  · refine ⟨fun k hk => ?_, fun t ht i => ?_⟩
    · have ne : k ≠ Layout.slots := by
        intro e
        subst e
        exact absurd hk (by decide)
      have apart : (c.below (Layout.slots :: j :: rest)).overlaps (c.below [k]) = false := by
        cases ov : (c.below (Layout.slots :: j :: rest)).overlaps (c.below [k]) with
        | false => rfl
        | true =>
          exfalso
          rcases Bool.or_eq_true_iff.1 ov with ov | ov
          · have p : c.path ++ Layout.slots :: j :: rest <+: c.path ++ [k] := (ov_covers_iff.1 ov).2
            have p := ((List.prefix_append_right_inj _).1 p).length_le
            simp only [List.length_cons, List.length_nil] at p
            omega
          · have p : c.path ++ [k] <+: c.path ++ Layout.slots :: j :: rest := (ov_covers_iff.1 ov).2
            exact ne (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 p)).1
      unfold wordAt
      rw [get?_put_apart put apart]
    · obtain ⟨v, v', x, one, two, edit⟩ := FitEdit.put_below (List.cons_ne_nil _ _) put
      unfold extentAt
      rw [one, two]
      exact lawful.segmentExtent_setAt t ht edit i

/-- A step within its bounds and shape is so, and selects the same, in a store that
agrees at the window it starts from. -/
theorem formation_same {tc : TypeCells T} {val : Valuation} {s s' : Store} {x y : Sel} {r : StepR T}
    (same : ∀ c, x = .one c → r.baseTy?.isSome = true → SameHead tc s s' c) (plain : plainStep r = true)
    (h : formationStep tc val s' x r = some y) : formationStep tc val s x r = some y := by
  unfold formationStep at h
  split at h
  · rename_i ok
    obtain ⟨bound, shaped⟩ := Bool.and_eq_true_iff.1 ok
    obtain ⟨sel, bound', shaped'⟩ := step_same same plain shaped
    exact formed_of (bound'.trans bound) (shaped'.trans shaped) (sel.trans h)
  · cases h

/-- `formation_same` of what a step selects now. -/
theorem now_before {tc : TypeCells T} {val : Valuation} {s s' : Store} {x y : Sel} {r : StepR T} {more : Bool}
    (same : ∀ c, x = .one c → r.baseTy?.isSome = true → SameHead tc s s' c) (plain : plainStep r = true)
    (h : StepNow tc val s' more x r y) : StepNow tc val s more x r y := by
  cases r with
  | range t lo hi => exact (below_same (fun c hc => same c hc rfl) t _ _).trans h
  | part t w =>
    have h : if (more && w.oneSlot) = true then
        ∃ z, formationStep tc val s' x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val s' x (.part t w) = some y := h
    show if (more && w.oneSlot) = true then
        ∃ z, formationStep tc val s x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val s x (.part t w) = some y
    by_cases slot : (more && w.oneSlot) = true
    · rw [ite_eq_left slot] at h ⊢
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, formation_same (r := .part t w.duringCall) same rfl hz, e⟩
    · rw [ite_eq_right slot] at h ⊢
      exact formation_same same rfl h
  | _ => exact formation_same same plain h

/-! ## Along a path -/

section Path

variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {s s' : Store} {D : List Place}

/-- What the steps select now from one place lies below it. -/
theorem walk_under {st : Store} {more : Bool} {c : Place} {ts : List (StepR T)} {y : Sel} (nd : .deref ∉ ts)
    (h : WalkNow tc val st more (.one c) ts y) : ∀ e ∈ y.places, c.covers e = true := by
  intro e he
  have self : Joins.Encloses (some (.one c)) (Sel.one c).places (Sel.one c).base? :=
    ⟨fun q hq => ⟨q, Or.inl hq, ov_covers_refl q⟩, fun b hb => by cases hb⟩
  obtain ⟨a, ha, cov⟩ := (CallProof.walk_encloses nd h self).1 e he
  rw [ov_cell_one.1 ha] at cov
  exact cov

/-- The place is one of `D` or below one. -/
def Past (D : List Place) (c : Place) : Prop := ∃ d ∈ D, d.covers c = true

/-- `d` is a place of `D`, and in the store `st` a beginning of the path from
`x` leads to or below it. -/
def Met (tc : TypeCells T) (val : Valuation) (st : Store) (D : List Place) (x : Sel) (ts : List (StepR T))
    (d : Place) : Prop :=
  d ∈ D ∧ ∃ k c, WalkNow tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one c) ∧ d.covers c = true

/-- Steps that lead to a selection in the later store lead there in the
earlier one, or to below a place written since, which the path meets in the
earlier one. -/
theorem walk_before {P : Place → StepR T → Prop}
    (same : ∀ c r, P c r → r.baseTy?.isSome = true → SameHead tc s s' c) {rest : List (StepR T)} :
    ∀ {front : List (StepR T)} {x y : Sel}, (∀ r ∈ front, plainStep r = true) →
      AlongTo tc val s' (Past D) P x (front ++ rest) → HeldWalk tc val s' (!rest.isEmpty) x front y →
      (WalkNow tc val s (!rest.isEmpty) x front y ∧ AlongTo tc val s' (Past D) P y rest) ∨
        ∃ d, Met tc val s D x (front ++ rest) d ∧ ∀ e ∈ y.places, d.covers e = true := by
  intro front
  induction front with
  | nil =>
    intro x y _ along h
    have e : y = x := h
    subst e
    exact Or.inl ⟨rfl, along⟩
  | cons r front ih =>
    intro x y plain along h
    have along : AlongTo tc val s' (Past D) P x (r :: (front ++ rest)) := along
    have nd : .deref ∉ r :: front := fun hm => by
      have := plain _ hm
      cases this
    rcases along with ⟨c, rfl, d, hd, cov⟩ | ⟨here, next⟩
    · exact Or.inr ⟨d, ⟨hd, 0, c, rfl, cov⟩, fun e he => ov_covers_trans cov (walk_under nd h.now e he)⟩
    · obtain ⟨variant, z, hz, h⟩ := h
      have hz := hz
      rw [join_flag] at hz
      have step := now_before (fun c e hb => same c r (here c e) hb) (plain r List.mem_cons_self) hz
      rcases ih (fun r hr => plain r (List.mem_cons_of_mem _ hr)) (next variant z hz) h with
        ⟨h, along⟩ | ⟨d, ⟨hd, k, c, hc, at_⟩, cov⟩
      · refine Or.inl ⟨⟨z, ?_, h⟩, along⟩
        rw [← join_flag] at step
        exact step
      · refine Or.inr ⟨d, ⟨hd, k + 1, c, ⟨z, ?_, hc⟩, at_⟩, cov⟩
        rw [← cut_flag (front ++ rest) k] at step
        exact step

/-- `walk_before` of a beginning of a path. -/
theorem cut_before {P : Place → StepR T → Prop}
    (same : ∀ c r, P c r → r.baseTy?.isSome = true → SameHead tc s s' c) {ts : List (StepR T)} {x y : Sel}
    (plain : ∀ r ∈ ts, plainStep r = true) (along : AlongTo tc val s' (Past D) P x ts) (k : Nat)
    (h : HeldWalk tc val s' (!(ts.drop k).isEmpty) x (ts.take k) y) :
    (WalkNow tc val s (!(ts.drop k).isEmpty) x (ts.take k) y ∧ AlongTo tc val s' (Past D) P y (ts.drop k)) ∨
      ∃ d, Met tc val s D x ts d ∧ ∀ e ∈ y.places, d.covers e = true := by
  have key := walk_before (D := D) (val := val) same (rest := ts.drop k) (front := ts.take k) (x := x) (y := y)
  rw [List.take_append_drop] at key
  exact key (fun r hr => plain r (List.mem_of_mem_take hr)) along h

/-- `walk_before` of a whole path. -/
theorem whole_before {P : Place → StepR T → Prop}
    (same : ∀ c r, P c r → r.baseTy?.isSome = true → SameHead tc s s' c) {ts : List (StepR T)} {x y : Sel}
    (plain : ∀ r ∈ ts, plainStep r = true) (along : AlongTo tc val s' (Past D) P x ts)
    (h : HeldWalk tc val s' false x ts y) :
    WalkNow tc val s false x ts y ∨ ∃ d, Met tc val s D x ts d ∧ ∀ e ∈ y.places, d.covers e = true := by
  have key := walk_before (D := D) (val := val) same (rest := []) (front := ts) (x := x) (y := y)
  rw [List.append_nil] at key
  exact (key plain along h).imp And.left id

/-- A part of the later store lies on the path in the earlier one, or below a
place written since. -/
theorem lies_before {P : Place → StepR T → Prop}
    (same : ∀ c r, P c r → r.baseTy?.isSome = true → SameHead tc s s' c) {ts : List (StepR T)} {x : Sel}
    {support : Bool} {z : Place} (plain : ∀ r ∈ ts, plainStep r = true)
    (along : AlongTo tc val s' (Past D) P x ts) (h : Lies tc val s' x ts support z) :
    LiesOn tc val s x ts support z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  rcases h with ⟨hs, k, h⟩ | ⟨y, h, e, he, hc⟩
  · rcases cut_before same plain along k h with ⟨h, _⟩ | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inl ⟨hs, k, h⟩)
    · exact Or.inr ⟨d, hd, cov z List.mem_cons_self⟩
  · rcases whole_before same plain along h with h | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inr ⟨y, h, e, he, hc⟩)
    · exact Or.inr ⟨d, hd, ov_covers_trans (cov e he) hc⟩

/-- What lies below where the path stops in the later store lies below a place written
since that the path meets in the earlier one. -/
theorem stopped_before {P : Place → StepR T → Prop}
    (same : ∀ c r, P c r → r.baseTy?.isSome = true → SameHead tc s s' c) {ts : List (StepR T)} {x : Sel} {z : Place}
    (plain : ∀ r ∈ ts, plainStep r = true) (along : AlongTo tc val s' (Past D) P x ts)
    (h : Stopped tc val s' (Past D) x ts z) : ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  obtain ⟨k, c, h, ⟨d, hd, cov⟩, hc⟩ := h
  rcases cut_before same plain along k h with ⟨h, _⟩ | ⟨d', hd', cov'⟩
  · exact ⟨d, ⟨hd, k, c, h, cov⟩, ov_covers_trans cov hc⟩
  · exact ⟨d', hd', ov_covers_trans (cov' c List.mem_cons_self) hc⟩

end Path

end MidRow
end StateProof
end Kernel
