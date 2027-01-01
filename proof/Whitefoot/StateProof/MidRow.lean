module

public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.ViewsProof.Overlap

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
        .elems (q.run.advance a) (slotPlaces (tc.subscript t) q h c (offsets a b)) := by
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

/-! ## Along a path -/

/-- Each window a step of the path counts slots in is one `Keeps` holds of,
the path taken in the store `st`, as far as the values there hold its
variants. -/
def KeepsAlong (tc : TypeCells T) (val : Valuation) (st : Store) (Keeps : Place → Prop) :
    Sel → List (StepR T) → Prop
  | _, [] => True
  | x, r :: ts => (∀ c, x = .one c → r.baseTy?.isSome = true → Keeps c) ∧
      (tagHeld st x r → ∀ y, selStep tc val st x r = some y → KeepsAlong tc val st Keeps y ts)

theorem KeepsAlong.take {tc : TypeCells T} {val : Valuation} {st : Store} {Keeps : Place → Prop} :
    ∀ {ts : List (StepR T)} {x : Sel} (k : Nat), KeepsAlong tc val st Keeps x ts →
      KeepsAlong tc val st Keeps x (ts.take k)
  | [], _, k, _ => by
    rw [List.take_nil]
    trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: _, _, k + 1, h => ⟨h.1, fun vh y hy => KeepsAlong.take k (h.2 vh y hy)⟩

theorem KeepsAlong.split {tc : TypeCells T} {val : Valuation} {st : Store} {Keeps : Place → Prop} :
    ∀ {front ts : List (StepR T)} {x z : Sel}, KeepsAlong tc val st Keeps x (front ++ ts) →
      walkFrom tc val st (some x) front = some z → VariantsHeld tc val st x front →
      KeepsAlong tc val st Keeps x front ∧ KeepsAlong tc val st Keeps z ts
  | [], _, _, _, h, hz, _ => by
    cases hz
    exact ⟨trivial, h⟩
  | r :: front, ts, x, z, h, hz, vs => by
    rw [walk_cons] at hz
    cases hx : selStep tc val st x r with
    | none =>
      rw [hx, walk_none] at hz
      cases hz
    | some y =>
      rw [hx] at hz
      obtain ⟨one, rest⟩ := KeepsAlong.split (h.2 vs.1 y hx) hz (vs.2 y hx)
      refine ⟨⟨h.1, fun _ y' hy' => ?_⟩, rest⟩
      rw [hx] at hy'
      cases hy'
      exact one

/-- The window at `c` is as it was, or below a place of `D`. -/
def Kept (tc : TypeCells T) (s s' : Store) (D : List Place) (c : Place) : Prop :=
  SameHead tc s s' c ∨ ∃ d ∈ D, d.covers c = true

theorem KeepsAlong.kept {tc : TypeCells T} {val : Valuation} {s t : Store} {D : List Place} :
    ∀ {ts : List (StepR T)} {x : Sel}, KeepsAlong tc val t (SameHead tc s t) x ts →
      KeepsAlong tc val t (Kept tc s t D) x ts
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨fun c hc hb => Or.inl (h.1 c hc hb), fun vh y hy => KeepsAlong.kept (h.2 vh y hy)⟩

theorem variants_front {tc : TypeCells T} {val : Valuation} {st : Store} :
    ∀ {front ts : List (StepR T)} {x : Sel}, VariantsHeld tc val st x (front ++ ts) → VariantsHeld tc val st x front
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, fun y hy => variants_front (h.2 y hy)⟩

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

omit [DecidableEq T] in
/-- What a range of a selection holds below the length lies below what the
selection holds. -/
theorem below_under {st : Store} {x y : Sel} {t : T} {lo hi : Nat} (h : x.rangeBelow tc st t lo hi = some y)
    {q : Place} (hq : ∀ e ∈ x.places, q.covers e = true) : ∀ e ∈ y.places, q.covers e = true := by
  intro e he
  cases x with
  | one c =>
    obtain ⟨⟨n, h', c'⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    have h : (if !tc.segmented t && decide (n ≤ c') then
        some (Sel.elems (c.run.advance lo) (slotPlaces (tc.subscript t) c h' c' (offsets lo (min hi n)))) else none) = some y := h
    by_cases ok : (!tc.segmented t && decide (n ≤ c')) = true
    · rw [ite_eq_left ok] at h
      cases h
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      exact ov_covers_trans (hq c List.mem_cons_self) (ov_covers_below _ _)
    · rw [ite_eq_right ok] at h
      cases h
  | elems b es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · cases h
      exact hq e (List.mem_of_mem_drop (List.mem_of_mem_take he))

/-- `d` is a place of `D`, and in the store `st` a beginning of the path from
`x` leads to or below it. -/
def Met (tc : TypeCells T) (val : Valuation) (st : Store) (D : List Place) (x : Sel) (ts : List (StepR T))
    (d : Place) : Prop :=
  d ∈ D ∧ ∃ k c, StandsFrom tc val st x (ts.take k) (.one c) ∧ d.covers c = true

theorem Met.front {st : Store} {x : Sel} {ts : List (StepR T)} {d : Place} {n : Nat}
    (h : Met tc val st D x (ts.take n) d) : Met tc val st D x ts d := by
  obtain ⟨hd, k, c, hc, cov⟩ := h
  rw [List.take_take] at hc
  exact ⟨hd, _, c, hc, cov⟩

theorem Met.append {st : Store} {x : Sel} {ts more : List (StepR T)} {d : Place} (h : Met tc val st D x ts d) :
    Met tc val st D x (ts ++ more) d := by
  refine Met.front (n := ts.length) ?_
  rw [List.take_left]
  exact h

/-- Steps that lead to a selection in the later store lead there in the
earlier one, or to below a place written since, which the path meets in the
earlier one. -/
theorem stands_before :
    ∀ {ts : List (StepR T)} {x y : Sel}, (∀ r ∈ ts, plainStep r = true) →
      KeepsAlong tc val s' (Kept tc s s' D) x ts → VariantsHeld tc val s' x ts → StandsFrom tc val s' x ts y →
      StandsFrom tc val s x ts y ∨ ∃ d, Met tc val s D x ts d ∧ ∀ e ∈ y.places, d.covers e = true := by
  intro ts
  induction ts with
  | nil => exact fun _ _ _ h => Or.inl h
  | cons r ts ih =>
    intro x y plain agree vs h
    have nd : .deref ∉ r :: ts := fun hm => by
      have := plain _ hm
      cases this
    have go : (∀ c, x = .one c → r.baseTy?.isSome = true → SameHead tc s s' c) →
        StandsFrom tc val s x (r :: ts) y ∨ ∃ d, Met tc val s D x (r :: ts) d ∧ ∀ e ∈ y.places, d.covers e = true := by
      intro same
      obtain ⟨held, walk⟩ := h
      simp only [stepsHeld, Bool.and_eq_true] at held
      obtain ⟨sel, bound, shaped⟩ := step_same same (plain r List.mem_cons_self) held.1.2
      rw [walk_cons] at walk
      cases hx : selStep tc val s' x r with
      | none =>
        rw [hx, walk_none] at walk
        cases walk
      | some z =>
        rw [hx] at walk held
        rcases ih (fun r hr => plain r (List.mem_cons_of_mem _ hr)) (agree.2 vs.1 z hx) (vs.2 z hx)
          ⟨held.2, walk⟩ with h | ⟨d, ⟨hd, k, c, hc, at_⟩, cov⟩
        · exact Or.inl (h.cons (bound.trans held.1.1) (shaped.trans held.1.2) (sel.trans hx))
        · exact Or.inr ⟨d, ⟨hd, k + 1, c, hc.cons (bound.trans held.1.1) (shaped.trans held.1.2) (sel.trans hx), at_⟩,
            cov⟩
    cases x with
    | elems b es => exact go fun c hc => by cases hc
    | one c =>
      cases base : r.baseTy?.isSome with
      | false => exact go fun _ _ hb => absurd (base.symm.trans hb) Bool.false_ne_true
      | true =>
        rcases agree.1 c rfl base with same | ⟨d, hd, cov⟩
        · exact go fun c' hc _ => by cases hc; exact same
        · exact Or.inr ⟨d, ⟨hd, 0, c, ⟨rfl, rfl⟩, cov⟩, fun e he => ov_covers_trans cov (stands_under nd h e he)⟩

/-- `stands_before` of what a path selects now, a range at its end cut at the
present length. -/
theorem selects_before {ts : List (StepR T)} {x y : Sel} (plain : ∀ r ∈ ts, plainStep r = true)
    (agree : KeepsAlong tc val s' (Kept tc s s' D) x ts) (vs : VariantsHeld tc val s' x ts)
    (h : SelectsNow tc val s' x ts y) :
    SelectsNow tc val s x ts y ∨ ∃ d, Met tc val s D x ts d ∧ ∀ e ∈ y.places, d.covers e = true := by
  rcases h with h | ⟨front, t, lo, hi, z, rfl, h, hy⟩
  · exact (stands_before plain agree vs h).imp Or.inl id
  · have vs := variants_front vs
    obtain ⟨along, last⟩ := agree.split h.2 vs
    rcases stands_before (fun r hr => plain r (List.mem_append.2 (Or.inl hr))) along vs h with h | ⟨d, hd, cov⟩
    · have go : (∀ c, z = .one c → SameHead tc s s' c) →
          SelectsNow tc val s x (front ++ [.range t lo hi]) y ∨
            ∃ d, Met tc val s D x (front ++ [.range t lo hi]) d ∧ ∀ e ∈ y.places, d.covers e = true :=
        fun same => Or.inl (Or.inr ⟨front, t, lo, hi, z, rfl, h, (below_same same t _ _).trans hy⟩)
      cases z with
      | elems b es => exact go fun c hc => by cases hc
      | one c =>
        rcases last.1 c rfl rfl with same | ⟨d, hd, cov⟩
        · exact go fun c' hc => by cases hc; exact same
        · refine Or.inr ⟨d, ⟨hd, front.length, c, by rw [List.take_left]; exact h, cov⟩, below_under hy fun e he => ?_⟩
          rw [List.mem_singleton.1 he]
          exact cov
    · exact Or.inr ⟨d, hd.append, below_under hy cov⟩

/-- A part of the later store lies on the path in the earlier one, or below a
place written since. -/
theorem lies_before {ts : List (StepR T)} {x : Sel} {support : Bool} {z : Place}
    (plain : ∀ r ∈ ts, plainStep r = true) (agree : KeepsAlong tc val s' (Kept tc s s' D) x ts)
    (h : Lies tc val s' x ts support z) :
    LiesOn tc val s x ts support z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  rcases h with ⟨hs, k, h, vs⟩ | ⟨y, h, vs, e, he, hc⟩
  · rcases stands_before (fun r hr => plain r (List.mem_of_mem_take hr)) (agree.take k) vs h with h | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inl ⟨hs, k, h⟩)
    · exact Or.inr ⟨d, hd.front, cov z List.mem_cons_self⟩
  · rcases selects_before plain agree vs h with h | ⟨d, hd, cov⟩
    · exact Or.inl (Or.inr ⟨y, h, e, he, hc⟩)
    · exact Or.inr ⟨d, hd, ov_covers_trans (cov e he) hc⟩

end Path

end MidRow
end StateProof
end Kernel
