module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.StateProof.TypedPath

/-!
# A place chapter 9 selects is one the state's row names

`PlacesSeen` takes each part a state observes to chapter 9's path. This file goes
the other way, for a region that ends where the path does (`Ends`): each place
the path selects is one the region observes (`seen_reaches`, `run_reaches`), where
the write goes at or below it. A path that goes on below a window's `last` or `next`
is followed in the slot of one store or in each a call reaches (`SelectsAt`), and the
second asks that the region is read so too (`Wide`). So the places a state gives the region
(`RowRegion.places`) cover the write (`row_covers`), which is what a write is
attributed to a row by (`attributedWrite`).

Nothing is asked of the type of the referent as a whole, since a row may have
written part of it already: a window the path passes has its shape (`FitsAlong`),
and the parts the state observes are typed.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace RowPlaces

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath CallWrites

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {val : Valuation} {st : Store}
  {Fit : T → Owned → Prop} {idx : String → Option Int}

theorem elements_untyped (i : String → Option Int) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (h : σ.element ty = none) :
    observePath σ i [] base ty w true = [{ path := base, typed := false }] := by
  cases w with
  | none => exact observe_elements_none i base ty
  | some a =>
    first
      | simp [observePath, h]
      | (unfold observePath; simp [h])
      | (unfold observePath; split <;> simp_all)

/-! ## An observation that ends where a path does -/

theorem offsets_one (s : ObservationStep) : 0 < (observedOffsets s).length := by
  cases s <;> exact Nat.succ_pos _

theorem offsets_nil {o : ObservationPath} (h : (o.flatMap observedOffsets).length = 0) : o = [] := by
  cases o with
  | nil => rfl
  | cons s o =>
    rw [List.flatMap_cons, List.length_append] at h
    have := offsets_one s
    omega

/-- The path ends where the observation does, or at a measure. -/
def Ends (o : ObservationPath) (ts : List (StepR T)) : Prop :=
  ((o.flatMap observedOffsets).length = ts.length ∧ ∀ m, StepR.measure m ∉ ts) ∨ ∃ m, StepR.measure m ∈ ts

theorem whole_ends {o : ObservationPath} {ts : List (StepR T)} (h : Whole o ts) : Ends o ts := Or.inl ⟨h.1, h.2.1⟩

theorem ends_tail {s : ObservationStep} {o : ObservationPath} {front ts : List (StepR T)}
    (long : (observedOffsets s).length = front.length) (no : ∀ m, StepR.measure m ∉ front) (h : Ends (s :: o) (front ++ ts)) :
    Ends o ts := by
  rcases h with ⟨len, none_⟩ | ⟨m, hm⟩
  · refine Or.inl ⟨?_, fun m hm => none_ m (List.mem_append_right _ hm)⟩
    rw [List.flatMap_cons, List.length_append, List.length_append] at len
    omega
  · rcases List.mem_append.1 hm with hm | hm
    · exact absurd hm (no m)
    · exact Or.inr ⟨m, hm⟩

theorem ends_one {s : ObservationStep} {o : ObservationPath} {r : StepR T} {ts : List (StepR T)}
    (long : (observedOffsets s).length = 1) (no : ∀ m, r ≠ .measure m) (h : Ends (s :: o) (r :: ts)) : Ends o ts :=
  ends_tail (front := [r]) long (fun m hm => no m (List.mem_singleton.1 hm).symm) h

theorem offsets_tail {s : ObservationStep} {o : ObservationPath}
    (h : ∀ z, some z ∈ (s :: o).flatMap observedOffsets → ∃ k : Nat, z = (k : Int)) :
    ∀ z, some z ∈ o.flatMap observedOffsets → ∃ k : Nat, z = (k : Int) :=
  fun z hz => h z (by rw [List.flatMap_cons]; exact List.mem_append_right _ hz)

/-- No selection of an observation reads a window's `last` or `next` as the one slot it is
in one store. A row read as a call reaches it has none (`RowRegion.reached`). -/
def Wide (o : ObservationPath) : Prop :=
  ∀ w : WinPart, w.oneSlot = true → ∀ picks, ObservationStep.group (.window (partWord w)) picks ∉ o

theorem wide_tail {s : ObservationStep} {o : ObservationPath} (h : Wide (s :: o)) : Wide o :=
  fun w one picks hm => h w one picks (List.mem_cons_of_mem _ hm)

theorem ranges_measure {rs : List (StepR T)} (ranges : RangesOnly rs) (m : Nat) : StepR.measure m ∉ rs := by
  intro hm
  obtain ⟨_, _, _, e⟩ := ranges _ hm
  cases e

theorem narrows_ranges {picks rest : List (RunPick (Option Int))} {rs : List (StepR T)} (n : Narrows val picks rs rest) :
    RangesOnly rs := by
  induction n with
  | nil => intro s hs; cases hs
  | within _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, _, _, rfl⟩
    · exact ih s hs

theorem narrows_mem {picks rest : List (RunPick (Option Int))} {rs : List (StepR T)} (n : Narrows val picks rs rest) :
    ∀ x ∈ rest, x ∈ picks := by
  induction n with
  | nil => exact fun _ hx => hx
  | within _ _ _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

theorem narrows_length {picks rest : List (RunPick (Option Int))} {rs : List (StepR T)} (n : Narrows val picks rs rest) :
    picks.length = rs.length + rest.length := by
  induction n with
  | nil => exact (Nat.zero_add _).symm
  | within _ _ _ ih =>
    rw [List.length_cons, List.length_cons, ih]
    omega

theorem offsets_group (sel : SRowSelection) (picks : List (RunPick (Option Int))) :
    (observedOffsets (.group sel picks)).length = picks.length + 1 := by
  show (_ :: List.map _ picks).length = _
  rw [List.length_cons, List.length_map]

theorem offset_at {sel : SRowSelection} {picks : List (RunPick (Option Int))} {z : Int}
    (h : RunPick.at (some z) ∈ picks) : some z ∈ observedOffsets (.group sel picks) := by
  unfold observedOffsets
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h, rfl⟩)

theorem group_step {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r) :
    ∀ m, r ≠ .measure m := by
  cases seen <;> exact fun _ e => by cases e

/-! ## The parts at an end -/

/-- A whole value is one part, at the place it is observed at. -/
theorem whole_part (base : Path) (t : σ.Ty) (w : Option Owned) :
    ∃ x ∈ observePath σ idx [] base t w false, x.support = false ∧ x.path = base :=
  ⟨{ path := base, value := w, typed := w.all fun x => typedHeld σ (.owned x) t },
    by rw [observe_nil]; exact List.mem_singleton.2 rfl, rfl, rfl⟩

/-- What a subscript below the length observes: its element, after support. -/
theorem index_found {b : T} {t u : σ.Ty} (alike : SlotsAlike σ tc Fit b t u) (plain : tc.segmented b = false)
    {p : Place} {a : Owned} (ha : ownedAt st p = some a) (fit : Fit b a) {n d c : Nat}
    (wn : wordIn a Layout.len = some n) (wh : wordIn a Layout.head = some d) (wc : wordIn a Layout.cap = some c)
    {j : Nat} (inside : j < n) (o : ObservationPath) (base : Path) :
    observePath σ idx (.index ((j : Nat) : Int) :: o) base t (some a) false =
      slotWords σ base t a ((j : Nat) : Int) ++
        ({ absentPart base with number := some (Int.ofNat ((tc.subscript b).slot d c j)) } ::
          observePath σ idx o (base ++ Layout.slotPath ((tc.subscript b).slot d c j)) u
            (ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot d c j)))) false) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (alike.found plain a n d c fit wn wh wc j inside)
  obtain ⟨i, hi, _, e⟩ := alike.slot plain a n d c fit wn wh wc _ _ hk
  have same : i = j := by omega
  subst same
  subst e
  have value : a.at? (Layout.slotPath ((tc.subscript b).slot d c i)) =
      ownedAt st (p.below (Layout.slotPath ((tc.subscript b).slot d c i))) := (owned_below ha _).symm
  rw [observe_index idx _ o base t u a alike.element, hk]
  simp only [slot_at alike.toWindowAlike, value]

/-! ## The places of a path -/

theorem shaped_words {p : Place} {b : T} (h : (Sel.one p).lenShaped tc st b = true) :
    ∃ n d c, descriptor st p = some (n, d, c) := by
  have h' : (!tc.segmented b && (descriptor st p).any fun (n, _, c) => decide (n ≤ c)) = true := h
  obtain ⟨⟨n, d, c⟩, hd, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 h').2
  exact ⟨n, d, c, hd⟩

/-- One of the slots a step selects, as a place below the window. -/
theorem slot_of {p e : Place} {sub : Subscript} {d c : Nat} {offs : List Nat}
    (h : e ∈ (Sel.elems p.run (slotPlaces sub p d c offs)).places) :
    ∃ j ∈ offs, e = p.below (Layout.slotPath (sub.slot d c j)) := by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 h
  exact ⟨j, hj, e.symm⟩

theorem there_of {p : Place} {w : Nat × Nat × Nat} (h : descriptor st p = some w) : ∃ a, ownedAt st p = some a := by
  cases ha : ownedAt st p with
  | some a => exact ⟨a, rfl⟩
  | none =>
    unfold descriptor at h
    rw [word_none ha, word_none ha, word_none ha] at h
    cases h

/-- A step that selects within its bounds and shape. -/
theorem formed_all {x y : Sel} {r : StepR T} (h : formationStep tc val st x r = some y) :
    x.stepBound tc val st r = true ∧ x.stepShaped tc val st r = true ∧ selStep tc val st x r = some y := by
  unfold formationStep at h
  split at h
  · rename_i ok
    have ok := Bool.and_eq_true_iff.1 ok
    exact ⟨ok.1, ok.2, h⟩
  · cases h

/-- The window a selection of slots is taken from is there. -/
theorem group_there {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r)
    {p : Place} {y : Sel} (step : StepNow tc val st false (.one p) r y) : ∃ a, ownedAt st p = some a := by
  cases hd : descriptor st p with
  | some w => exact there_of hd
  | none =>
    exfalso
    cases seen with
    | @interval lo hi b l h =>
      have step : (Sel.one p).rangeBelow tc st b (val l) (val h) = some y := step
      simp [Sel.rangeBelow, hd] at step
    | @page x b s =>
      have step := formed_sel (show formationStep tc val st (.one p) (.page b s) = some y from step)
      simp [selStep, hd] at step
    | @segment x b s =>
      have step := formed_sel (show formationStep tc val st (.one p) (.segment b s) = some y from step)
      cases hg : st.get? p with
      | none => simp [selStep, hg] at step
      | some v => cases v <;> simp [selStep, hg, hd] at step
    | @window b w =>
      have step := formed_sel (alone_part.1 step)
      simp [selStep, hd] at step

/-- A part of a window is formed wherever another part of it is. -/
theorem part_formed {p : Place} {b : T} {w : WinPart} {y : Sel}
    (h : formationStep tc val st (.one p) (.part b w) = some y) (w' : WinPart) :
    ∃ y', formationStep tc val st (.one p) (.part b w') = some y' := by
  obtain ⟨_, shaped, _⟩ := formed_all h
  have shaped : (Sel.one p).lenShaped tc st b = true := shaped
  obtain ⟨n, d, c, hd⟩ := shaped_words shaped
  have sel : selStep tc val st (.one p) (.part b w') =
      some (.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w' n c))) := by
    simp only [selStep, hd, Option.map_some]
  exact ⟨_, formed_of rfl shaped sel⟩

/-! ### A walk by its listed steps -/

section Listed

variable {call more : Bool} {x y z : Sel} {r : StepR T}

/-- A step of an ordered run, or the last of a path, selects what it selects where it
stands alone. -/
theorem at_run (front : r.ordered = true ∨ more = false) (h : y ∈ stepsAt tc val st call more x r) :
    StepNow tc val st false x r y := by
  cases r with
  | part t w =>
    have alone : (more && w.oneSlot) = false := by
      rcases front with front | front
      · have one : w.oneSlot = false := by simpa [StepR.ordered] using front
        rw [one, Bool.and_false]
      · rw [front, Bool.false_and]
    have h : y ∈ (if (more && w.oneSlot) = true then
        (formationStep tc val st x (.part t (if call then w.duringCall else w))).toList.flatMap fun z =>
          z.places.map Sel.one
      else (formationStep tc val st x (.part t w)).toList) := h
    rw [alone, ite_eq_right Bool.false_ne_true] at h
    exact alone_part.2 (Option.mem_toList.1 h)
  | _ => exact Option.mem_toList.1 h

/-- A path that goes on below a window's `last` or `next` does so from one of its slots. -/
theorem at_slot {b : T} {w : WinPart} (one : w.oneSlot = true) (h : y ∈ stepsAt tc val st call true x (.part b w)) :
    ∃ z, formationStep tc val st x (.part b (if call then w.duringCall else w)) = some z ∧
      ∃ e ∈ z.places, y = .one e := by
  have h : y ∈ (if (true && w.oneSlot) = true then
      (formationStep tc val st x (.part b (if call then w.duringCall else w))).toList.flatMap fun z =>
        z.places.map Sel.one
    else (formationStep tc val st x (.part b w)).toList) := h
  rw [one, ite_eq_left (show (true && true) = true from rfl)] at h
  obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 h
  obtain ⟨e, he, eq⟩ := List.mem_map.1 hy
  exact ⟨z, Option.mem_toList.1 hz, e, he, eq.symm⟩

/-- A step taken of a window selects there where it stands alone, whatever follows it. -/
theorem group_formed {t u : σ.Ty} {sel : SRowSelection} (seen : GroupSeen σ tc Fit idx val t u sel r) {p : Place}
    (h : y ∈ stepsAt tc val st call more (.one p) r) : ∃ y', StepNow tc val st false (.one p) r y' := by
  cases seen with
  | @window b w =>
    by_cases front : (StepR.part b w).ordered = true ∨ more = false
    · exact ⟨y, at_run front h⟩
    · have one : w.oneSlot = true := by
        cases one : w.oneSlot with
        | true => rfl
        | false => exact absurd (Or.inl (show (!w.oneSlot) = true by simp [one])) front
      have on : more = true := by
        cases more with
        | true => rfl
        | false => exact absurd (Or.inr rfl) front
      subst on
      obtain ⟨_, hz, _⟩ := at_slot one h
      obtain ⟨y', hy'⟩ := part_formed hz w
      exact ⟨y', alone_part.2 hy'⟩
  | _ => exact ⟨y, at_run (Or.inl rfl) h⟩

/-- What a step selects in one store is among what it selects during a call. -/
theorem step_during (h : y ∈ stepsAt tc val st call more x r) : StepNow tc val st more x r y := by
  cases r with
  | part b w =>
    by_cases front : (StepR.part b w).ordered = true ∨ more = false
    · exact now_ordered front (at_run front h)
    · have one : w.oneSlot = true := by
        cases one : w.oneSlot with
        | true => rfl
        | false => exact absurd (Or.inl (show (!w.oneSlot) = true by simp [one])) front
      have on : more = true := by
        cases more with
        | true => rfl
        | false => exact absurd (Or.inr rfl) front
      subst on
      obtain ⟨z, hz, e, he, rfl⟩ := at_slot one h
      cases call with
      | true => exact now_slot one hz he
      | false =>
        cases x with
        | one p =>
          obtain ⟨z', hz', he'⟩ := part_reached (show formationStep tc val st (.one p) (.part b w) = some z from hz) he
          exact now_slot one hz' he'
        | elems q es =>
          have bad : (none : Option Sel) = some z := formed_sel hz
          cases bad
  | _ => exact Option.mem_toList.1 h

theorem held_during : ∀ {ts : List (StepR T)} {x : Sel}, SelectsAt tc val st call more x ts y →
    HeldWalk tc val st more x ts y
  | [], _, h => h
  | _ :: _, _, ⟨tag, z, hz, rest⟩ => ⟨tag, z, step_during hz, held_during rest⟩

theorem held_split {bs : List (StepR T)} : ∀ {as : List (StepR T)} {x : Sel},
    SelectsAt tc val st call more x (as ++ bs) z →
      ∃ y, SelectsAt tc val st call (more || !bs.isEmpty) x as y ∧ SelectsAt tc val st call more y bs z
  | [], x, walk => ⟨x, rfl, walk⟩
  | a :: as, x, ⟨tag, q, here, rest⟩ => by
    obtain ⟨y, one, two⟩ := held_split rest
    refine ⟨y, ⟨tag, q, ?_, one⟩, two⟩
    have flag : (more || !(as ++ bs).isEmpty) = ((more || !bs.isEmpty) || !as.isEmpty) := by
      cases as <;> cases bs <;> cases more <;> rfl
    rw [← flag]
    exact here

/-- Ranges select one run, in one store and during a call. -/
theorem ranges_one {m m' : Bool} {y' : Sel} : ∀ {rs : List (StepR T)} {x : Sel}, RangesOnly rs →
    SelectsAt tc val st call m x rs y → HeldWalk tc val st m' x rs y' → y = y'
  | [], x, _, h, h' => (show y = x from h).trans (show y' = x from h').symm
  | r :: rs, x, ranges, ⟨_, q, hq, h⟩, ⟨_, q', hq', h'⟩ => by
    obtain ⟨t, lo, hi, rfl⟩ := ranges r List.mem_cons_self
    have one : x.rangeBelow tc st t (val lo) (val hi) = some q := Option.mem_toList.1 hq
    have two : x.rangeBelow tc st t (val lo) (val hi) = some q' := hq'
    have same : q = q' := Option.some.inj (one.symm.trans two)
    subst same
    exact ranges_one (fun s hs => ranges s (List.mem_cons_of_mem _ hs)) h h'

/-- A subscript of a run selects the element at its own offset. -/
theorem index_at {b : RunBase} {es : List Place} {c : T} {s : Sym}
    (h : y ∈ stepsAt tc val st call more (.elems b es) (.index c s)) : ∃ e, es[val s]? = some e ∧ y = .one e := by
  have sel := formed_sel (show formationStep tc val st (.elems b es) (.index c s) = some y from Option.mem_toList.1 h)
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 (show es[val s]?.map Sel.one = some y from sel)
  exact ⟨e, he, eq.symm⟩

/-- Each window of the rest of a path fits. -/
theorem fits_rest {Fit : T → Owned → Prop} {ts : List (StepR T)} : ∀ {rs : List (StepR T)} {x : Sel},
    FitsAlong tc val st Fit x (rs ++ ts) → HeldWalk tc val st (!ts.isEmpty) x rs y → FitsAlong tc val st Fit y ts
  | [], x, fits, h => by
    have e : y = x := h
    rw [e]
    exact fits
  | r :: rs, x, fits, ⟨tag, q, hq, h⟩ => by
    rw [join_flag] at hq
    exact fits_rest (fits.2 tag q hq) h

end Listed

theorem tracked_back {ks : List Nat} {es : List Place} {P : Nat → Option Place} (track : Tracks ks es P) {e : Place}
    (he : e ∈ es) : ∃ k ∈ ks, P k = some e := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  rw [track i] at hi
  obtain ⟨k, hk, at_⟩ := Option.bind_eq_some_iff.1 hi
  exact ⟨k, List.mem_of_getElem? hk, at_⟩

/-- The elements a range selects below the length, by the offsets its ends give. -/
theorem interval_tracks (p : Place) (f : Nat → Nat) (lo hi n : Nat) :
    Tracks (List.range' lo (hi - lo)) ((offsets lo (min hi n)).map fun j => p.below (Layout.slotPath (f j)))
      fun j => if j < n then some (p.below (Layout.slotPath (f j))) else none := by
  intro m
  rw [List.getElem?_map, offsets_range, range_at, range_at]
  by_cases first : m < min hi n - lo
  · have second : m < hi - lo := by omega
    have inN : lo + m < n := by omega
    rw [ite_eq_left first, ite_eq_left second]
    exact (ite_eq_left inN).symm
  · rw [ite_eq_right first]
    by_cases second : m < hi - lo
    · have outN : ¬ lo + m < n := by omega
      rw [ite_eq_left second]
      exact (ite_eq_right outN).symm
    · simp only [ite_eq_right second, Option.map_none, Option.bind_none]

/-- The elements a range of a run selects, by the offsets its ends give. -/
theorem run_tracks (es : List Place) (lo hi : Nat) :
    Tracks (List.range' lo (hi - lo)) ((es.drop lo).take (hi - lo)) fun k => es[k]? := by
  intro i
  rw [List.getElem?_take, List.getElem?_drop, range_at]
  by_cases inside : i < hi - lo
  · simp only [ite_eq_left inside, Option.bind_some]
  · simp only [ite_eq_right inside, Option.bind_none]

/-- What chapter 9's step selects of a window, a selection of slots observes: the picks
leave some of its elements, and below each the observation goes on. -/
theorem group_kept {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r)
    {p : Place} {a : Owned} (ha : ownedAt st p = some a) (fit : ∀ b, r.baseTy? = some b → Fit b a) {y : Sel}
    (step : StepNow tc val st false (.one p) r y) (base : Path) (picks : List (RunPick (Option Int)))
    (o : ObservationPath)
    (typed : ∀ x ∈ observePath σ idx (.group sel picks :: o) base t (some a) false, x.typed = true) :
    ∃ (ks : List Nat) (es : List Place) (P : Nat → Option Place) (out : List Nat × Option Nat),
      y = .elems p.run es ∧ Tracks ks es P ∧ pickRun picks ks = some out ∧
      markPart base out ∈ observePath σ idx (.group sel picks :: o) base t (some a) false ∧
      ∀ k ∈ out.1, ∀ e, P k = some e → ∃ q, e = p.below q ∧
        ∀ x ∈ observePath σ idx o (base ++ q) u (ownedAt st e) false,
          x ∈ observePath σ idx (.group sel picks :: o) base t (some a) false := by
  have slots : ∀ {b : T} {d c : Nat} {offs : List Nat}, WindowAlike σ tc Fit b t u → (∀ lo hi, sel ≠ .interval lo hi) →
      (∀ ks, σ.rowSlots t a sel idx = some ks → ks = offs.map ((tc.subscript b).slot d c)) →
      y = .elems p.run (slotPlaces (tc.subscript b) p d c offs) →
      ∃ (ks : List Nat) (es : List Place) (P : Nat → Option Place) (out : List Nat × Option Nat),
        y = .elems p.run es ∧ Tracks ks es P ∧ pickRun picks ks = some out ∧
        markPart base out ∈ observePath σ idx (.group sel picks :: o) base t (some a) false ∧
        ∀ k ∈ out.1, ∀ e, P k = some e → ∃ q, e = p.below q ∧
          ∀ x ∈ observePath σ idx o (base ++ q) u (ownedAt st e) false,
            x ∈ observePath σ idx (.group sel picks :: o) base t (some a) false := by
    intro b d c offs alike hs named hy
    rw [observe_group idx sel picks o base t a hs] at typed
    obtain ⟨ks, hks⟩ : ∃ ks, σ.rowSlots t a sel idx = some ks := by
      cases h : σ.rowSlots t a sel idx with
      | none =>
        rw [h] at typed
        exact absurd (typed { absentPart base with typed := false }
          (List.mem_append_right _ (List.mem_singleton.2 rfl))) Bool.false_ne_true
      | some ks => exact ⟨ks, rfl⟩
    have eq := named ks hks
    subst eq
    obtain ⟨out, hp⟩ : ∃ out, pickRun picks (offs.map ((tc.subscript b).slot d c)) = some out := by
      cases h : pickRun picks (offs.map ((tc.subscript b).slot d c)) with
      | none =>
        rw [hks, Option.bind_some, h] at typed
        exact absurd (typed { absentPart base with typed := false }
          (List.mem_append_right _ (List.mem_singleton.2 rfl))) Bool.false_ne_true
      | some out => exact ⟨out, rfl⟩
    rw [observe_group idx sel picks o base t a hs, hks, Option.bind_some, hp]
    refine ⟨_, _, fun k => some (p.below (Layout.slotPath k)), out, hy, places_at p ((tc.subscript b).slot d c) offs, hp,
      List.mem_append_right _ List.mem_cons_self, fun k hk e at_ => ?_⟩
    obtain rfl := Option.some.inj at_
    refine ⟨Layout.slotPath k, rfl, fun x hx => List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨k, hk, ?_⟩))⟩
    rw [stored_whole idx o base t u a k alike.element, slot_at alike]
    rw [owned_below ha] at hx
    exact List.mem_cons_of_mem _ hx
  cases seen with
  | @interval lo hi b l h plain hl hh he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, le⟩ := he.words a fit
    have hdesc := PlacesSeen.described ha wn wh wc
    have cut : (Sel.one p).rangeBelow tc st b (val l) (val h) =
        some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets (val l) (min (val h) n)))) := by
      simp only [Sel.rangeBelow, hdesc, Option.bind_some, plain, le plain, Bool.not_false, Bool.true_and,
        decide_true, ↓reduceIte]
    have hy : y = _ := Option.some.inj ((show (Sel.one p).rangeBelow tc st b (val l) (val h) = some y from step).symm.trans cut)
    have offs := interval_offsets (idx := idx) (val := val) (pos := fun x s => idx x = some ((val s : Nat) : Int))
      (fun _ _ e => e) hl hh
    rw [observe_interval, offs, Option.bind_some] at typed ⊢
    obtain ⟨out, hp⟩ : ∃ out, pickRun picks (List.range' (val l) (val h - val l)) = some out := by
      cases h' : pickRun picks (List.range' (val l) (val h - val l)) with
      | none =>
        rw [h'] at typed
        exact absurd (typed { absentPart base with typed := false } (List.mem_singleton.2 rfl)) Bool.false_ne_true
      | some out => exact ⟨out, rfl⟩
    rw [hp]
    refine ⟨_, _, _, out, hy, interval_tracks p ((tc.subscript b).slot d c) (val l) (val h) n, hp, List.mem_cons_self,
      fun k hk e at_ => ?_⟩
    by_cases inside : k < n
    · have at_ : (if k < n then some (p.below (Layout.slotPath ((tc.subscript b).slot d c k))) else none) = some e := at_
      rw [ite_eq_left inside] at at_
      obtain rfl := Option.some.inj at_
      refine ⟨_, rfl, fun x hx => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk, ?_⟩)⟩
      show x ∈ observePath σ idx (.index ((k : Nat) : Int) :: o) base t (some a) false
      rw [index_found (idx := idx) he plain ha fit wn wh wc inside o base]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    · have at_ : (if k < n then some (p.below (Layout.slotPath ((tc.subscript b).slot d c k))) else none) = some e := at_
      rw [ite_eq_right inside] at at_
      cases at_
  | @page x b s plain hs he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, _⟩ := he.words a fit
    have hdesc := PlacesSeen.described ha wn wh wc
    have step := formed_sel (show formationStep tc val st (.one p) (.page b s) = some y from step)
    have sel : selStep tc val st (.one p) (.page b s) = some (.elems p.run (slotPlaces (tc.subscript b) p d c
        (offsets (val s * tc.pageSize b) (min ((val s + 1) * tc.pageSize b) n)))) := by
      simp only [selStep, hdesc, Option.map_some]
    exact slots he.toWindowAlike (fun _ _ e => by cases e)
      (fun ks hks => (he.page plain a n d c fit wn wh wc x idx (val s) ks hs hks).2)
      (Option.some.inj (step.symm.trans sel))
  | @segment x b s runs hs he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, _⟩ := he.words a fit
    have hdesc := PlacesSeen.described ha wn wh wc
    have got := held_of_owned ha
    obtain ⟨bound, _, step⟩ := formed_all (show formationStep tc val st (.one p) (.segment b s) = some y from step)
    have below : val s < n := by
      have bound' : ((Sel.one p).len? st).any (fun n => decide (val s < n)) = true := bound
      rw [length_of ha wn] at bound'
      exact of_decide_eq_true bound'
    cases extent : tc.segmentExtent b a (val s) with
    | none =>
      simp only [selStep, got, hdesc, extent, Option.map_none] at step
      cases step
    | some w =>
      have sel : selStep tc val st (.one p) (.segment b s) =
          some (.elems p.run (slotPlaces (tc.subscript b) p d c (offsets w.1 w.2))) := by
        simp only [selStep, got, hdesc, extent, Option.map_some]
      refine slots he.toWindowAlike (fun _ _ e => by cases e) (fun ks hks => ?_) (Option.some.inj (step.symm.trans sel))
      rcases he.segment runs a n d c fit wn wh wc x idx (val s) ks hs hks with
        ⟨past, _⟩ | ⟨_, lo, hi, ext, _, _, eq⟩
      · omega
      · rw [extent] at ext
        cases ext
        exact eq
  | @window b w plain he =>
    have fit := fit b rfl
    obtain ⟨n, d, c, wn, wh, wc, _⟩ := he.words a fit
    have hdesc := PlacesSeen.described ha wn wh wc
    have step := formed_sel (alone_part.1 step)
    have sel : selStep tc val st (.one p) (.part b w) =
        some (.elems p.run (slotPlaces (tc.subscript b) p d c (partOffsets w n c))) := by
      simp only [selStep, hdesc, Option.map_some]
    exact slots he (fun _ _ e => by cases e) (fun ks hks => he.window plain a n d c fit wn wh wc w idx ks hks)
      (Option.some.inj (step.symm.trans sel))

/-- The element the walk's subscript selects of a run is one the picks leave that end in the
same subscript. -/
theorem picked_kept {ks : List Nat} {es : List Place} {P : Nat → Option Place} (track : Tracks ks es P) {s : Sym}
    {out : List Nat × Option Nat} {e : Place} (picked : pickRun [.at (some ((val s : Nat) : Int))] ks = some out)
    (at_ : es[val s]? = some e) : ∃ k ∈ out.1, P k = some e := by
  rw [track (val s)] at at_
  obtain ⟨k, hk, pk⟩ := Option.bind_eq_some_iff.1 at_
  have picked : some ((if 0 ≤ ((val s : Nat) : Int) then ks[((val s : Nat) : Int).toNat]?.toList else []),
      (none : Option Nat)) = some out := picked
  refine ⟨k, ?_, pk⟩
  rw [← Option.some.inj picked]
  show k ∈ (if 0 ≤ ((val s : Nat) : Int) then ks[((val s : Nat) : Int).toNat]?.toList else [])
  rw [ite_eq_left (by omega : 0 ≤ ((val s : Nat) : Int)), Int.toNat_natCast, hk]
  exact List.mem_singleton.2 rfl

theorem held_under [DecidableEq T] {call more : Bool} {c : Place} {ts : List (StepR T)} {y : Sel} (nd : .deref ∉ ts)
    (h : SelectsAt tc val st call more (.one c) ts y) : ∀ e ∈ y.places, c.covers e = true :=
  walk_under nd (held_during h).now

/-- Where a region goes the way of chapter 9's path from `p` and ends with it, each place
the path selects at or above `z` is one the region observes, no support of it. The
values above `z` are there. -/
theorem seen_reaches [DecidableEq T] {call : Bool} {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)}
    (alike : Seen σ tc Fit idx val t o ts) :
    .deref ∉ ts → (∀ z, some z ∈ o.flatMap observedOffsets → ∃ k : Nat, z = (k : Int)) → Ends o ts →
      (call = true → Wide o) → ∀ {p : Place} {base : Path} {X : Sel} {e z : Place}, FitsAlong tc val st Fit (.one p) ts →
      SelectsAt tc val st call false (.one p) ts X → e ∈ X.places → e.covers z = true →
      (∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true) →
      (∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.typed = true ∧ x.backed = true) →
        ∃ x ∈ observePath σ idx o base t (ownedAt st p) false, x.support = false ∧
          ∃ r, x.path = base ++ r ∧ p.below r = e := by
  have part : ∀ (p : Place) (i : Nat), ownedAt st (p.below [i]) = (ownedAt st p).bind fun a => a.at? [i] :=
    fun p i => ownedAt_suffix st p [i]
  have rest_nd : ∀ {r : StepR T} {ts : List (StepR T)}, .deref ∉ r :: ts → .deref ∉ ts :=
    fun nd hm => nd (List.mem_cons_of_mem _ hm)
  induction alike with
  | cut t o =>
    intro _ _ ends _ p base X e z _ walk he _ _ _
    rcases ends with ⟨len, _⟩ | ⟨m, hm⟩
    · have none_ := offsets_nil len
      subst none_
      have eq : X = .one p := walk
      rw [eq] at he
      obtain ⟨x, hx, plain, path⟩ := whole_part (σ := σ) (idx := idx) base t (ownedAt st p)
      exact ⟨x, hx, plain, [], by rw [path, List.append_nil], by rw [below_nil]; exact (List.mem_singleton.1 he).symm⟩
    · cases hm
  | @field t u f i o ts hf _ ih =>
    intro nd nat ends wide p base X e z fits ⟨tag, y, hy, next⟩ he hc above ok
    have hy : some (Sel.one (p.below [i])) = some y := Option.mem_toList.1 hy
    cases hy
    have under := held_under (rest_nd nd) next e he
    have there : (ownedAt st p).isSome = true := above p [i] (List.cons_ne_nil _ _) (ov_covers_trans under hc)
    rw [observe_field idx f o base t u i _ hf, ite_eq_left there, ← part p i] at ok ⊢
    obtain ⟨x, hx, plain, r, hr, eq⟩ := ih (rest_nd nd) (offsets_tail nat) (ends_one rfl (fun _ h => by cases h) ends)
      (fun c => wide_tail (wide c)) (fits.2 tag (.one (p.below [i])) rfl) next he hc above ok
    exact ⟨x, hx, plain, [i] ++ r, by rw [hr, List.append_assoc], by rw [← below_twice]; exact eq⟩
  | @payload t u vn f vs' v i o ts hv named hf _ ih =>
    intro nd nat ends wide p base X e z fits ⟨variant, y, hy, next⟩ he hc above ok
    have hy : some (Sel.one (p.below [i])) = some y := Option.mem_toList.1 hy
    cases hy
    have tag : (ownedAt st p).bind Owned.tag? = some v := by
      obtain ⟨a, ha, ht⟩ : ∃ a, ownedAt st p = some a ∧ a.tag? = some v := variant
      rw [ha]
      exact ht
    have cond : (((ownedAt st p).bind Owned.tag?).isSome && indexIn vn vs' == (ownedAt st p).bind Owned.tag?) = true := by
      rw [tag, named]
      simp
    rw [observe_payload idx vn f o base t u i vs' _ hv hf, ite_eq_left cond, ← part p i] at ok ⊢
    obtain ⟨x, hx, plain, r, hr, eq⟩ := ih (rest_nd nd) (offsets_tail nat) (ends_one rfl (fun _ h => by cases h) ends)
      (fun c => wide_tail (wide c)) (fits.2 variant (.one (p.below [i])) rfl) next he hc above
      fun x hx => ok x (List.mem_cons_of_mem _ hx)
    exact ⟨x, List.mem_cons_of_mem _ hx, plain, [i] ++ r, by rw [hr, List.append_assoc],
      by rw [← below_twice]; exact eq⟩
  | @index t u b s z' o ts plain reads he _ ih =>
    intro nd nat ends wide p base X e z fits ⟨tag, y, hy, next⟩ hm hc above ok
    obtain ⟨k, hk⟩ := nat z' (by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_singleton.2 rfl))
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    have hy : formationStep tc val st (.one p) (.index b s) = some y := Option.mem_toList.1 hy
    obtain ⟨bound, shaped, sel'⟩ := formed_all hy
    obtain ⟨n, d, c, hd⟩ := shaped_words (show (Sel.one p).lenShaped tc st b = true from shaped)
    have sel : selStep tc val st (.one p) (.index b s) =
        some (.one (p.below (Layout.slotPath ((tc.subscript b).slot d c (val s))))) := by
      simp only [selStep, hd, Option.bind_some]
      rfl
    have next_ := fits.2 tag y hy
    rw [sel] at sel'
    cases sel'
    obtain ⟨a, ha⟩ := there_of hd
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    have inside : val s < n := by
      have bound' : (wordAt st p Layout.len).any (fun n => decide (val s < n)) = true := bound
      rw [wordAt_eq ha, wn] at bound'
      exact of_decide_eq_true bound'
    have list := index_found (idx := idx) he plain ha (fits.1 p b a rfl rfl ha) wn wh wc inside o base
    rw [ha, list] at ok ⊢
    obtain ⟨x, hx, clear, r, hr, eq⟩ := ih (rest_nd nd) (offsets_tail nat) (ends_one rfl (fun _ h => by cases h) ends)
      (fun c => wide_tail (wide c)) next_ next hm hc above
      fun x hx => ok x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), clear,
      Layout.slotPath ((tc.subscript b).slot d c (val s)) ++ r, by rw [hr, List.append_assoc],
      by rw [← below_twice]; exact eq⟩
  | @measure t m k o hm _ =>
    intro _ _ _ _ p base X e z _ ⟨_, y, hy, next⟩ he _ _ ok
    have hy : some (Sel.one (p.below [k])) = some y := Option.mem_toList.1 hy
    cases hy
    have eq : X = .one (p.below [k]) := next
    rw [eq] at he
    rw [List.mem_singleton.1 he]
    rw [step_measure] at ok ⊢
    have found := (ok _ (List.mem_append_right _ (List.mem_singleton.2 rfl))).2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 found
    obtain ⟨a, _, at_⟩ := Option.bind_eq_some_iff.1 hq
    refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), ?_, [k], ?_, rfl⟩
    · dsimp only
      rw [hq]
      rfl
    · dsimp only
      rw [hq, hm a q at_]
      rfl
  | @group t u sel r picks rest rs o seen front narrows =>
    intro _ _ ends _ p base X e z fits ⟨_, y, hy, next⟩ he _ _ ok
    have alone : r.ordered = true ∨ (false || !rs.isEmpty) = false := front.imp id fun e => by subst e; rfl
    have step := at_run alone hy
    obtain ⟨a, ha⟩ := group_there seen step
    rw [ha] at ok ⊢
    obtain ⟨ks, es, P, out, rfl, track, picked, _, below⟩ := group_kept seen ha (fun b hb => fits.1 p b a rfl hb ha) step
      base picks o fun x hx => (ok x hx).1
    obtain ⟨ks', es', left, kept, walk, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      (b := p.run) rfl picked track
    have same := ranges_one (narrows_ranges narrows) next (walk false)
    subst same
    have none_ : rest = [] ∧ o = [] := by
      rcases ends with ⟨len, _⟩ | ⟨m, hm⟩
      · have count := narrows_length narrows
        rw [List.flatMap_cons, List.length_append, offsets_group, List.length_cons] at len
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), offsets_nil (by omega)⟩
      · exfalso
        rcases List.mem_cons.1 hm with hm | hm
        · exact group_step seen m hm.symm
        · exact ranges_measure (narrows_ranges narrows) m hm
    obtain ⟨rfl, rfl⟩ := none_
    have left : some (ks', (none : Option Nat)) = some out := left
    obtain ⟨k, hk, at_⟩ := tracked_back kept (show e ∈ es' from he)
    obtain ⟨q, eq, sub⟩ := below k (by rw [← Option.some.inj left]; exact hk) e at_
    obtain ⟨x, hx, plain, path⟩ := whole_part (σ := σ) (idx := idx) (base ++ q) u (ownedAt st e)
    exact ⟨x, sub x hx, plain, q, path, eq.symm⟩
  | @picked t u sel r picks rs o b s z' ts seen front narrows reads _ ih =>
    intro nd nat ends wide p base X e z fits ⟨tag, y, hy, next⟩ he hc above ok
    have step := at_run (Or.inl front) hy
    have tail_nat := offsets_tail nat
    obtain ⟨k, hk⟩ := nat z' (by
      rw [List.flatMap_cons]
      exact List.mem_append_left _ (offset_at (narrows_mem narrows _ List.mem_cons_self)))
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    obtain ⟨a, ha⟩ := group_there seen step
    rw [ha] at ok ⊢
    obtain ⟨ks, es, P, out, rfl, track, picked, _, below⟩ := group_kept seen ha (fun b hb => fits.1 p b a rfl hb ha) step
      base picks o fun x hx => (ok x hx).1
    obtain ⟨ks', es', left, kept, walk, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      (b := p.run) rfl picked track
    obtain ⟨w, one, ⟨_, v, hv, two⟩⟩ := held_split next
    have same := ranges_one (narrows_ranges narrows) one (walk true)
    subst same
    obtain ⟨e', at_, rfl⟩ := index_at hv
    obtain ⟨k, hk, pk⟩ := picked_kept kept left at_
    obtain ⟨q, eq, sub⟩ := below k hk e' pk
    have nd' : .deref ∉ ts := fun hm =>
      nd (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
    have here := fits.2 tag _ (now_ordered (Or.inl front) step)
    have here := fits_rest (ts := .index b s :: ts) here (walk _)
    have last := here.2 trivial (.one e') (step_element at_)
    subst eq
    have ends' : Ends o ts := by
      refine ends_tail (front := r :: (rs ++ [.index b s])) ?_ (fun m hm => ?_)
        (by rw [List.cons_append, List.append_assoc]; exact ends)
      · have count := narrows_length narrows
        simp only [offsets_group, List.length_cons, List.length_append, List.length_nil] at count ⊢
        omega
      · rcases List.mem_cons.1 hm with hm | hm
        · exact group_step seen m hm.symm
        · rcases List.mem_append.1 hm with hm | hm
          · exact ranges_measure (narrows_ranges narrows) m hm
          · cases List.mem_singleton.1 hm
    obtain ⟨x, hx, clear, r', hr, eq⟩ := ih nd' tail_nat ends' (fun c => wide_tail (wide c)) last two he hc above
      fun x hx => ok x (sub x hx)
    exact ⟨x, sub x hx, clear, q ++ r', by rw [hr, List.append_assoc], by rw [← below_twice]; exact eq⟩
  | @counted t u sel r picks rest rs o ts seen _ narrows =>
    intro _ _ _ _ p base X e z fits ⟨_, y, hy, _⟩ _ _ _ ok
    exfalso
    obtain ⟨y', step⟩ := group_formed seen hy
    obtain ⟨a, ha⟩ := group_there seen step
    rw [ha] at ok
    obtain ⟨ks, es, P, out, _, track, picked, mark, _⟩ := group_kept seen ha (fun b hb => fits.1 p b a rfl hb ha) step
      base picks o fun x hx => (ok x hx).1
    obtain ⟨ks', _, left, _, _, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      (b := p.run) rfl picked track
    have left : some (([] : List Nat), some ks'.length) = some out := left
    have bad := (ok _ mark).2
    rw [← Option.some.inj left] at bad
    cases bad
  | @each t u b w w' o ts plain he one either more _ ih =>
    intro nd nat ends wide p base X e z fits ⟨tag, y, hy, next⟩ hm hc above ok
    have flag : (!ts.isEmpty) = true := by
      cases ts with
      | nil => exact absurd rfl more
      | cons => rfl
    rw [(Bool.false_or _).trans flag] at hy
    obtain ⟨z₀, hz₀, e', he', rfl⟩ := at_slot one hy
    obtain ⟨z₁, hz₁, he₁⟩ : ∃ z₁, formationStep tc val st (.one p) (.part b w') = some z₁ ∧ e' ∈ z₁.places := by
      cases call with
      | true =>
        rcases either with rfl | rfl
        · exact absurd List.mem_cons_self (wide rfl w' one [])
        · exact ⟨z₀, hz₀, he'⟩
      | false =>
        rcases either with rfl | rfl
        · exact ⟨z₀, hz₀, he'⟩
        · exact part_reached (show formationStep tc val st (.one p) (.part b w) = some z₀ from hz₀) he'
    have step := alone_part.2 hz₁
    have seen : GroupSeen σ tc Fit idx val t u (.window (partWord w')) (.part b w') := .window plain he
    obtain ⟨a, ha⟩ := group_there seen step
    rw [ha] at ok ⊢
    obtain ⟨ks, es, P, out, rfl, track, picked, _, below⟩ := group_kept seen ha (fun c hb => fits.1 p c a rfl hb ha) step
      base [] o fun x hx => (ok x hx).1
    have left : some (ks, (none : Option Nat)) = some out := picked
    obtain ⟨k, hk, at_⟩ := tracked_back track (show e' ∈ es from he₁)
    obtain ⟨q, eq, sub⟩ := below k (by rw [← Option.some.inj left]; exact hk) e' at_
    have slot : StepNow tc val st (!ts.isEmpty) (.one p) (.part b w) (.one e') := by
      rw [flag]
      exact step_during hy
    have last := fits.2 tag _ slot
    subst eq
    obtain ⟨x, hx, clear, r', hr, eq⟩ := ih (rest_nd nd) (offsets_tail nat) (ends_one rfl (fun _ h => by cases h) ends)
      (fun c => wide_tail (wide c)) last next hm hc above fun x hx => ok x (sub x hx)
    exact ⟨x, sub x hx, clear, q ++ r', by rw [hr, List.append_assoc], by rw [← below_twice]; exact eq⟩

/-! ## Through a reference to a range -/

/-- `seen_reaches` through a reference to a range. -/
theorem run_reaches [DecidableEq T] {call : Bool} {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)}
    (alike : RunSeen σ tc Fit idx val t o ts) (nd : .deref ∉ ts)
    (nat : ∀ z, some z ∈ o.flatMap observedOffsets → ∃ k : Nat, z = (k : Int)) (ends : Ends o ts)
    (wide : call = true → Wide o) {b : RunBase} {es ks : List Place} {X : Sel} {e z : Place}
    (fits : FitsAlong tc val st Fit (.elems b es) ts) (walk : SelectsAt tc val st call false (.elems b es) ts X)
    (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (ok : ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.typed = true ∧ x.backed = true) :
    ∃ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.support = false ∧
      physicalObservation (.range b es ks) x = some e := by
  have placed : ∀ {x : ObservedPart} {e : Place} {j : Nat} {r : Path}, x.path = j :: r → es[j]? = some e →
      physicalObservation (.range b es ks) x = some (e.below r) := by
    intro x e j r hp he
    unfold physicalObservation
    rw [hp]
    show es[j]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = _
    rw [he]
    rfl
  -- an element by its offset in the range
  have element : ∀ {u : σ.Ty} (_ : σ.element t = some u) (o : ObservationPath) {i : Nat} {e : Place},
      es[i]? = some e → ∀ x ∈ observePath σ idx o [i] u (ownedAt st e) false,
        x ∈ observePath σ idx (.index ((i : Nat) : Int) :: o) [] t (some (projectRange st es)) true := by
    intro u hu o i e hi x hx
    have h := observe_run (idx := idx) st es hu o [] (List.getElem?_eq_some_iff.1 hi).1
    rw [run_part, hi, Option.bind_some] at h
    rw [show ((i : Nat) : Int) = Int.ofNat i from rfl, h]
    exact List.mem_cons_of_mem _ hx
  -- a selection of a run of the range's elements
  have between : ∀ {u : σ.Ty} {lo hi : String} {l h : Sym} {picks : List (RunPick (Option Int))} {o : ObservationPath},
      σ.element t = some u → idx lo = some ((val l : Nat) : Int) → idx hi = some ((val h : Nat) : Int) →
      (∀ x ∈ observePath σ idx (.group (.interval lo hi) picks :: o) [] t (some (projectRange st es)) true,
        x.typed = true) →
      ∃ out : List Nat × Option Nat, pickRun picks (List.range' (val l) (val h - val l)) = some out ∧
        markPart [] out ∈
          observePath σ idx (.group (.interval lo hi) picks :: o) [] t (some (projectRange st es)) true ∧
        ∀ k ∈ out.1, ∀ e, es[k]? = some e → ∀ x ∈ observePath σ idx o [k] u (ownedAt st e) false,
          x ∈ observePath σ idx (.group (.interval lo hi) picks :: o) [] t (some (projectRange st es)) true := by
    intro u lo hi l h picks o hu hl hh typed
    have offs := interval_offsets (idx := idx) (val := val) (pos := fun x s => idx x = some ((val s : Nat) : Int))
      (fun _ _ e => e) hl hh
    rw [observe_interval, offs, Option.bind_some] at typed ⊢
    obtain ⟨out, hp⟩ : ∃ out, pickRun picks (List.range' (val l) (val h - val l)) = some out := by
      cases h' : pickRun picks (List.range' (val l) (val h - val l)) with
      | none =>
        rw [h'] at typed
        exact absurd (typed { absentPart [] with typed := false } (List.mem_singleton.2 rfl)) Bool.false_ne_true
      | some out => exact ⟨out, rfl⟩
    rw [hp]
    exact ⟨out, rfl, List.mem_cons_self, fun k hk e at_ x hx =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk, element hu o at_ x hx⟩)⟩
  -- the run a range of the range's elements selects
  have front : ∀ {c : T} {l h : Sym} {more : Bool} {y : Sel}, y ∈ stepsAt tc val st call more (.elems b es) (.range c l h) →
      b.keyed = false ∧ y = .elems b ((es.drop (val l)).take (val h - val l)) := by
    intro c l h more y hy
    have hy : (if b.keyed = true then none else some (Sel.elems b ((es.drop (val l)).take (val h - val l)))) = some y :=
      Option.mem_toList.1 hy
    cases keyed : b.keyed with
    | true =>
      rw [keyed] at hy
      cases hy
    | false =>
      rw [keyed] at hy
      exact ⟨rfl, (Option.some.inj hy).symm⟩
  cases alike with
  | cut =>
    rcases ends with ⟨len, _⟩ | ⟨m, hm⟩
    · have none_ := offsets_nil len
      subst none_
      have eq : X = .elems b es := walk
      rw [eq] at he
      cases hu : σ.element t with
      | none =>
        rw [elements_untyped idx [] t _ hu] at ok
        exact absurd (ok _ (List.mem_singleton.2 rfl)).1 Bool.false_ne_true
      | some u =>
        rw [observe_elements idx [] t u _ hu]
        obtain ⟨i, hi⟩ := List.getElem?_of_mem he
        have hi : es[i]? = some e := hi
        have inside : i < es.length := (List.getElem?_eq_some_iff.1 hi).1
        refine ⟨{ path := [] ++ [i], value := (projectRange st es).at? [i],
                  typed := ((projectRange st es).at? [i]).all fun x => typedHeld σ (.owned x) u },
          List.mem_map.2 ⟨i, List.mem_range.2 (by rw [projectRange_count]; exact inside), rfl⟩, rfl, ?_⟩
        rw [placed (r := []) rfl hi, below_nil]
    · cases hm
  | measure m o =>
    rw [step_length] at ok
    have bad := (ok _ (List.mem_singleton.2 rfl)).2
    cases bad
  | @index u c s z' o ts hu reads rest =>
    obtain ⟨_, y, hy, next⟩ := walk
    obtain ⟨k, hk⟩ := nat z' (by rw [List.flatMap_cons]; exact List.mem_append_left _ (List.mem_singleton.2 rfl))
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    obtain ⟨e', hes, rfl⟩ := index_at hy
    obtain ⟨x, hx, clear, r, hr, eq⟩ := seen_reaches rest (fun hm => nd (List.mem_cons_of_mem _ hm)) (offsets_tail nat)
      (ends_one rfl (fun _ h => by cases h) ends) (fun c => wide_tail (wide c)) (fits.2 trivial _ (step_element hes))
      next he hc above fun x hx => ok x (element hu o hes x hx)
    exact ⟨x, element hu o hes x hx, clear, by rw [placed (r := r) hr hes, eq]⟩
  | @group u lo hi c l h picks rest rs o hu hl hh narrows =>
    obtain ⟨_, y, hy, next⟩ := walk
    obtain ⟨keyed, rfl⟩ := front hy
    obtain ⟨out, picked, _, below⟩ := between (o := o) hu hl hh fun x hx => (ok x hx).1
    obtain ⟨ks', es', left, kept, walk, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      keyed picked (run_tracks es (val l) (val h))
    have same := ranges_one (narrows_ranges narrows) next (walk false)
    subst same
    have none_ : rest = [] ∧ o = [] := by
      rcases ends with ⟨len, _⟩ | ⟨m, hm⟩
      · have count := narrows_length narrows
        rw [List.flatMap_cons, List.length_append, offsets_group, List.length_cons] at len
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), offsets_nil (by omega)⟩
      · exfalso
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm
        · exact ranges_measure (narrows_ranges narrows) m hm
    obtain ⟨rfl, rfl⟩ := none_
    have left : some (ks', (none : Option Nat)) = some out := left
    obtain ⟨k, hk, at_⟩ := tracked_back kept (show e ∈ es' from he)
    obtain ⟨x, hx, plain, path⟩ := whole_part (σ := σ) (idx := idx) [k] u (ownedAt st e)
    exact ⟨x, below k (by rw [← Option.some.inj left]; exact hk) e at_ x hx, plain,
      by rw [placed (r := []) path at_, below_nil]⟩
  | @picked u lo hi c c' l h s z' picks rs ts o hu hl hh narrows reads rest =>
    obtain ⟨_, y, hy, next⟩ := walk
    obtain ⟨keyed, rfl⟩ := front hy
    have tail_nat := offsets_tail nat
    obtain ⟨k, hk⟩ := nat z' (by
      rw [List.flatMap_cons]
      exact List.mem_append_left _ (offset_at (narrows_mem narrows _ List.mem_cons_self)))
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    obtain ⟨out, picked, _, below⟩ := between (o := o) hu hl hh fun x hx => (ok x hx).1
    obtain ⟨ks', es', left, kept, walk, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      keyed picked (run_tracks es (val l) (val h))
    obtain ⟨w, one, ⟨_, v, hv, two⟩⟩ := held_split next
    have same := ranges_one (narrows_ranges narrows) one (walk true)
    subst same
    obtain ⟨e', at_, rfl⟩ := index_at hv
    obtain ⟨k, hk, pk⟩ := picked_kept kept left at_
    have here := fits.2 trivial _ (step_during hy)
    have here := fits_rest (ts := .index c' s :: ts) here (walk _)
    have last := here.2 trivial (.one e') (step_element at_)
    have ends' : Ends o ts := by
      refine ends_tail (front := .range c l h :: (rs ++ [.index c' s])) ?_ (fun m hm => ?_)
        (by rw [List.cons_append, List.append_assoc]; exact ends)
      · have count := narrows_length narrows
        simp only [offsets_group, List.length_cons, List.length_append, List.length_nil] at count ⊢
        omega
      · rcases List.mem_cons.1 hm with hm | hm
        · cases hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact ranges_measure (narrows_ranges narrows) m hm
          · cases List.mem_singleton.1 hm
    obtain ⟨x, hx, clear, r, hr, eq⟩ := seen_reaches rest
      (fun hm => nd (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))) tail_nat ends'
      (fun c => wide_tail (wide c)) last two he hc above fun x hx => ok x (below k hk e' pk x hx)
    exact ⟨x, below k hk e' pk x hx, clear, by rw [placed (r := r) hr pk, eq]⟩
  | @counted u lo hi c l h picks rest rs o ts hu hl hh narrows =>
    exfalso
    obtain ⟨_, y, hy, _⟩ := walk
    obtain ⟨keyed, _⟩ := front hy
    obtain ⟨out, picked, mark, _⟩ := between (o := o) hu hl hh fun x hx => (ok x hx).1
    obtain ⟨ks', _, left, _, _, _⟩ := narrowed (tc := tc) (st := st) (stop := fun _ => False) narrows
      keyed picked (run_tracks es (val l) (val h))
    have left : some (([] : List Nat), some ks'.length) = some out := left
    have bad := (ok _ mark).2
    rw [← Option.some.inj left] at bad
    cases bad

/-! ## What the parts of a whole region are at -/

/-- The picks that take no length give no number. -/
theorem picks_count : ∀ {picks : List (RunPick (Option Int))} {ks : List Nat} {out : List Nat × Option Nat},
    RunPick.count ∉ picks → pickRun picks ks = some out → out.2 = none
  | [], _, _, _, h => by
    rw [← Option.some.inj (show some (_, (none : Option Nat)) = some _ from h)]
  | .at none :: _, _, _, _, h => by cases (show (none : Option (List Nat × Option Nat)) = some _ from h)
  | .at (some _) :: _, _, _, no, h => picks_count (fun hm => no (List.mem_cons_of_mem _ hm)) h
  | .within none _ :: _, _, _, _, h => by cases (show (none : Option (List Nat × Option Nat)) = some _ from h)
  | .within (some _) none :: _, _, _, _, h => by cases (show (none : Option (List Nat × Option Nat)) = some _ from h)
  | .within (some lo) (some hi) :: rest, ks, out, no, h => by
    have h : (if 0 ≤ lo ∧ 0 ≤ hi then pickRun rest ((ks.drop lo.toNat).take (hi - lo).toNat) else none) = some out := h
    split at h
    · exact picks_count (fun hm => no (List.mem_cons_of_mem _ hm)) h
    · cases h
  | .count :: _, _, _, no, _ => absurd List.mem_cons_self no

theorem words_backed (projected : Bool) (base : Path) (t : σ.Ty) (w : Option Owned) (q : LayoutQuery) :
    ∀ x ∈ layoutWords σ projected base t w q, x.backed = true := by
  intro x hx
  unfold layoutWords at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      rfl

/-- Each part of a region that takes no measure and no length of a run is at a place. -/
theorem whole_backed : ∀ (o : ObservationPath) (base : Path) (t : σ.Ty) (w : Option Owned) (projected : Bool),
    (∀ m, ObservationStep.measure m ∉ o) → (∀ sel picks, ObservationStep.group sel picks ∈ o → RunPick.count ∉ picks) →
      ∀ x ∈ observePath σ idx o base t w projected, x.backed = true
  | [], base, t, w, projected, _, _, x, hx => by
    cases projected with
    | false =>
      rw [observe_nil, List.mem_singleton] at hx
      rw [hx]
    | true =>
      cases he : σ.element t with
      | none =>
        rw [elements_untyped idx base t w he, List.mem_singleton] at hx
        rw [hx]
      | some el =>
        cases w with
        | none =>
          rw [observe_elements_none, List.mem_singleton] at hx
          rw [hx]
        | some a =>
          rw [observe_elements idx base t el a he] at hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
          rfl
  | s :: o, base, t, w, projected, clear, runs, x, hx => by
    have ih := fun base t w => whole_backed o base t w false (fun m hm => clear m (List.mem_cons_of_mem _ hm))
      (fun sel picks hm => runs sel picks (List.mem_cons_of_mem _ hm)) x
    have mark : ∀ {y : ObservedPart}, x = y → y.backed = true → x.backed = true := fun e h => by rw [e]; exact h
    have index : ∀ z : Int, x ∈ observePath σ idx (.index z :: o) base t w projected → x.backed = true := by
      intro z h
      cases he : σ.element t with
      | none =>
        rw [step_index_none idx z o base t w projected he, List.mem_singleton] at h
        exact mark h rfl
      | some el =>
        rw [step_index idx z o base t el w projected he] at h
        rcases List.mem_append.1 h with h | h
        · exact words_backed _ _ _ _ _ x h
        · cases hk : slotOf σ projected t w z with
          | none =>
            rw [hk] at h
            exact mark (List.mem_singleton.1 h) rfl
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact mark h rfl
            · exact ih _ _ _ h
    have stored : ∀ k : Nat, x ∈ storedParts σ idx o base t w projected k → x.backed = true := by
      intro k h
      unfold storedParts at h
      split at h
      · exact mark (List.mem_singleton.1 h) rfl
      · split at h
        · rcases List.mem_cons.1 h with h | h
          · exact mark h rfl
          · exact ih _ _ _ h
        · exact mark (List.mem_singleton.1 h) rfl
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact mark hx rfl
    | field f =>
      cases hf : σ.field t f with
      | none =>
        rw [step_field_none idx f o base t w projected hf, List.mem_singleton] at hx
        exact mark hx rfl
      | some e =>
        rw [step_field idx f o base t e.2 e.1 w projected hf] at hx
        split at hx
        · exact ih _ _ _ hx
        · exact mark (List.mem_singleton.1 hx) rfl
    | payload u f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact mark h rfl
      · split at h
        · split at h
          · exact ih _ _ _ h
          · cases h
        · cases h
    | index z => exact index z hx
    | measure m => exact absurd List.mem_cons_self (clear m)
    | every =>
      rw [step_every] at hx
      rcases List.mem_append.1 hx with h | h
      · exact words_backed _ _ _ _ _ x h
      · rcases List.mem_cons.1 h with h | h
        · exact mark h rfl
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
          exact index _ h
    | group sel picks =>
      have no := runs sel picks List.mem_cons_self
      rw [step_group] at hx
      rcases List.mem_append.1 hx with h | h
      · by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          cases h
        · rw [positionWords_slots (fun lo hi h => hs ⟨lo, hi, h⟩)] at h
          exact words_backed _ _ _ _ _ x h
      · split at h
        · exact mark (List.mem_singleton.1 h) rfl
        · rename_i out found
          obtain ⟨ks, _, picked⟩ := Option.bind_eq_some_iff.1 found
          rcases List.mem_cons.1 h with h | h
          · refine mark h ?_
            show out.2.isNone = true
            rw [picks_count no picked]
            rfl
          · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
            by_cases hs : ∃ lo hi, sel = .interval lo hi
            · obtain ⟨lo, hi, rfl⟩ := hs
              exact index _ h
            · rw [selectedParts_slots (fun lo hi h => hs ⟨lo, hi, h⟩)] at h
              exact stored k h

/-- Each part of a region of a range's elements that is no support is at a place. -/
theorem run_placed {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : RunSeen σ tc Fit idx val t o ts)
    (ends : Ends o ts) (clear : ∀ m, ObservationStep.measure m ∉ o) {b : RunBase} {es ks : List Place} :
    ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.typed = true → x.support = false →
      (physicalObservation (.range b es ks) x).isSome = true := by
  have at_ : ∀ {x : ObservedPart} {j : Nat} {r : Path}, x.path = j :: r → j < es.length →
      (physicalObservation (.range b es ks) x).isSome = true := by
    intro x j r hp inside
    unfold physicalObservation
    rw [hp]
    show (es[j]?.map fun p => (⟨p.root, p.path ++ r⟩ : Place)).isSome = true
    rw [List.getElem?_eq_getElem inside]
    rfl
  have index : ∀ {u : σ.Ty} (_ : σ.element t = some u) (z : Int) (o : ObservationPath),
      ∀ x ∈ observePath σ idx (.index z :: o) [] t (some (projectRange st es)) true, x.support = false →
        (physicalObservation (.range b es ks) x).isSome = true := by
    intro u hu z o x hx plain
    rw [observe_slot idx z o [] t u _ hu] at hx
    have mark : ∀ {y : ObservedPart}, x = y → y.support = true → (physicalObservation (.range b es ks) x).isSome = true := by
      intro y e hs
      rw [e, hs] at plain
      cases plain
    by_cases inside : 0 ≤ z ∧ z.toNat < (projectRange st es).partCount
    · rw [ite_eq_left inside] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · exact mark hx rfl
      · obtain ⟨r, hr⟩ := observe_prefix idx o _ _ _ x hx
        exact at_ hr.symm (by rw [← projectRange_count st es]; exact inside.2)
    · rw [ite_eq_right inside] at hx
      exact mark (List.mem_singleton.1 hx) rfl
  have group : ∀ {u : σ.Ty} (_ : σ.element t = some u) (lo hi : String) (picks : List (RunPick (Option Int)))
      (o : ObservationPath), ∀ x ∈ observePath σ idx (.group (.interval lo hi) picks :: o) [] t
        (some (projectRange st es)) true, x.support = false →
        (physicalObservation (.range b es ks) x).isSome = true := by
    intro u hu lo hi picks o x hx plain
    rw [observe_interval] at hx
    have mark : ∀ {y : ObservedPart}, x = y → y.support = true → (physicalObservation (.range b es ks) x).isSome = true := by
      intro y e hs
      rw [e, hs] at plain
      cases plain
    cases hp : (intervalOffsets idx lo hi).bind (pickRun picks) with
    | none =>
      rw [hp] at hx
      exact mark (List.mem_singleton.1 hx) rfl
    | some out =>
      rw [hp] at hx
      rcases List.mem_cons.1 hx with hx | hx
      · exact mark hx rfl
      · obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
        exact index hu _ o x hx plain
  intro x hx typed plain
  cases alike with
  | cut =>
    rcases ends with ⟨len, _⟩ | ⟨m, hm⟩
    · have none_ := offsets_nil len
      subst none_
      cases hu : σ.element t with
      | none =>
        rw [elements_untyped idx [] t _ hu, List.mem_singleton] at hx
        rw [hx] at typed
        cases typed
      | some u =>
        rw [observe_elements idx [] t u _ hu] at hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        refine at_ (j := i) (r := []) rfl ?_
        rw [← projectRange_count st es]
        exact List.mem_range.1 hi
    · cases hm
  | measure m o => exact absurd List.mem_cons_self (clear m)
  | index hu => exact index hu _ _ x hx plain
  | group hu => exact group hu _ _ _ _ x hx plain
  | picked hu => exact group hu _ _ _ _ x hx plain
  | counted _ hu => exact group hu _ _ _ _ x hx plain

/-! ## The places a state gives a row -/

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ (l : List α), (∀ x ∈ l, (f x).isSome = true) →
    ∃ ys, l.mapM f = some ys ∧ ∀ x ∈ l, ∀ y, f x = some y → y ∈ ys
  | [], _ => ⟨[], rfl, fun _ hx => (by cases hx)⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys, each⟩ := mapM_all l fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, ?_, fun z hz w hw => ?_⟩
    · rw [List.mapM_cons, hy, hys]
      rfl
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [hy] at hw
        cases hw
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (each z hz w hw)

/-- A row whose parts are typed and backed has places, those of its parts that are no
support. -/
theorem row_placed {row : RowRegion} {ty : σ.Ty} {h : Held} {w : Option Owned}
    (good : ∀ x ∈ row.parts σ idx ty w (heldRange h), x.typed = true ∧ x.backed = true ∧
      (x.support = false → (physicalObservation h x).isSome = true)) :
    ∃ ps, row.places σ idx ty h w = some ps ∧ ∀ x ∈ row.parts σ idx ty w (heldRange h), x.support = false →
      ∀ z, physicalObservation h x = some z → z ∈ ps := by
  obtain ⟨ps, hps, each⟩ := mapM_all (f := physicalObservation h)
    ((row.parts σ idx ty w (heldRange h)).filter fun x => !x.support) fun x hx => by
      obtain ⟨hx, plain⟩ := List.mem_filter.1 hx
      exact (good x hx).2.2 (by simpa using plain)
  have all : (row.parts σ idx ty w (heldRange h)).all (fun x => x.typed && x.backed) = true :=
    List.all_eq_true.2 fun x hx => by
      rw [(good x hx).1, (good x hx).2.1]
      rfl
  have opened : row.places σ idx ty h w =
      ((guard ((row.parts σ idx ty w (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
        fun _ => ((row.parts σ idx ty w (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) := by
    cases h <;> rfl
  refine ⟨ps, ?_, fun x hx plain z hz => each x (List.mem_filter.2 ⟨hx, by rw [plain]; rfl⟩) z hz⟩
  rw [opened, all]
  exact hps

/-- The place a path selects, where the region that goes its way ends with it, is one of
the region's own parts. -/
theorem row_reaches [DecidableEq T] {call : Bool} {d : FormalReads} {o : ObservationPath} {ty : σ.Ty} {u : T}
    {h : Held} {x X : Sel} {ts : List (StepR T)} {e z : Place} (goes : Goes σ tc d idx val ty u o ts)
    (nd : .deref ∉ ts) (nat : ∀ z, some z ∈ o.flatMap observedOffsets → ∃ k : Nat, z = (k : Int)) (ends : Ends o ts)
    (wide : call = true → Wide o) (hmode : heldRange h = d.mode.isSome) (sel : h.sel? = some x)
    (fits : FitsAlong tc val st (Shaped tc) x ts) (walk : SelectsAt tc val st call false x ts X) (he : e ∈ X.places)
    (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (ok : ∀ y ∈ observePath σ idx o [] ty (captureContents st h) (heldRange h), y.typed = true ∧ y.backed = true) :
    ∃ y ∈ observePath σ idx o [] ty (captureContents st h) (heldRange h),
      y.support = false ∧ physicalObservation h y = some e := by
  cases h with
  | owned => cases sel
  | ref b ks =>
    cases sel
    have goes : Seen σ tc (Shaped tc) idx val ty o ts := by
      unfold Goes at goes
      cases hm : d.mode with
      | none =>
        rw [hm] at goes
        exact goes.1
      | some m =>
        rw [hm] at hmode
        exact absurd (show false = true from hmode) Bool.false_ne_true
    obtain ⟨y, hy, clear, r, path, eq⟩ := seen_reaches goes nd nat ends wide (base := []) fits walk he hc above ok
    refine ⟨y, hy, clear, ?_⟩
    rw [← eq]
    show some (⟨b.root, b.path ++ y.path⟩ : Place) = some (b.below r)
    rw [path]
    rfl
  | range b es ks =>
    cases sel
    have goes : RunSeen σ tc (Shaped tc) idx val ty o ts := by
      unfold Goes at goes
      cases hm : d.mode with
      | none =>
        rw [hm] at hmode
        exact absurd (show true = false from hmode).symm Bool.false_ne_true
      | some m =>
        rw [hm] at goes
        exact goes.1
    exact run_reaches goes nd nat ends wide fits walk he hc above ok

/-- The places a state gives a row cover what lies under a place chapter 9's path selects,
where the row's region goes the whole way of the path. -/
theorem row_covers [DecidableEq T] {call : Bool} {d : FormalReads} {row : RowRegion} {eval : Term → Option Int}
    {ty : σ.Ty} {u : T} {h : Held} {x X : Sel} {ts : List (StepR T)} {e z : Place}
    (goes : Goes σ tc d (fun x => eval (.name x)) val ty u (row.region eval) ts) (nd : .deref ∉ ts)
    (whole : Whole (row.region eval) ts) (wide : call = true → Wide (row.region eval))
    (hmode : heldRange h = d.mode.isSome) (sel : h.sel? = some x) (fits : FitsAlong tc val st (Shaped tc) x ts)
    (walk : SelectsAt tc val st call false x ts X) (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (typed : ∀ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h) (heldRange h),
      y.typed = true) :
    ∃ ps, row.places σ (fun x => eval (.name x)) ty h (captureContents st h) = some ps ∧
      ∃ q ∈ ps, q.covers z = true := by
  have backed := whole_backed (σ := σ) (idx := fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h)
    (heldRange h) whole.2.2.1 whole.2.2.2.2
  obtain ⟨y, hy, plain, at_⟩ := row_reaches goes nd whole.2.2.2.1 (whole_ends whole) wide hmode sel fits walk he hc above
    fun y hy => ⟨typed y hy, backed y hy⟩
  have placed : ∀ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents st h) (heldRange h),
      y.support = false → (physicalObservation h y).isSome = true := by
    intro y hy plain
    cases h with
    | owned => cases sel
    | ref => rfl
    | range b es ks =>
      have goes : RunSeen σ tc (Shaped tc) (fun x => eval (.name x)) val ty (row.region eval) ts := by
        unfold Goes at goes
        cases hm : d.mode with
        | none =>
          rw [hm] at hmode
          exact absurd (show true = false from hmode).symm Bool.false_ne_true
        | some m =>
          rw [hm] at goes
          exact goes.1
      exact run_placed goes (whole_ends whole) whole.2.2.1 y hy (typed y hy) plain
  obtain ⟨ps, hps, each⟩ := row_placed (row := row) (idx := fun x => eval (.name x)) (ty := ty) (h := h)
    (w := captureContents st h) fun y hy => ⟨typed y hy, backed y hy, placed y hy⟩
  exact ⟨ps, hps, e, each y hy plain e at_, hc⟩

/-- A step's write under a place of a row the parameter counts as written is
attributed to it. -/
theorem attributed_of {S : State σ} {a : ArrivalAt σ} {root : String} {d : FormalReads} {h : Held} {ty : σ.Ty}
    {row : RowRegion} {z : Place} {ps : List Place} (hd : S.formal? root = some d) (capture : a.capture d = some h)
    (hty : (S.rootVer root).bind S.tyOf = some ty) (mem : row ∈ d.writes) (plain : row.measured = false)
    (places : row.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
      (captureContents a.store h) = some ps)
    (under : ∃ q ∈ ps, q.covers z = true) : attributedWrite S a root z true = true := by
  unfold attributedWrite
  simp only [hd, capture, hty]
  refine List.any_eq_true.2 ⟨row, mem, ?_⟩
  rw [plain, ite_eq_left trivial, places]
  exact List.any_eq_true.2 under

end RowPlaces
end StateProof
end Kernel
