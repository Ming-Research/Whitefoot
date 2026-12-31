module

public import Whitefoot.StateCall
public import Whitefoot.StateRows

/-!
# The steps of a region, with its names replaced

A region is written as a list of steps and read as a list of selections
(`readRowSteps`). Replacing the names of its positions, or marking the parts a
body reaches, changes neither which steps a run takes nor where the reading
ends, so the two readings go together step by step.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-! ## Replacing names -/

def SStep.rename (f : String → String) : SStep → SStep
  | .index n => .index (f n)
  | s => s

def SRowSelection.rename (f : String → String) : SRowSelection → SRowSelection
  | .interval a b => .interval (f a) (f b)
  | .page a => .page (f a)
  | .segment a => .segment (f a)
  | s => s

def RowRegion.rename (f : String → String) (r : RowRegion) : RowRegion :=
  { path := r.path.map (SStep.rename f), selection := r.selection.rename f, suffix := r.suffix.map (SStep.rename f),
    rest := r.rest.map fun x => (x.1.rename f, x.2.map (SStep.rename f)) }

/-- A step as written, with its names and its selection replaced. -/
def DeclaredStep.map (f : String → String) (h : SRowSelection → SRowSelection) : DeclaredStep → DeclaredStep
  | .inl s => .inl (s.rename f)
  | .inr sel => .inr (h sel)

def RegionStep.map (f : String → String) (h : SRowSelection → SRowSelection) : RegionStep → RegionStep
  | .step s => .step (s.rename f)
  | .select sel picks => .select (h sel) (picks.map (RunPick.map f))
  | .measure m => .measure m

/-- Whether a selection starts a run or takes slots, and is no step a run
itself takes. -/
def SRowSelection.starts : SRowSelection → Bool
  | .whole | .measure _ | .interval .. => false
  | _ => true

/-- A replacement of selections that keeps what kind each is. -/
structure SelectionMap (f : String → String) (h : SRowSelection → SRowSelection) : Prop where
  whole : h .whole = .whole
  measure : ∀ m, h (.measure m) = .measure m
  interval : ∀ a b, h (.interval a b) = .interval (f a) (f b)
  starts : ∀ s, s.starts = true → (h s).starts = true ∧ (h s).ordered = s.ordered

theorem rename_selections (f : String → String) : SelectionMap f (SRowSelection.rename f) where
  whole := rfl
  measure _ := rfl
  interval _ _ := rfl
  starts s hs := by cases s <;> first | exact ⟨rfl, rfl⟩ | cases hs

theorem atBody_selections : SelectionMap id SRowSelection.atBody where
  whole := rfl
  measure _ := rfl
  interval _ _ := rfl
  starts s hs := by
    cases s with
    | window p =>
      by_cases h1 : p = "last"
      · subst h1; exact ⟨rfl, rfl⟩
      by_cases h2 : p = "next"
      · subst h2; exact ⟨rfl, rfl⟩
      have e : SRowSelection.atBody (.window p) = .window p := by simp [SRowSelection.atBody, h1, h2]
      rw [e]
      exact ⟨rfl, rfl⟩
    | whole | measure | interval => cases hs
    | _ => exact ⟨rfl, rfl⟩

theorem readRowSteps_starts {sel : SRowSelection} (hs : sel.starts = true) (t : List DeclaredStep) :
    readRowSteps (.inr sel :: t) =
      let here := if sel.ordered then .select sel (readRowSteps t).2.1 :: (readRowSteps t).2.2
        else .select sel [] :: (readRowSteps t).1
      (here, [], here) := by
  cases sel <;> first | rfl | cases hs

theorem SStep.rename_id (s : SStep) : s.rename id = s := by cases s <;> rfl

theorem RunPick.map_id {α : Type} (p : RunPick α) : p.map id = p := by cases p <;> rfl

theorem readRowSteps_map {f : String → String} {h : SRowSelection → SRowSelection} (m : SelectionMap f h) :
    ∀ t : List DeclaredStep, readRowSteps (t.map (DeclaredStep.map f h)) =
      ((readRowSteps t).1.map (RegionStep.map f h), (readRowSteps t).2.1.map (RunPick.map f),
        (readRowSteps t).2.2.map (RegionStep.map f h))
  | [] => rfl
  | .inl s :: t => by
    have ih := readRowSteps_map m t
    cases s <;> simp only [List.map_cons, DeclaredStep.map, SStep.rename, readRowSteps, ih, RegionStep.map, RunPick.map,
      List.map_nil]
  | .inr sel :: t => by
    have ih := readRowSteps_map m t
    rw [List.map_cons]
    cases hs : sel.starts with
    | true =>
      obtain ⟨starts, order⟩ := m.starts sel hs
      show readRowSteps (.inr (h sel) :: _) = _
      rw [readRowSteps_starts starts, readRowSteps_starts hs, ih, order]
      cases sel.ordered <;> rfl
    | false =>
      cases sel with
      | whole =>
        show readRowSteps (.inr (h .whole) :: _) = _
        rw [m.whole]
        exact ih
      | measure n =>
        show readRowSteps (.inr (h (.measure n)) :: _) = _
        rw [m.measure]
        by_cases e : n = "len"
        · subst e
          simp [readRowSteps, ih, RegionStep.map, RunPick.map]
        · simp [readRowSteps, ih, RegionStep.map, e]
      | interval a b =>
        show readRowSteps (.inr (h (.interval a b)) :: _) = _
        rw [m.interval]
        simp only [readRowSteps, ih, List.map_cons, RegionStep.map, m.interval, RunPick.map]
      | _ => cases hs

theorem after_map (f : String → String) (h : SRowSelection → SRowSelection) (r : RowRegion) :
    ({ path := r.path.map (SStep.rename f), selection := h r.selection, suffix := r.suffix.map (SStep.rename f),
       rest := r.rest.map fun x => (h x.1, x.2.map (SStep.rename f)) } : RowRegion).after =
      r.after.map (DeclaredStep.map f h) := by
  have path : ∀ p : SPath, ((p.map (SStep.rename f)).map Sum.inl : List DeclaredStep) =
      (p.map Sum.inl).map (DeclaredStep.map f h) := by
    intro p
    rw [List.map_map, List.map_map]
    rfl
  unfold RowRegion.after
  rw [List.map_cons, List.map_append, path]
  refine congrArg (List.cons _) (congrArg (HAppend.hAppend _) ?_)
  dsimp only
  induction r.rest with
  | nil => rfl
  | cons x l ih =>
    show (Sum.inr (h x.1) :: ((x.2.map (SStep.rename f)).map Sum.inl ++
        (l.map fun x => (h x.1, x.2.map (SStep.rename f))).flatMap fun x => Sum.inr x.1 :: x.2.map Sum.inl) :
          List DeclaredStep) =
      (Sum.inr x.1 :: (x.2.map Sum.inl ++ l.flatMap fun x => Sum.inr x.1 :: x.2.map Sum.inl) :
        List DeclaredStep).map (DeclaredStep.map f h)
    rw [ih, path, List.map_cons, List.map_append]
    rfl

theorem RowRegion.tail_rename (f : String → String) (r : RowRegion) :
    (r.rename f).tail = r.tail.map (RegionStep.map f (SRowSelection.rename f)) := by
  unfold RowRegion.tail RowRegion.rename
  rw [after_map, readRowSteps_map (rename_selections f)]

theorem RowRegion.tail_reached (r : RowRegion) : r.reached.tail = r.tail.map (RegionStep.map id SRowSelection.atBody) := by
  have same : r.reached =
      { path := r.path.map (SStep.rename id), selection := r.selection.atBody,
        suffix := r.suffix.map (SStep.rename id),
        rest := r.rest.map fun x => (x.1.atBody, x.2.map (SStep.rename id)) } := by
    have none_ : ∀ p : SPath, p.map (SStep.rename id) = p := fun p =>
      (List.map_congr_left fun s _ => s.rename_id).trans (List.map_id p)
    simp only [none_]
    rfl
  rw [same]
  unfold RowRegion.tail
  rw [after_map, readRowSteps_map atBody_selections]

/-! ## The names of a reading -/

def RunPick.positions : RunPick String → List String
  | .at x => [x]
  | .within lo hi => [lo, hi]
  | .count => []

def RegionStep.positions : RegionStep → List String
  | .step s => SPath.subscripts [s]
  | .select sel picks => sel.positions ++ picks.flatMap RunPick.positions
  | .measure _ => []

def DeclaredStep.positions : DeclaredStep → List String
  | .inl s => SPath.subscripts [s]
  | .inr sel => sel.positions

theorem readRowSteps_positions : ∀ (t : List DeclaredStep) (n : String),
    ((∃ s ∈ (readRowSteps t).1, n ∈ s.positions) → ∃ d ∈ t, n ∈ DeclaredStep.positions d) ∧
      (((∃ p ∈ (readRowSteps t).2.1, n ∈ p.positions) ∨ ∃ s ∈ (readRowSteps t).2.2, n ∈ s.positions) →
        ∃ d ∈ t, n ∈ DeclaredStep.positions d)
  | [], n => by simp [readRowSteps]
  | d :: t, n => by
    obtain ⟨one, run⟩ := readRowSteps_positions t n
    have up : (∃ e ∈ t, n ∈ DeclaredStep.positions e) → ∃ e ∈ d :: t, n ∈ DeclaredStep.positions e :=
      fun ⟨e, he, hn⟩ => ⟨e, List.mem_cons_of_mem _ he, hn⟩
    have here : n ∈ DeclaredStep.positions d → ∃ e ∈ d :: t, n ∈ DeclaredStep.positions e :=
      fun hn => ⟨d, List.mem_cons_self, hn⟩
    have single : ∀ s : RegionStep, (n ∈ s.positions → n ∈ DeclaredStep.positions d) →
        (∃ x ∈ s :: (readRowSteps t).1, n ∈ x.positions) → ∃ e ∈ d :: t, n ∈ DeclaredStep.positions e := by
      rintro s hs ⟨x, hx, hn⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact here (hs hn)
      · exact up (one ⟨x, hx, hn⟩)
    have picked : ∀ sel : SRowSelection, (n ∈ sel.positions → n ∈ DeclaredStep.positions d) →
        (∃ x ∈ RegionStep.select sel (readRowSteps t).2.1 :: (readRowSteps t).2.2, n ∈ x.positions) →
          ∃ e ∈ d :: t, n ∈ DeclaredStep.positions e := by
      rintro sel hs ⟨x, hx, hn⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_append.mp hn with hn | hn
        · exact here (hs hn)
        · obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp hn
          exact up (run (.inl ⟨p, hp, hn⟩))
      · exact up (run (.inr ⟨x, hx, hn⟩))
    cases d with
    | inl s =>
      refine ⟨single (.step s) id, ?_⟩
      cases s with
      | index i =>
        rintro (⟨p, hp, hn⟩ | ⟨x, hx, hn⟩)
        · have e : p = .at i := List.mem_singleton.mp hp
          rw [e] at hn
          exact here hn
        · exact up (one ⟨x, hx, hn⟩)
      | field f =>
        rintro (⟨p, hp, _⟩ | h)
        · cases hp
        · exact single (.step (.field f)) id h
      | payload v f =>
        rintro (⟨p, hp, _⟩ | h)
        · cases hp
        · exact single (.step (.payload v f)) id h
    | inr sel =>
      cases hs : sel.starts with
      | true =>
        rw [readRowSteps_starts hs]
        have both : (∃ x ∈ (if sel.ordered then RegionStep.select sel (readRowSteps t).2.1 :: (readRowSteps t).2.2
            else .select sel [] :: (readRowSteps t).1), n ∈ x.positions) →
              ∃ e ∈ (Sum.inr sel :: t : List DeclaredStep), n ∈ DeclaredStep.positions e := by
          cases sel.ordered with
          | true => exact picked sel id
          | false => exact single (.select sel []) fun hn => (List.mem_append.mp hn).elim id fun hn => nomatch hn
        refine ⟨both, ?_⟩
        rintro (⟨p, hp, _⟩ | h)
        · cases hp
        · exact both h
      | false =>
        cases sel with
        | whole => exact ⟨fun h => up (one h), fun h => up (run h)⟩
        | measure m =>
          refine ⟨single (.measure m) (fun hn => nomatch hn), ?_⟩
          by_cases e : m = "len"
          · have shape : (readRowSteps (.inr (.measure m) :: t)).2 = ([.count], (readRowSteps t).1) := by
              simp [readRowSteps, e]
            rw [shape]
            rintro (⟨p, hp, hn⟩ | h)
            · have e : p = .count := List.mem_singleton.mp hp
              rw [e] at hn
              cases hn
            · exact up (one h)
          · have shape : (readRowSteps (.inr (.measure m) :: t)).2 = ([], .measure m :: (readRowSteps t).1) := by
              simp [readRowSteps, e]
            rw [shape]
            rintro (⟨p, hp, _⟩ | h)
            · cases hp
            · exact single (.measure m) (fun hn => nomatch hn) h
        | interval lo hi =>
          refine ⟨picked (.interval lo hi) id, ?_⟩
          rintro (⟨p, hp, hn⟩ | h)
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact here hn
            · exact up (run (.inl ⟨p, hp, hn⟩))
          · exact up (run (.inr h))
        | _ => cases hs

theorem RowRegion.positions_path {r : RowRegion} {n : String} (h : n ∈ r.path.subscripts) : n ∈ r.positions := by
  unfold RowRegion.positions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- Every name a region is read by is one of its positions. -/
theorem RowRegion.positions_tail {r : RowRegion} {s : RegionStep} (hs : s ∈ r.tail) {n : String} (hn : n ∈ s.positions) :
    n ∈ r.positions := by
  obtain ⟨d, hd, hn⟩ := (readRowSteps_positions r.after n).1 ⟨s, hs, hn⟩
  have path : ∀ {p : SPath}, d ∈ (p.map Sum.inl : List DeclaredStep) → n ∈ p.subscripts := by
    intro p h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp hn
    rw [List.mem_singleton.mp hy] at e
    exact List.mem_filterMap.mpr ⟨x, hx, e⟩
  unfold RowRegion.positions
  rcases List.mem_cons.mp hd with rfl | hd
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hn))
  rcases List.mem_append.mp hd with hd | hd
  · exact List.mem_append_left _ (List.mem_append_right _ (path hd))
  · obtain ⟨x, hx, hd⟩ := List.mem_flatMap.mp hd
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ?_⟩)
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (path hd)

/-! ## Observations -/

/-- An observation with the names of its selections replaced. Its steps along a
run have been evaluated. -/
def ObservationStep.rename (f : String → String) : ObservationStep → ObservationStep
  | .group sel picks => .group (sel.rename f) picks
  | s => s

private theorem pick_rename {f : String → String} {eval read : Term → Option Int} {p : RunPick String}
    (same : ∀ n ∈ p.positions, read (.name (f n)) = eval (.name n)) :
    (p.map f).map (fun x => read (.name x)) = p.map fun x => eval (.name x) := by
  cases p with
  | «at» x => exact congrArg RunPick.at (same x List.mem_cons_self)
  | within lo hi =>
    show RunPick.within (read (.name (f lo))) (read (.name (f hi))) =
      RunPick.within (eval (.name lo)) (eval (.name hi))
    rw [same lo List.mem_cons_self, same hi (List.mem_cons_of_mem _ List.mem_cons_self)]
  | count => rfl

theorem SStep.observed_rename {f : String → String} {eval read : Term → Option Int} {s : SStep}
    (same : ∀ n ∈ SPath.subscripts [s], read (.name (f n)) = eval (.name n)) :
    (s.rename f).observed read = (s.observed eval).rename f := by
  cases s with
  | field | payload => rfl
  | index n =>
    show ((read (.name (f n))).map ObservationStep.index).getD .missing = _
    rw [same n List.mem_cons_self]
    show _ = (((eval (.name n)).map ObservationStep.index).getD .missing).rename f
    cases eval (.name n) <;> rfl

theorem RegionStep.observed_rename {f : String → String} {eval read : Term → Option Int} {s : RegionStep}
    (same : ∀ n ∈ s.positions, read (.name (f n)) = eval (.name n)) :
    (s.map f (SRowSelection.rename f)).observed read = (s.observed eval).rename f := by
  cases s with
  | step s => exact SStep.observed_rename same
  | measure m => rfl
  | select sel picks =>
    have slots : (sel.rename f).slots = sel.slots.rename f := by cases sel <;> rfl
    show ObservationStep.group _ _ = ObservationStep.group _ _
    rw [slots, List.map_map]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    exact pick_rename fun n hn => same n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hn⟩))

/-- A region with its names replaced is observed as before, where the new names
have the values the old ones had. -/
theorem RowRegion.region_rename {f : String → String} {eval read : Term → Option Int} {r : RowRegion}
    (same : ∀ n ∈ r.positions, read (.name (f n)) = eval (.name n)) :
    (r.rename f).region read = (r.region eval).map (ObservationStep.rename f) := by
  unfold RowRegion.region
  rw [r.tail_rename f, List.map_append]
  refine congr (congrArg _ ?_) ?_
  · show (r.path.map (SStep.rename f)).map _ = _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => SStep.observed_rename fun n hn => same n (positions_path ?_)
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp hn
    rw [List.mem_singleton.mp hy] at e
    exact List.mem_filterMap.mpr ⟨s, hs, e⟩
  · rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s hs => RegionStep.observed_rename fun n hn => same n (positions_tail hs hn)

/-- The part a body reaches, in an observation. -/
def reachedStep : ObservationStep → ObservationStep
  | .group (.window p) picks => .group (.window (reachedPart p)) picks
  | s => s

theorem reachedPart_twice (p : String) : reachedPart (reachedPart p) = reachedPart p := by
  unfold reachedPart
  by_cases h1 : p = "last"
  · subst h1; rfl
  by_cases h2 : p = "next"
  · subst h2; rfl
  · simp [h1, h2]

/-- At a call that runs a body, a region is observed as declared, each part as
the body reaches it. A step after `last` or `next` stays a step of each slot,
and one after `filled` or `free` a step of the run. -/
theorem RowRegion.region_reached (eval : Term → Option Int) (r : RowRegion) :
    r.reached.region eval = (r.region eval).map reachedStep := by
  unfold RowRegion.region
  rw [r.tail_reached, List.map_append]
  refine congr (congrArg _ ?_) ?_
  · show r.path.map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    cases s with
    | field | payload => rfl
    | index n =>
      show _ = reachedStep (((eval (.name n)).map ObservationStep.index).getD .missing)
      show ((eval (.name n)).map ObservationStep.index).getD .missing = _
      cases eval (.name n) <;> rfl
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    cases s with
    | step s =>
      cases s with
      | field | payload => rfl
      | index n =>
        show ((eval (.name n)).map ObservationStep.index).getD .missing =
          reachedStep (((eval (.name n)).map ObservationStep.index).getD .missing)
        cases eval (.name n) <;> rfl
    | measure => rfl
    | select sel picks =>
      have same : (picks.map (RunPick.map id)) = picks :=
        (List.map_congr_left fun p _ => p.map_id).trans (List.map_id picks)
      show ObservationStep.group _ _ = reachedStep (.group _ _)
      rw [same]
      cases sel with
      | window p =>
        by_cases h1 : p = "last"
        · subst h1; rfl
        by_cases h2 : p = "next"
        · subst h2; rfl
        · simp [SRowSelection.atBody, SRowSelection.slots, reachedStep, reachedPart, h1, h2]
      | reached p =>
        show _ = ObservationStep.group (.window (reachedPart (reachedPart p))) _
        rw [reachedPart_twice]
        rfl
      | _ => rfl

/-- With no step after it, a part of a window is all a region selects. -/
theorem RowRegion.tail_window (path : SPath) (p : String) :
    ({ path, selection := .window p } : RowRegion).tail = [.select (.window p) []] := by
  show (if SRowSelection.ordered (.window p) then [RegionStep.select (.window p) []]
    else [.select (.window p) []]) = _
  cases SRowSelection.ordered (.window p) <;> rfl

theorem RowRegion.region_window (eval : Term → Option Int) (p : String) :
    ({ path := [], selection := .window p } : RowRegion).region eval = [.group (.window p) []] := by
  unfold RowRegion.region
  rw [RowRegion.tail_window]
  rfl

theorem RowRegion.region_measure (eval : Term → Option Int) (m : String) :
    ({ path := [], selection := .measure m } : RowRegion).region eval = [.measure m] := rfl

/-- With no step after them, `last` and `next` select at a call that runs a body
what `filled` and `free` do. -/
theorem reached_end (eval : Term → Option Int) (path : SPath) (p : String) :
    ({ path, selection := .window p } : RowRegion).reached.region eval =
      ({ path, selection := .window (reachedPart p) } : RowRegion).region eval := by
  rw [RowRegion.region_reached]
  unfold RowRegion.region
  rw [List.map_append]
  refine congr (congrArg _ ?_) ?_
  · rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    cases s with
    | field | payload => rfl
    | index n =>
      show reachedStep (((eval (.name n)).map ObservationStep.index).getD .missing) =
        ((eval (.name n)).map ObservationStep.index).getD .missing
      cases eval (.name n) <;> rfl
  · rw [RowRegion.tail_window, RowRegion.tail_window]
    rfl

theorem RowRegion.positions_rename (f : String → String) (r : RowRegion) :
    (r.rename f).positions = r.positions.map f := by
  have path (p : SPath) : SPath.subscripts (p.map (SStep.rename f)) = p.subscripts.map f := by
    induction p with
    | nil => rfl
    | cons s p ih =>
      cases s with
      | field | payload => exact ih
      | index n => exact congrArg (List.cons (f n)) ih
  have sel (s : SRowSelection) : (s.rename f).positions = s.positions.map f := by cases s <;> rfl
  simp only [RowRegion.rename, RowRegion.positions, path, sel, List.map_append]
  refine congrArg (HAppend.hAppend _) ?_
  induction r.rest with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, path, sel, ih]

theorem RowRegion.positions_reached (r : RowRegion) : r.reached.positions = r.positions := by
  have sel (s : SRowSelection) : s.atBody.positions = s.positions := by
    cases s with
    | window p =>
      show (if _ then SRowSelection.reached p else .window p).positions = _
      split <;> rfl
    | _ => rfl
  simp only [RowRegion.reached, RowRegion.positions, sel]
  refine congrArg (HAppend.hAppend _) ?_
  induction r.rest with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.flatMap_cons, sel, ih]

theorem RowRegion.measured_rename (f : String → String) (r : RowRegion) : (r.rename f).measured = r.measured := by
  obtain ⟨p, sel, q, rest⟩ := r
  have tail : (rest.map fun x => (x.1.rename f, x.2.map (SStep.rename f))).any (fun x => match x.1 with
      | .measure _ => true
      | _ => false) = rest.any fun x => match x.1 with
      | .measure _ => true
      | _ => false := by
    rw [List.any_map]
    refine congrArg (List.any rest) (funext fun x => ?_)
    obtain ⟨s, _⟩ := x
    cases s <;> rfl
  cases sel <;> first | rfl | exact tail

theorem RowRegion.measured_reached (r : RowRegion) : r.reached.measured = r.measured := by
  obtain ⟨p, sel, q, rest⟩ := r
  have tail : (rest.map fun x => (x.1.atBody, x.2)).any (fun x => match x.1 with
      | .measure _ => true
      | _ => false) = rest.any fun x => match x.1 with
      | .measure _ => true
      | _ => false := by
    rw [List.any_map]
    refine congrArg (List.any rest) (funext fun x => ?_)
    obtain ⟨s, _⟩ := x
    cases s with
    | window p =>
      show (match (if (p == "last" || p == "next") = true then SRowSelection.reached p else .window p) with
        | .measure _ => true
        | _ => false) = false
      cases (p == "last" || p == "next") <;> rfl
    | _ => rfl
  cases sel with
  | window p =>
    show RowRegion.measured ⟨_, (if _ then SRowSelection.reached p else .window p), _, _⟩ = _
    split <;> exact tail
  | _ => first | rfl | exact tail

end Kernel
