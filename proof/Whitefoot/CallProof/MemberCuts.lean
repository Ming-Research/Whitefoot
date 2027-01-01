module

public import Whitefoot.CallProof.MemberListed
public import Whitefoot.CallProof.MemberBases

/-! # The storage above a member's data and position words [REF-4] -/

@[expose] public section


namespace Kernel.CallProof

open Joins

variable {T Q : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {S : Store} {act : ActId} {tg : Nat × String → Option Sel}
  {whole l : Loc T} {actual : Sel} {i : Nat} {step : StepR T} {w : Place}

omit [DecidableEq T] in
/-- Before a word, the walk has taken an unchanged prefix of the
original steps. Widening the final window part cannot change that prefix. -/
private theorem word_cut {ss ws : List (StepR T)} (mem : ws ∈ positionSteps tc ss)
    (at_ : (stepsDuringCall ws)[i]? = some step) :
    (stepsDuringCall ws).take i = ss.take i ∧ ss.take i = (stepsDuringCall ss).take i := by
  obtain ⟨k, x, d, hx, _, rfl⟩ := ViewsProof.mem_positionSteps.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have same : stepsDuringCall (ss.take k ++ [.measure d]) = ss.take k ++ [.measure d] :=
    during_append (List.cons_ne_nil _ []) _
  rw [same] at at_ ⊢
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_append, List.length_singleton, List.length_take] at bound
  have le : i ≤ k := by omega
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_eq_left le]
  refine ⟨rfl, ?_⟩
  have ne : ss.drop i ≠ [] := fun h => by have := List.drop_eq_nil_iff.mp h; omega
  conv => rhs; rw [← List.take_append_drop i ss, during_append ne, List.take_append_of_le_length
    (by rw [List.length_take]; omega), List.take_take, Nat.min_self]

/-- A descriptor read can turn off at the anchor of a captured
target, or below the target. Both walks have the original selection
under every storage they visit when it is ordinary, even for an empty range. -/
theorem Route.storage (route : Route tc whole l)
    (held : whole.duringCall.heldAt tc val S act tg = true)
    (target : whole.duringCall.targetHeld tc val S act tg = true)
    (selected : whole.duringCall.select tc val S act tg = some actual)
    (nf : actual.inFrozen = false)
    (at_ : (walkSteps l)[i]? = some step)
    (cut : ((walkSteps l).take i).foldl (ovStep tc val S) (walkBase S act tg l) = some (.one w)) :
    w.covers actual.storage = true := by
  have known : ∀ n, (whole.duringCall.known.steps.take n).foldl (ovStep tc val S)
      (rootSel S act whole.duringCall.known.root) = some (.one w) → w.covers actual.storage = true := by
    intro n here
    have enc : Encloses ((whole.duringCall.known.steps.take n).foldl (ovStep tc val S)
      (rootSel S act whole.duringCall.known.root)) actual.places actual.base? :=
      (ViewsProof.cut_of_held held target selected n).facts.2.1.outside
    rw [here] at enc
    have under := ViewsProof.storage_covers enc
    cases actual with
    | one z => exact under.1 z (List.mem_singleton.mpr rfl) nf
    | elems b es => exact under.2 b rfl nf
  cases whole with
  | path path =>
    apply known i
    rcases route with rfl | mem
    · exact cut
    obtain ⟨ws, word, rfl⟩ := List.mem_map.mp mem
    obtain ⟨eq, wide⟩ := word_cut (i := i) (step := step) word at_
    rw [walkSteps, eq.trans wide] at cut
    exact cut
  | cover a t ss m =>
    have plain : .deref ∉ stepsDuringCall ss := by
      simp only [Loc.duringCall, Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
      intro h
      rw [List.contains_iff_mem.mpr h] at held
      cases held.1.2
    have below := cut_storage (val := val) (S := S) (start := tg t) (sel := actual)
      (tc := tc) (i := i) (w := w) plain
    rcases route with rfl | mem
    · exact below cut selected nf
    rcases List.mem_append.mp mem with front | back
    · obtain ⟨ws, word, rfl⟩ := List.mem_map.mp front
      have eq := (word_cut (i := i) (step := step) word at_).1
      rw [walkSteps, eq] at cut
      exact known i cut
    · obtain ⟨ws, word, rfl⟩ := List.mem_map.mp back
      obtain ⟨eq, wide⟩ := word_cut (i := i) (step := step) word at_
      rw [walkSteps, eq.trans wide] at cut
      exact below cut selected nf

theorem ListedSelection.base {view : LaunchReading SourcePt Q T} {m : Machine SourcePt}
    {g : Frame SourcePt} {k : Nat} {u : FootAccess Q} {q : Q} {loc : Loc T} {v : Valuation} {sel : Sel}
    (H : ListedSelection view m g k u q loc v sel)
    (same : ReadTogether view m g tc val tg whole loc v sel)
    (route : Route tc whole l)
    (held : whole.duringCall.heldAt tc val S act tg = true)
    (target : whole.duringCall.targetHeld tc val S act tg = true)
    (selected : whole.duringCall.select tc val S act tg = some actual)
    (before : whole.duringCall.select tc val m.store g.act tg = some actual)
    (nf : actual.inFrozen = false)
    (at_ : (walkSteps l)[i]? = some step)
    (cut : ((walkSteps l).take i).foldl (ovStep tc val S) (walkBase S act tg l) = some (.one w)) :
    ListedBase view m g k w := by
  refine ⟨u, H.mem, H.external, q, loc, v, sel, H.resolved, H.named, H.value, H.stands, H.selected, .inl ?_⟩
  rw [(same.path actual before).1]
  exact route.storage held target selected nf at_ cut


/-- A successful read of a descriptor in the later store requires a
single owner. Its prefix has the same kind at entry, even if an offset
selects a different slot. -/
private theorem word_at_start {ss ws : List (StepR T)} {start : Option Sel}
    {E : Store} {x : Sel} (mem : ws ∈ positionSteps tc ss)
    (nd : .deref ∉ stepsDuringCall ws)
    (prefixes : ∀ n, n < ss.length → ∃ z, (ss.take n).foldl (ovStep tc val S) start = some z)
    (hit : (stepsDuringCall ws).foldl (ovStep tc val E) start = some x) :
    ∃ p, (stepsDuringCall ws).foldl (ovStep tc val S) start = some (.one p) := by
  obtain ⟨k, a, d, at_, hd, rfl⟩ := ViewsProof.mem_positionSteps.mp mem
  have same : stepsDuringCall (ss.take k ++ [.measure d]) = ss.take k ++ [.measure d] :=
    during_append (List.cons_ne_nil _ []) _
  rw [same] at nd hit ⊢
  obtain ⟨z, early⟩ := prefixes k (List.getElem?_eq_some_iff.mp at_).1
  rw [List.foldl_append] at hit ⊢
  rw [early]
  cases start with
  | none => rw [ov_none] at early; cases early
  | some u =>
    have plain : .deref ∉ ss.take k := fun h => nd (List.mem_append_left _ h)
    cases late : (ss.take k).foldl (ovStep tc val E) (some u) with
    | none => rw [late] at hit; cases hit
    | some b =>
      rw [late] at hit
      have kind := (RowComparison.walk_kind plain early).trans (RowComparison.walk_kind plain late).symm
      cases b with
      | one p =>
        cases z with
        | one q => exact ⟨q.below [d], rfl⟩
        | elems => cases kind
      | elems base es =>
        change selStep tc val E (.elems base es) (.measure d) = some x at hit
        simp [selStep, (ViewsProof.word_index hd).2] at hit

omit [DecidableEq T] in
private theorem wide_prefix {ss : List (StepR T)} {start : Option Sel} {x : Sel}
    (walk : (stepsDuringCall ss).foldl (ovStep tc val S) start = some x)
    (n : Nat) (lt : n < ss.length) : ∃ z, (ss.take n).foldl (ovStep tc val S) start = some z := by
  have ne : ss.drop n ≠ [] := fun h => by have := List.drop_eq_nil_iff.mp h; omega
  rw [← List.take_append_drop n ss, during_append ne, List.foldl_append] at walk
  cases h : (ss.take n).foldl (ovStep tc val S) start with
  | some z => exact ⟨z, rfl⟩
  | none => rw [h, ov_none] at walk; cases walk

theorem walk_selected (sel : l.duringCall.select tc val S act tg = some actual) :
    (walkSteps l).foldl (ovStep tc val S) (walkBase S act tg l) = some actual := by
  cases l <;> exact sel

theorem Route.word_start {E : Store} {x : Sel} (mem : l ∈ whole.positionReads tc)
    (held : whole.duringCall.heldAt tc val S act tg = true)
    (target : whole.duringCall.targetHeld tc val S act tg = true)
    (selected : whole.duringCall.select tc val S act tg = some actual)
    (nd : .deref ∉ walkSteps l)
    (hit : (walkSteps l).foldl (ovStep tc val E) (walkBase S act tg l) = some x) :
    ∃ p, l.duringCall.select tc val S act tg = some (.one p) := by
  cases whole with
  | path a =>
    obtain ⟨ws, word, rfl⟩ := List.mem_map.mp mem
    exact word_at_start (val := val) (E := E) (start := rootSel S act a.root) word nd
      (wide_prefix (S := S) (x := actual) selected) hit
  | cover a t ss m =>
    rcases List.mem_append.mp mem with front | back
    · obtain ⟨ws, word, rfl⟩ := List.mem_map.mp front
      exact word_at_start (val := val) (S := S) (E := E) (start := rootSel S act a.root) word nd
        (fun n _ => ViewsProof.selected_at_cut (ViewsProof.cut_of_held held target selected n)) hit
    · obtain ⟨ws, word, rfl⟩ := List.mem_map.mp back
      exact word_at_start (val := val) (E := E) (start := tg t) word nd
        (wide_prefix (S := S) (x := actual) selected) hit

omit [DecidableEq T] in
/-- The actual access has an ordinary root. The part of its route
after this cut therefore contains no crossing. -/
theorem cut_ordinary {ss : List (StepR T)} {start : Option Sel}
    (nd : .deref ∉ ss) (nc : .content ∉ ss) (nf : w.root.isFrozen = false)
    (cut : (ss.take i).foldl (ovStep tc val S) start = some (.one w))
    (finish : ss.foldl (ovStep tc val S) start = some actual) : actual.inFrozen = false := by
  rw [← List.take_append_drop i ss, List.foldl_append, cut] at finish
  have roots : (Sel.one w).RootsIn (fun r => r.isFrozen = false) := by
    constructor
    · intro p hp
      cases List.mem_singleton.mp hp
      exact nf
    · intro b hb
      cases hb
  have kept := fold_roots roots (fun h => nd (List.mem_of_mem_drop h)) finish
    (fun h => False.elim (nc (List.mem_of_mem_drop h)))
  cases actual with
  | one p => exact kept.1 p List.mem_cons_self
  | elems b es => exact kept.2 b rfl

end Kernel.CallProof
