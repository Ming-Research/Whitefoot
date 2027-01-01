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
  refine ⟨u, H.mem, H.external, q, loc, v, sel, H.resolved, H.named, H.value, H.stands, H.selected, ?_⟩
  rw [(same.path actual before).1]
  exact route.storage held target selected nf at_ cut

end Kernel.CallProof
