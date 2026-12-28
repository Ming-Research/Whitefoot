import Whitefoot.DescribeProof.HeaderCounters
import Whitefoot.DescribeProof.MeasureCells
import Whitefoot.ObligationProblem.DerivesProof
import Whitefoot.SafetyProof.StatePath
import Whitefoot.SecondCaseBodies
import Whitefoot.SecondCaseLaws
import Whitefoot.StateAcceptance

/-!
# The second program's symbolic code meets the rules of a state path

`secondCaseRules` is what the fold along a `StatePath` asks of the program's setting and
of its symbolic code. The checks below read the code and the states at its
points alone, so none of them speaks of an execution.
-/

namespace SecondCaseRuns

open Kernel StateProof StateProof.Extend DescribeProof.Formed

private theorem sources : MeasureSources secondCaseStateSetting := by
  intro ty m x k src _ r hr y u read
  change r ∈ (match arrayOf? ty with
    | some (_, n) => if m == "len" then [Rel.cmp .eq (.name k) (.lit 64 false n)] else []
    | none => []) at hr
  split at hr
  · split at hr
    · obtain rfl := List.mem_singleton.1 hr
      cases read
    · cases hr
  · cases hr

/-- `EdgeShape`, decided for an act that is no arm of a `match`: the program
has none. -/
private def plainShape (act : Act secondCaseStateSetting) : Bool :=
  match act with
  | .arm .. => false
  | act => sourceShape act

private theorem plainShape_sound {act : Act secondCaseStateSetting} (h : plainShape act = true) : EdgeShape act := by
  cases act with
  | arm => cases h
  | _ => exact h

private def transferActs : Into secondCaseStateSetting SPt → List (Act secondCaseStateSetting)
  | .entry _ => []
  | .step _ acts | .invariant _ acts .. | .header _ acts _ => acts
  | .join _ _ inputs => inputs.flatMap (·.2)
  | .continuation _ before _ after => before ++ after

private theorem shape_of {into : Into secondCaseStateSetting SPt}
    (h : (transferActs into).all plainShape = true) : TransferShape into := by
  have each := List.all_eq_true.1 h
  cases into with
  | entry => trivial
  | join _ _ inputs =>
    exact fun pair hp act ha => plainShape_sound (each act (List.mem_flatMap.2 ⟨pair, hp, ha⟩))
  | _ => exact fun act ha => plainShape_sound (each act ha)

private theorem shapes : (secondCaseSym.table.all fun x => (transferActs x.2).all plainShape) = true := by
  decide +kernel

private theorem nextShapes :
    (secondCaseSym.nexts.all fun x => x.2.all fun pair => pair.2.all plainShape) = true := by
  decide +kernel

/-- The next iteration's batch of each header, beside the first's. -/
private def headerAccepted (into : Into secondCaseStateSetting SPt) (q : SPt) : Bool :=
  match into with
  | .header e eacts h =>
    (stateAt secondCaseSym secondCaseDerives e).all fun est =>
      (headerRejection secondCaseDerives h (est.applyAll eacts)
        ((SymCode.nextInputs secondCaseSym q).filterMap fun (p, acts) =>
          (stateAt secondCaseSym secondCaseDerives p).map (·.applyAll acts))).isNone
  | _ => true

private theorem headerTable : (secondCaseSym.table.all fun x => headerAccepted x.2 x.1) = true := by
  decide +kernel

private theorem statesFormed : (secondCaseStates.all fun x => x.2.WellFormed) = true := by
  decide +kernel

private theorem sorted : secondCaseSym.order = topo secondCaseSym.table := by
  decide +kernel

private theorem distinct : (secondCaseSym.table.map (·.1)).Nodup := by
  decide +kernel

private theorem fed : (secondCaseSym.table.all fun x => x.2.deps.all secondCaseSym.order.contains) = true := by
  decide +kernel

private theorem stepsFormed : (unformedSteps secondCaseSym secondCaseDerives secondCaseStates).isEmpty = true := by
  decide +kernel

/-- A point has an entry in the table or takes no act. -/
private theorem into_cases (q : SPt) :
    SymCode.into secondCaseSym q = .step q [] ∨ (q, SymCode.into secondCaseSym q) ∈ secondCaseSym.table := by
  change ((secondCaseSym.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _ ∨
    (q, ((secondCaseSym.table.find? (·.1 == q)).map (·.2)).getD (.step q [])) ∈ _
  cases found : secondCaseSym.table.find? (·.1 == q) with
  | none => exact .inl rfl
  | some x =>
    have same : x.1 = q := eq_of_beq (List.find?_eq_some_iff_append.1 found).1
    have mem := List.mem_of_find?_eq_some found
    subst same
    exact .inr mem

private theorem headers : HeadersAccepted secondCaseStateSetting secondCaseSym secondCaseDerives := by
  intro q e eacts h est into at_
  rcases into_cases q with none_ | mem
  · rw [into] at none_
    cases none_
  · have ok := List.all_eq_true.1 headerTable _ mem
    rw [into] at ok
    simp only [headerAccepted, at_, Option.all_some, Option.isNone_iff_eq_none] at ok
    exact ok

private def counterApart (into : Into secondCaseStateSetting SPt) : Bool :=
  match into with
  | .header _ _ h => h.counted.all fun b => (referentBinding b.root).isNone
  | _ => true

private theorem counterTable : (secondCaseSym.table.all fun x => counterApart x.2) = true := by
  decide +kernel

/-- No loop of the program counts in the place of a parameter's referent. -/
theorem secondCaseCounters (q p : SPt) (acts : List (Act secondCaseStateSetting)) (h : HeaderInfo)
    (into : SymCode.into secondCaseSym q = .header p acts h) : DescribeProof.HeaderCounters.OwnCounter h := by
  rcases into_cases q with none_ | mem
  · rw [into] at none_
    cases none_
  · have ok := List.all_eq_true.1 counterTable _ mem
    rw [into] at ok
    intro b counted
    simp only [counterApart, counted, Option.all_some, Option.isNone_iff_eq_none] at ok
    exact ok

/-- What the state path's fold asks of the program's setting and code. -/
theorem secondCaseRules : CodeRules secondCaseSym secondCaseDerives where
  laws := SecondCaseLaws.laws
  cells := StateProof.secondCaseCells
  sources := sources
  theory := rfl
  sound := ObligationProblem.derives_sound SecondCaseLaws.laws
  formed := codeFormed_of
    (ordered_of sorted distinct fun e he d hd =>
      List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 fed e he) d hd))
    (List.isEmpty_iff.1 stepsFormed)
  headers := headers
  wellFormed := fun p s h => List.all_eq_true.1 statesFormed (p, s) (mem_of_lookup p s _ h)
  shape := by
    intro q
    rcases into_cases q with none_ | mem
    · rw [none_]
      exact fun _ h => absurd h List.not_mem_nil
    · exact shape_of (List.all_eq_true.1 shapes _ mem)
  next := by
    intro q pair hp act ha
    change pair ∈ (secondCaseSym.nexts.lookup q).getD [] at hp
    cases found : secondCaseSym.nexts.lookup q with
    | none =>
      rw [found] at hp
      cases hp
    | some xs =>
      rw [found] at hp
      have entry := List.all_eq_true.1 nextShapes _ (mem_of_lookup q xs _ found)
      exact plainShape_sound (List.all_eq_true.1 (List.all_eq_true.1 entry pair hp) act ha)

end SecondCaseRuns
