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
of its symbolic code, and `rulesOf` gives it of another code in the same setting
from the same checks. They read the code and the states at its points alone, so
none of them speaks of an execution.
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

/-- The next iteration's batch of each header, beside the first's. -/
private def headerAccepted (c : SrcCode secondCaseStateSetting) (into : Into secondCaseStateSetting SPt) (q : SPt) :
    Bool :=
  match into with
  | .header e eacts h =>
    (stateAt c secondCaseDerives e).all fun est =>
      (headerRejection secondCaseDerives h (est.applyAll eacts)
        ((SymCode.nextInputs c q).filterMap fun (p, acts) =>
          (stateAt c secondCaseDerives p).map (·.applyAll acts))).isNone
  | _ => true

/-- What `rulesOf` reads of the tables of a code in the program's setting. -/
structure RuleTables (c : SrcCode secondCaseStateSetting) : Prop where
  shapes : (c.table.all fun x => (transferActs x.2).all plainShape) = true
  nextShapes : (c.nexts.all fun x => x.2.all fun pair => pair.2.all plainShape) = true
  headers : (c.table.all fun x => headerAccepted c x.2 x.1) = true
  states : ((statesOf c secondCaseDerives).all fun x => x.2.WellFormed) = true
  sorted : c.order = topo c.table
  distinct : (c.table.map (·.1)).Nodup
  fed : (c.table.all fun x => x.2.deps.all c.order.contains) = true
  steps : (unformedSteps c secondCaseDerives (statesOf c secondCaseDerives)).isEmpty = true

/-- A point has an entry in the table or takes no act. -/
private theorem into_cases (c : SrcCode secondCaseStateSetting) (q : SPt) :
    SymCode.into c q = .step q [] ∨ (q, SymCode.into c q) ∈ c.table := by
  change ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _ ∨
    (q, ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])) ∈ _
  cases found : c.table.find? (·.1 == q) with
  | none => exact .inl rfl
  | some x =>
    have same : x.1 = q := eq_of_beq (List.find?_eq_some_iff_append.1 found).1
    have mem := List.mem_of_find?_eq_some found
    subst same
    exact .inr mem

private theorem headers_of {c : SrcCode secondCaseStateSetting} (tables : RuleTables c) :
    HeadersAccepted secondCaseStateSetting c secondCaseDerives := by
  intro q e eacts h est into at_
  rcases into_cases c q with none_ | mem
  · rw [into] at none_
    cases none_
  · have ok := List.all_eq_true.1 tables.headers _ mem
    rw [into] at ok
    simp only [headerAccepted, at_, Option.all_some, Option.isNone_iff_eq_none] at ok
    exact ok

/-- What the state path's fold asks of a code in the program's setting. -/
theorem rulesOf {c : SrcCode secondCaseStateSetting} (tables : RuleTables c) : CodeRules c secondCaseDerives where
  laws := SecondCaseLaws.laws
  cells := StateProof.secondCaseCells
  sources := sources
  theory := rfl
  sound := ObligationProblem.derives_sound SecondCaseLaws.laws
  formed := codeFormed_of
    (ordered_of tables.sorted tables.distinct fun e he d hd =>
      List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 tables.fed e he) d hd))
    (List.isEmpty_iff.1 tables.steps)
  headers := headers_of tables
  wellFormed := fun p s h => List.all_eq_true.1 tables.states (p, s) (mem_of_lookup p s _ h)
  shape := by
    intro q
    rcases into_cases c q with none_ | mem
    · rw [none_]
      exact fun _ h => absurd h List.not_mem_nil
    · exact shape_of (List.all_eq_true.1 tables.shapes _ mem)
  next := by
    intro q pair hp act ha
    change pair ∈ (c.nexts.lookup q).getD [] at hp
    cases found : c.nexts.lookup q with
    | none =>
      rw [found] at hp
      cases hp
    | some xs =>
      rw [found] at hp
      have entry := List.all_eq_true.1 tables.nextShapes _ (mem_of_lookup q xs _ found)
      exact plainShape_sound (List.all_eq_true.1 (List.all_eq_true.1 entry pair hp) act ha)

private def counterApart (into : Into secondCaseStateSetting SPt) : Bool :=
  match into with
  | .header _ _ h => h.counted.all fun b => (referentBinding b.root).isNone
  | _ => true

/-- No loop of a code counts in the place of a parameter's referent. -/
theorem countersOf {c : SrcCode secondCaseStateSetting} (table : (c.table.all fun x => counterApart x.2) = true)
    (q p : SPt) (acts : List (Act secondCaseStateSetting)) (h : HeaderInfo)
    (into : SymCode.into c q = .header p acts h) : DescribeProof.HeaderCounters.OwnCounter h := by
  rcases into_cases c q with none_ | mem
  · rw [into] at none_
    cases none_
  · have ok := List.all_eq_true.1 table _ mem
    rw [into] at ok
    intro b counted
    simp only [counterApart, counted, Option.all_some, Option.isNone_iff_eq_none] at ok
    exact ok

theorem secondCaseCounters (q p : SPt) (acts : List (Act secondCaseStateSetting)) (h : HeaderInfo)
    (into : SymCode.into secondCaseSym q = .header p acts h) : DescribeProof.HeaderCounters.OwnCounter h :=
  countersOf (by decide +kernel) q p acts h into

/-- What the state path's fold asks of the program's setting and code. -/
theorem secondCaseRules : CodeRules secondCaseSym secondCaseDerives := rulesOf {
  shapes := by decide +kernel
  nextShapes := by decide +kernel
  headers := by decide +kernel
  states := by decide +kernel
  sorted := by decide +kernel
  distinct := by decide +kernel
  fed := by decide +kernel
  steps := by decide +kernel }

end SecondCaseRuns
