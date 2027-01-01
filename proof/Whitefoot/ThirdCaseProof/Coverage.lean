module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.ShareCommon
import all Whitefoot.LayoutSearch
import all Init.Data.Int.Repr
import all Init.Data.String.Search
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.ThirdCaseProof.Arrivals

/-! A witness is proposed from the local machines. Check it against the
actual stores, choices and histories of the extended run. -/

@[expose] public section

namespace Kernel.HeapCase
open Prelude.LinkedPoints

def facts (l : Linked) : FactsSpec setting :=
  { src := l.src, sym := sym l, derives, hist := ValidityDigest.ofTrace, referent := referentBinding }

/-- A return can introduce a symbolic name before its result is bound.
Supply the value returned by the previous row or the latest host reply. -/
def returned (l : Linked) (k : FactsCarry) (m : Machine SourcePt)
    (a : StepArrival SourcePt) : Option (ActId × Wit) := do
  let act := a.frame.act
  let w ← k.wits.lookup act
  let [edge] := (sym l).arrive w.last a.frame.point | none
  let name ← edge.result
  let f ← a.stepped
  let v ← match a.how with
    | .back => do
      let st ← k.prev.strand? a.strand
      let .ok _ _ (.ret vs) := execRow st.reach
        (Code.rowAt l.code (linkedAt f.point) f.act) k.prev.store [] | none
      pure (Held.owned (packResults vs))
    | _ => (m.trace.toList.drop k.prev.trace.size).findSome? fun e =>
      match e.kind with
      | .hostNow _ _ _ out _ _ => some out
      | _ => none
  return (act, { w with own := (name, v) :: w.own.filter (·.1 != name) })

def witnesses (l : Linked) (ms : List (Machine SourcePt)) : List (List (ActId × Wit)) :=
  match ms with
  | [] => []
  | m :: rest =>
    let ks := rest.foldl (fun ks next =>
      match ks with
      | [] => []
      | k :: _ =>
        let as := stepArrivals k.prev next
        let results := as.filterMap (returned l k next)
        let ws := results ++ k.wits.filter fun w => (results.lookup w.1).isNone
        factsFrom (facts l) k.records ws [] as next :: ks) [factsStart (facts l) m]
    ks.reverse.map (·.wits)

def checkPoints (l : Linked) (xs : List (Machine SourcePt)) (ws : List (List (ActId × Wit))) :=
  let c := sym l
  let records := arrivalRecords c.joinOf c.preds c.opens xs
  (List.range xs.length).all fun j =>
    match xs[j]?, records[j]? with
    | some m, some r =>
      (arrivalsAt xs j).all fun a =>
        !(l.src.fn? a.frame.point.fn).isSome ||
          (readyCheck (facts l) r (ValidityDigest.ofTrace m.trace) (ws[j]?.getD [])
            m a.strand a.frame).isEmpty
    | _, _ => false

theorem checkPoints_sound {l : Linked} {xs ws} (checked : checkPoints l xs ws = true)
    {x} (mem : x ∈ projected l xs) (source : l.src.has x.1) :
    ∃ st, stateAt (sym l) derives (SPt.of x.1) = some st ∧ Covers setting st x.2 := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp mem
  have point := List.all_eq_true.mp checked j hj
  split at point
  · rename_i m r hm hr
    simp only [hm, hr] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have ok := List.all_eq_true.mp point a ha
    change (l.src.fn? a.frame.point.fn).isSome = true at source
    simp only [source, Bool.not_true, Bool.false_or, List.isEmpty_iff] at ok
    exact readyCheck_covers ok
  · cases point

def coverage (l : Linked) (start : EntryStart) (run : List M) :=
  checkPoints l ((run.map (extend start)).reverse.map machineOf)
    (witnesses l (run.reverse.map machineOf))

theorem execution_covered {env : Env} {start : EntryStart} {l : Linked} {run : List M}
    (args : start.args = []) (full : comparison l env start = some run)
    (checked : coverage l start run = true) {ms : List M}
    (ex : ExecutionFrom l.code env (startWith l.code start) ms)
    {x} (mem : x ∈ arrivals l ms) (source : l.src.has x.1) :
    ∃ st, stateAt (sym l) derives (SPt.of x.1) = some st ∧ Covers setting st x.2 :=
  checkPoints_sound (l := l) (xs := (run.map (extend start)).reverse.map machineOf)
    (ws := witnesses l (run.reverse.map machineOf)) checked
    (execution_arrival args full ex mem) source

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem coverage_responding (env : Env) (z : Int)
    (caller : List (String × Owned)) (objects : List StartObject) :
    let e := responding env z
    let s : EntryStart := { caller, objects }
    let l := program e.inputs
    (comparison l e s).any (coverage l s) = true := by
  cases caller
  · cases objects <;> run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))
  · run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

theorem coverage_complete {env : Env} (allowed : InputsAllowed env)
    {start : EntryStart} (args : start.args = []) {run : List M}
    (full : comparison (program env.inputs) env start = some run) :
    coverage (program env.inputs) start run = true := by
  have checked : (comparison (program env.inputs) env start).any
      (coverage (program env.inputs) start) = true := by
    obtain ⟨z, _, _, out⟩ := allowed
    obtain ⟨xs, caller, objects⟩ := start
    change xs = [] at args
    subst xs
    rw [← responding_eq env z out]
    exact coverage_responding env z caller objects
  rw [full] at checked
  exact checked

end Kernel.HeapCase

namespace Kernel
open HeapCase

theorem thirdCaseFactsHold : ThirdCaseFactsHold := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨program env.inputs, link_program env.inputs, ?_⟩
  intro ms ex _ x mem source
  exact execution_covered args full (coverage_complete allowed args full) ex mem source

#print axioms thirdCaseFactsHold

end Kernel
