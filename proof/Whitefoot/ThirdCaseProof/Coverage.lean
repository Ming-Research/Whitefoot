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

/-- The caller's object creations and handle shares do not bind or invalidate references. -/
theorem extend_digest {start : EntryStart} (args : start.args = []) (m : M) :
    ValidityDigest.ofTrace (extend start m).trace = ValidityDigest.ofTrace m.trace := by
  let keep := fun e : Event => match e.kind with
    | .create _ | .share _ => none
    | _ => some e
  have init := initial_filter args keep (by intro i; rfl) (by intro i; rfl)
  have unchanged (es : List Event) (empty : es.filterMap keep = []) :
      es.foldl ValidityDigest.step [] = [] := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have quiet := List.filterMap_eq_nil_iff.mp empty e List.mem_cons_self
      have rest := List.filterMap_eq_nil_iff.mpr (fun x hx =>
        List.filterMap_eq_nil_iff.mp empty x (List.mem_cons_of_mem e hx))
      have step : ValidityDigest.step [] e = [] := by
        cases h : e.kind <;> simp [keep, h] at quiet <;> simp [ValidityDigest.step, invEvOf, h]
      rw [List.foldl_cons, step, ih rest]
  simp only [ValidityDigest.ofTrace, extend, Array.toList_append, List.foldl_append, unchanged _ init]

/-- Check current bindings before appending caller roots. Check entry snapshots
and facts with the full stores. Even a binding consumed by a move must
agree with the valuation, so a failed lookup also needs separation. -/
def checkFrame (start : EntryStart) (l : Linked) (m : M) (r : ArrivalState SourcePt)
    (ws : List (ActId × Wit)) (a : StepArrival SourcePt) : Bool :=
  let f := a.frame
  match stateAt (sym l) derives (SPt.of f.point) with
  | none => false
  | some st =>
    let read := arrivalRead setting ValidityDigest.ofTrace referentBinding (some r)
      a.strand f (machineOf m)
    let v := witnessValuation l.src read f.act f.point ((ws.lookup f.act).getD { last := f.point })
    let memo := evalAll setting v st
    let fr := frameOf setting st memo read.entry (retain start m.store) read.history
    (ArrivalState.get r (recordKey a.strand f)).isSome &&
    (st.joins.all fun e => (joinProblems v e).isEmpty) &&
    (st.roots.all fun rv =>
      (st.formal? rv.1).isNone && (read.place rv.1).any (fun p => localRoot start.act.2 p.root) &&
        (rootProblems setting st read memo rv.1 rv.2).isEmpty) &&
    st.facts.all fun fact => (factProblems setting st v memo fr fact).isEmpty

theorem checkFrame_sound {start : EntryStart} (args : start.args = []) {l : Linked}
    {m : M} {r : ArrivalState SourcePt} {ws} {a : StepArrival SourcePt}
    (ok : checkFrame start l m r ws a = true) :
    ∃ st, stateAt (sym l) derives (SPt.of a.frame.point) = some st ∧
      Covers setting st (arrivalRead setting ValidityDigest.ofTrace referentBinding (some r)
        a.strand a.frame (machineOf (extend start m))) := by
  unfold checkFrame at ok
  dsimp only at ok
  split at ok
  · cases ok
  rename_i st here
  let read := arrivalRead setting ValidityDigest.ofTrace referentBinding (some r)
    a.strand a.frame (machineOf m)
  let v := witnessValuation l.src read a.frame.act a.frame.point
    ((ws.lookup a.frame.act).getD { last := a.frame.point })
  obtain ⟨both, holds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first, roots⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨record, joins⟩ := Bool.and_eq_true_iff.mp first
  have eq : arrivalRead setting ValidityDigest.ofTrace referentBinding (some r)
      a.strand a.frame (machineOf (extend start m)) =
      { read with store := retain start m.store } := by
    obtain ⟨rec_, found⟩ := Option.isSome_iff_exists.mp record
    simp only [read, arrivalRead, Option.bind_some, found, Option.map_some,
      Option.getD_some, Prelude.LinkedPoints.machineOf, extend_digest args]
    rfl
  rw [eq]
  refine ⟨st, here, v, rfl, rfl, ?_, ?_, ?_⟩
  · intro e he
    exact joinProblems_nil (List.isEmpty_iff.mp (List.all_eq_true.mp joins e he))
  · intro rv hr
    obtain ⟨ordinary, good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots rv hr)
    obtain ⟨noFormal, fresh⟩ := Bool.and_eq_true_iff.mp ordinary
    have none := Option.isNone_iff_eq_none.mp noFormal
    obtain ⟨p, hp, agree⟩ := rootProblems_nil (List.isEmpty_iff.mp good)
    refine ⟨p, hp, ?_⟩
    rw [hp] at fresh
    simp only [RootAgreement, none] at agree ⊢
    simp only [local_get args (p := p) fresh]
    exact agree
  · intro fact hf
    exact factProblems_nil (List.isEmpty_iff.mp (List.all_eq_true.mp holds fact hf))

def checkPoints (start : EntryStart) (l : Linked) (ms : List M) (ws : List (List (ActId × Wit))) :=
  let xs := ms.map (machineOf ∘ extend start)
  let c := sym l
  let records := arrivalRecords c.joinOf c.preds c.opens xs
  (List.range xs.length).all fun j =>
    match ms[j]?, records[j]? with
    | some m, some r =>
      (arrivalsAt xs j).all fun a =>
        !(l.src.fn? a.frame.point.fn).isSome || checkFrame start l m r (ws[j]?.getD []) a
    | _, _ => false

def coverage (l : Linked) (start : EntryStart) (run : List M) :=
  checkPoints start l run.reverse (witnesses l (run.reverse.map machineOf))

theorem execution_covered {env : Env} {start : EntryStart} {l : Linked} {run : List M}
    (args : start.args = []) (full : comparison l env start = some run)
    (checked : coverage l start run = true) {ms : List M}
    (ex : ExecutionFrom l.code env (startWith l.code start) ms)
    {x} (mem : x ∈ arrivals l ms) (source : l.src.has x.1) :
    ∃ st, stateAt (sym l) derives (SPt.of x.1) = some st ∧ Covers setting st x.2 := by
  have here := execution_arrival args full ex mem
  change x ∈ projected l ((run.map (extend start)).reverse.map machineOf) at here
  rw [← List.map_reverse, List.map_map] at here
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp here
  have point := List.all_eq_true.mp checked j hj
  split at point
  · rename_i m r hm hr
    simp only [List.getElem?_map, hm, Option.map_some, Function.comp_apply, hr] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have ok := List.all_eq_true.mp point a ha
    change (l.src.fn? a.frame.point.fn).isSome = true at source
    simp only [source, Bool.not_true, Bool.false_or] at ok
    exact checkFrame_sound args ok
  · cases point

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem coverage_responding (env : Env) (z : Int)
    (caller : List (String × Owned)) (objects : List StartObject) :
    let e := responding env z
    let s : EntryStart := { caller, objects }
    let l := linkedProgram e.inputs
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
    (full : comparison (linkedProgram env.inputs) env start = some run) :
    coverage (linkedProgram env.inputs) start run = true := by
  have checked : (comparison (linkedProgram env.inputs) env start).any
      (coverage (linkedProgram env.inputs) start) = true := by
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
  refine ⟨linkedProgram env.inputs, link_program env.inputs, ?_⟩
  intro ms ex _ x mem source
  exact execution_covered args full (coverage_complete allowed args full) ex mem source

#print axioms thirdCaseFactsHold

end Kernel
