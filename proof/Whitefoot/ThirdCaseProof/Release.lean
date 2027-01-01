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
public import Whitefoot.ThirdCaseProof.Simulation

/-! Count allocations and check both ends of the move on the complete history. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {env : Env} {run : List M}

/-- Reduce a count locally only when every binding belongs to a new activation. -/
def countFor (start : EntryStart) (m : M) :=
  if m.store.roots.all (fun p => localRoot start.act.2 p.1) then allocations m
  else allocations (extend start m) start

theorem countFor_eq (args : start.args = []) (m : M) :
    countFor start m = allocations (extend start m) start := by
  unfold countFor
  split
  · rename_i fresh
    symm
    apply allocations_retain m
    intro p mem prior
    have localKey := List.all_eq_true.mp fresh p mem
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp prior
    cases hr : p.1 with
    | binding a x =>
      rw [hr] at localKey
      exact (apart_of_entry args (a := a) (of_decide_eq_true localKey)).other x q hq (eq.trans hr)
    | _ => rw [hr] at localKey; cases localKey
  · rfl

def readFor (start : EntryStart) (m : M) (p : Place) :=
  if localRoot start.act.2 p.root then m.store.get? p else (extend start m).store.get? p

theorem readFor_eq (args : start.args = []) (m : M) (p : Place) :
    readFor start m p = (extend start m).store.get? p := by
  unfold readFor
  split
  · rename_i valid
    exact (local_get args (p := p) valid m.store).symm
  · rfl

def transfer (read : M → Place → Option Held) (p q : M) : Bool :=
  (top p).any fun f =>
    let place := Place.binding f.act (binderName "built" [0])
    match read p place with
    | some (.owned v) => v.allocations == 1 && (read q place).isNone &&
        (top q).any fun g => read q (Place.binding g.act "run") == some (.owned v)
    | _ => false

def selected (live : M → Nat) (read : M → Place → Option Held)
    (made moved released : List (M × M)) (last? : Option M) : Bool :=
  match made, moved, released, last? with
  | [(a, b)], [(p, q)], [(r, s)], some last =>
    (top a).any (·.point == .enter 0) && live a == 0 && live b == 1 &&
    transfer read p q && atPoint r "total" [7] 4 && live r == 1 && live s == 0 &&
    frees last == [1] && live last == 0
  | _, _, _, _ => false

def liftPair (start : EntryStart) (p : M × M) := (extend start p.1, extend start p.2)

private theorem selected_eq (args : start.args = []) (a b c : List (M × M)) (d : Option M) :
    selected (countFor start) (readFor start) a b c d =
      selected (fun m => allocations m start) (fun m => m.store.get?)
        (a.map (liftPair start)) (b.map (liftPair start)) (c.map (liftPair start))
        (d.map (extend start)) := by
  match a, b, c, d with
  | [(x,y)], [(p,q)], [(r,s)], some t =>
    simp only [selected, List.map_cons, List.map_nil, liftPair, Option.map_some,
      countFor_eq args, transfer, readFor_eq args, extend_frees args]
    rfl
  | [], _, _, _ | _ :: _ :: _, _, _, _ => rfl
  | [_], [], _, _ | [_], _ :: _ :: _, _, _ => rfl
  | [_], [_], [], _ | [_], [_], _ :: _ :: _, _ => rfl
  | [_], [_], [_], none => rfl

def accounting (start : EntryStart) (ms : List M) :=
  let pairs := ms.zip (ms.drop 1)
  selected (countFor start) (readFor start)
    (pairs.filter fun p => countFor start p.1 < countFor start p.2)
    (pairs.filter fun p => atPoint p.1 "main" [3] && atPoint p.2 "total" [0])
    (pairs.filter fun p => frees p.1 != frees p.2) ms.getLast?

private theorem zip_extend (start : EntryStart) (xs ys : List M) :
    (xs.map (extend start)).zip (ys.map (extend start)) =
      (xs.zip ys).map (liftPair start) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons, List.zip_cons_cons, ih]; rfl

theorem accounting_eq (args : start.args = []) (ms : List M) :
    accounting start ms = ownership (ms.map (extend start)) [3] start := by
  unfold accounting ownership
  dsimp only
  rw [selected_eq args, ← List.map_drop, zip_extend, List.getLast?_map]
  simp only [List.filter_map, Function.comp_def, liftPair, countFor_eq args, extend_frees args]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem accounting_responding (env : Env) (z : Int)
    (caller : List (String × Owned)) (objects : List StartObject) :
    let e := responding env z
    let s : EntryStart := { caller, objects }
    (comparison (linkedProgram e.inputs) e s).any (fun xs => accounting s xs.reverse) = true := by
  cases caller
  · cases objects <;> run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))
  · run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

theorem accounted (allowed : InputsAllowed env) (args : start.args = [])
    (full : comparison (linkedProgram env.inputs) env start = some run) :
    ownership (fromStart (run.map (extend start))) [3] start = true := by
  have checked : (comparison (linkedProgram env.inputs) env start).any
      (fun xs => accounting start xs.reverse) = true := by
    obtain ⟨z, _, _, out⟩ := allowed
    obtain ⟨xs, caller, objects⟩ := start
    change xs = [] at args
    subst xs
    rw [← responding_eq env z out]
    exact accounting_responding env z caller objects
  rw [full] at checked
  rw [fromStart, ← List.map_reverse, ← accounting_eq args]
  exact checked

end Kernel.HeapCase

namespace Kernel
open HeapCase

theorem thirdCaseRelease : ThirdCaseRelease := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨linkedProgram env.inputs, link_program env.inputs, ?_⟩
  intro m tail ex ended ordinary
  have p := compareExecution (fun _ _ h => (prefix_properties args full h).2.1) ex
  obtain ⟨k, x, xs, _, rfl, rfl, checked⟩ := prefix_scan args full (p.normalPrefix ordinary)
  rcases (scan_step args checked).2.2.2 with ⟨_, rfl, _⟩ | ⟨live, _⟩
  · exact accounted allowed args full
  · change x.ended.isSome = true at ended
    simp [live] at ended

#print axioms thirdCaseRelease

end Kernel
