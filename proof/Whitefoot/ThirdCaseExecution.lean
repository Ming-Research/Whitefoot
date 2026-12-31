module

public import Whitefoot.ThirdCaseState
public import Whitefoot.Prelude.LinkedPoints
public import Whitefoot.Safety

/-! The heap case's execution goals. Only symbolic arrivals forget the
distinction between a supplied point and a reserved source point. -/

@[expose] public section


namespace Kernel
namespace HeapCase

open Prelude Prelude.LinkedPoints

abbrev M := Machine (CallPoint SourcePt)

def arrivals (l : Linked) (ms : List M) :=
  let c := sym l
  arrivalsOf setting ValidityDigest.ofTrace c.joinOf c.preds c.opens referentBinding
    ((fromStart ms).map machineOf)

def normal (n : Int) : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned (exitStatusValue n) } }

/-- The sole nonwaiting host call has no written arguments. Allow any
well-typed reply here so that the argument proof is independent of it.
Appendix B's correspondence is imposed separately on the history. -/
def InputsAllowed (env : Env) : Prop :=
  ∃ n : Int, 0 ≤ n ∧ n < 256 ∧ env.inputs.hostOutcome [] 0 = .owned (exitStatusValue n)

def StatusHistory (m : M) : Prop :=
  ∀ e ∈ m.trace.toList, ∀ n k out ws acc,
    e.kind = .hostNow exitFn.name [.int 8 false n] k out ws acc →
      out = .owned (exitStatusValue n) ∧ ws = []

def ForRuns (goal : Linked → Env → EntryStart → Prop) : Prop :=
  ∀ env, InputsAllowed env → ∀ start : EntryStart, start.Formed → start.args = [] →
    ∃ l, link thirdCaseSource env.inputs = some l ∧ goal l env start

/-- Both exit_status and the entry return take a host turn. Only the
return takes an ending turn. Check the order for the pending step. -/
def orderBlocked (env : Env) (m : M) (code : LinkedCode SourcePt) : Bool :=
  match stepStrand code env m [] with
  | .next _ effects =>
    (effects.contains .host && !namesNext [] env.inputs.hostOrder[m.hostDone]?) ||
    (effects.contains .ending && !namesNext [] env.inputs.firstEnd[m.ends]?)
  | _ => false

def top (m : M) := (m.strand? []).bind (·.frames.head?)

/-- A caller can retain roots even when main has no parameters. -/
def allocations (m : M) (start : EntryStart := {}) : Nat :=
  let prior := start.roots.map (·.1)
  (m.store.roots.map fun x => if prior.contains x.1 then 0 else match x.2 with
    | .owned v => v.allocations
    | _ => 0).sum

def frees (m : M) : List Nat :=
  m.trace.toList.filterMap fun e => match e.kind with
    | .free n => some n
    | _ => none

def replies (m : M) : List (String × List Owned × Nat × Held × List Held) :=
  m.trace.toList.filterMap fun e => match e.kind with
    | .hostNow fn args k v ws _ => some (fn, args, k, v, ws)
    | _ => none

def atPoint (m : M) (fn : String) (pos : SPos) (phase := 0) : Bool :=
  (top m).any fun f => f.point == .source { fn, pos, phase }

/-- On a complete run, count the one increase of live allocations, observe
the very same cell across the move and locate the one free on a return.
Machines here are in chronological order. -/
def ownership (ms : List M) (movePos : SPos := [3]) (start : EntryStart := {}) : Bool :=
  let live := fun m => allocations m start
  let pairs := ms.zip (ms.drop 1)
  let made := pairs.filter fun (a, b) => live a < live b
  let moved := pairs.filter fun (a, b) => atPoint a "main" movePos && atPoint b "total" [0]
  let released := pairs.filter fun (a, b) => frees a != frees b
  match made, moved, released, ms.getLast? with
  | [(a, b)], [(p, q)], [(r, s)], some last =>
    (top a).any (·.point == .enter 0) && live a == 0 && live b == 1 &&
    (top p).any (fun f =>
      let place := Place.binding f.act (binderName "built" [0])
      match p.store.get? place with
      | some (.owned v) => v.allocations == 1 && (q.store.get? place).isNone &&
          (top q).any fun g => q.store.get? (Place.binding g.act "run") == some (.owned v)
      | _ => false) &&
    atPoint r "total" [7] 4 && live r == 1 && live s == 0 &&
    frees last == [1] && live last == 0
  | _, _, _, _ => false

end HeapCase
open HeapCase

def ThirdCaseNeverStuck : Prop :=
  ForRuns fun l env start =>
    ∀ m, Reaches l.code env (startWith l.code start) m →
      ∀ s why, stepStrand l.code env m s ≠ .stop (.stuck why)

def ThirdCaseRaceFree : Prop :=
  ForRuns fun l env start =>
    ∀ m, Reaches l.code env (startWith l.code start) m → ¬ Race m.trace

def ThirdCaseFactsHold : Prop :=
  ForRuns fun l env start =>
    ∀ ms, ExecutionFrom l.code env (startWith l.code start) ms → (∀ m ∈ ms, NoneTaken m) →
      ∀ x ∈ arrivals l ms, l.src.has x.1 →
        ∃ st, stateAt (sym l) derives (SPt.of x.1) = some st ∧ Covers setting st x.2

/-- Every runnable strand is the root. Every execution has bounded length,
and a maximal one ends, exhausts resources or is blocked by input order. -/
def ThirdCaseProgress : Prop :=
  ForRuns fun l env start =>
    ∃ bound : Nat, ∀ m tail, ExecutionFrom l.code env (startWith l.code start) (m :: tail) →
      tail.length ≤ bound ∧
      (∀ s next es, stepStrand l.code env m s = .next next es → s = []) ∧
      (Final l.code env m → m.ended.isSome ∨ m.exhausted env ∨
        orderBlocked env m l.code)

def ThirdCaseRelease : Prop :=
  ForRuns fun l env start =>
    ∀ m tail, ExecutionFrom l.code env (startWith l.code start) (m :: tail) →
      m.ended.isSome → m.endedByHost = false → ownership (fromStart (m :: tail)) [3] start = true

def ThirdCaseStatus : Prop :=
  ForRuns fun l env start =>
    ∀ m, Reaches l.code env (startWith l.code start) m →
      (∀ r ∈ replies m, r = (exitFn.name, [.int 8 false 12], 0, env.inputs.hostOutcome [] 0, [])) ∧
      (m.ended.isSome → m.endedByHost = false →
        replies m = [(exitFn.name, [.int 8 false 12], 0, env.inputs.hostOutcome [] 0, [])] ∧
        m.ended = some [env.inputs.hostOutcome [] 0] ∧
        (StatusHistory m → m.ended = some [(.owned (exitStatusValue 12))]))

def ThirdCaseNormal : Prop :=
  let env := normal 12
  InputsAllowed env ∧ ∃ l, link thirdCaseSource env.inputs = some l ∧
    (∀ m, Reaches l.code env (startWith l.code {}) m → StatusHistory m) ∧
    ∃ m tail, ExecutionFrom l.code env (startWith l.code {}) (m :: tail) ∧
      m.ended = some [(.owned (exitStatusValue 12))] ∧ m.endedByHost = false ∧
      ownership (fromStart (m :: tail)) = true ∧
      replies m = [(exitFn.name, [.int 8 false 12], 0, .owned (exitStatusValue 12), [])]

end Kernel
