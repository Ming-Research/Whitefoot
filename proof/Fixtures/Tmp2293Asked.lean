import Whitefoot.ThirdCaseChecks
import Whitefoot.DescribeProof.ClauseReads.Invariants

/-! Temporary measurement of the heap's row check (#2293). Removed before the full check. -/

namespace Kernel
namespace HeapCase.Tmp2293Asked

open ObligationProblem

set_option Elab.async false
set_option profiler true

def linked := link thirdCaseSource (normal 12).inputs

theorem present : linked.isSome := by decide +kernel

def heap := linked.get present

def code := sym heap

def rows : List (State setting × String × List String) :=
  (code.transfers derives).flatMap fun (_, st, acts) =>
    match st with
    | some st => (st.walkActs acts).filterMap fun (here, a) =>
        match a with
        | .row _ r args _ => some (here, r, args)
        | _ => none
    | none => []

def goals (st : State setting) (r : String) (args : List String) : List (State setting × Rel) :=
  match (stateParams heap).rowReading st r args with
  | some (.occurrence inv bounds occ) =>
    match occ.op.select? inv bounds occ.targs occ.tys with
    | some (row, _) =>
      let (view, operands) := st.bindOperands args
      (domainAtom row occ operands).toList.map fun q => (view, q)
    | none => []
  | _ => []

def measure : IO Unit := do
  for (st, r, args) in rows do
    let faults := (judgeRowAct (stateParams heap) derives st r args).length
    IO.println s!"row {r} {args}: {faults} faults, {st.nodes.length} nodes, {st.facts.length} facts"
    for (view, q) in goals st r args do
      let g := Stated.rel q
      let t0 ← IO.monoMsNow
      let plain := derivesStated view [] [] g
      let t1 ← IO.monoMsNow
      let chosen := g.readUses.any fun u => u.selection == some false && u.term.belowSlot
      let selected := derivesSelected view [] [] g
      let t2 ← IO.monoMsNow
      let held := derivesHeld view [] g
      IO.println s!"  {g.readUses.length} reads: stated {plain} ({t1 - t0} ms), selecting {chosen}, selected {selected} ({t2 - t1} ms), held {held}"

#eval measure

end HeapCase.Tmp2293Asked
end Kernel
