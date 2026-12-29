import Fixtures.StateJudgments
import Fixtures.SelectedReferences

/-! # Facts at a local invariant after a branch [REL-3, STATE-4] -/

namespace JoinPaths

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

def nested := include_str "JoinPaths/nested.wf"
def equal := include_str "JoinPaths/equal.wf"
def exits := include_str "JoinPaths/exits.wf"

def check (what text : String) (refused : Refusals := {}) : IO Unit := do
  let bad := (Judged.problems { what, text, refused }) ++ unfinished what text (paramsFor [])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

#eval check "nested" nested
#eval check "exits" exits
#eval check "equal" equal
#eval check "delayed" (equal.replace "  invariant low" "  let after = x;\n  invariant low")
#eval check "one arm" (nested.replace "1_u64 <= x" "2_u64 <= x") { invariant := 1 }

open StatementInstances SelectedReferences ArrivalMoments

/-- Run the actual call. Identify each path from the parameters still in
the callee's store and the last row before y, independently of Arrive. -/
private def choices (a b : Nat) : Except String (List (String × Nat)) := do
  let text := nested.replace "  return std::process" s!"  let r = nested(a: {a}_u64, b: {b}_u64);\n  return std::process"
  let run ← followRun DeclaredPlaces.params text
  let rows := run.carries.filterMap fun k => (atPoint k.prev).bind fun f =>
    if f.point.fn == "nested" then some (k, f) else none
  let some ((prior, prev), (k, f)) := (rows.zip (rows.drop 1)).find? (fun pair =>
    pair.2.2.point.pos == [1] && pair.2.2.point.phase == 0) | .error "no arrival at y"
  let expected := if a == 1 then [0, 0, 1, if b == 1 then 0 else 1, 0] else [0]
  unless prev.point.pos == expected do throw s!"unexpected predecessor {prev.point.pos}"
  for (name, n) in [("a", a), ("b", b)] do
    unless k.prev.store.root? (.binding f.act name) == some (.owned (.int 64 false (Int.ofNat n))) do
      throw s!"wrong parameter {name}"
  let some recd := k.records.get ([], f.readAct) | .error "missing arrival record"
  let read := run.read k f
  unless recd.took.all (fun (j, i) => read.took j == some i) do throw "arrivalRead disagrees"
  let some old := prior.records.get ([], prev.readAct) | .error "no previous record"
  let [edge] := run.sym.arrive prev.point f.point | .error "ambiguous machine edge"
  if a == 1 then
    let [.choose j i, .read pos, .choose outer u] := edge.events | throw s!"wrong order {repr edge.events}"
    let readsAt := fun events => edgeReads old.took events == [([0, 0, 2], [(j, i)])]
    let early := [EdgeEvent.choose j i, .choose outer u, .read pos]
    unless readsAt edge.events && !readsAt early && recordEdge old.took early == recd.took do
      throw "prefix did not distinguish early outer choice"
    let [site] := edge.reads | .error "expected exactly one read"
    let some st := stateAt run.sym (ObligationProblem.derives (σ := tracedOf run.d)) site.input.1
      | .error "no state at invariant"
    unless ((st.applyAll site.input.2).rootVer (binderName "x" [0, 0, 0])).isSome do
      throw "x left before the read"
  else
    unless edge.reads.isEmpty && (edgeReads old.took edge.events).isEmpty do throw "bypass read"
  return recd.took

private def paths : Except String Bool := do
  let first ← choices 1 1
  let second ← choices 1 0
  let bypass ← choices 0 0
  match first, second, bypass with
  | [(j, i), (k, t)], [(j', i'), (k', t')], [(outer, u)] =>
    return j != k && j == j' && i != i' && k == k' && t == t' && k == outer && t != u
  | _, _, _ => throw s!"unexpected recorded choices {first}, {second}, {bypass}"

#eval expectRun "nested arrivals" id paths

end JoinPaths
