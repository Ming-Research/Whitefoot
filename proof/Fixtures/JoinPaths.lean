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

#eval check "wrong field" (exits.replace "  return q^;" "  invariant wrong: q^ == 1_u64;\n  return q^;")
  { invariant := 1 }
#eval check "outer bypass" (nested.replace "  let y = a;" "  invariant inside: a == 1_u64;\n  let y = a;")
  { invariant := 1 }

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


/-- Check the facts before each of the two adjacent inequalities.
The first receives the join directly. Only the second can use low. -/
private def sequenceFacts : Bool := Id.run do
  let some tree := treeOf equal | return false
  let c := symOf tree none (paramsFor [])
  let rows := c.table.filterMap fun (q, into) =>
    match into with
    | .invariant p acts _ site => some (site, q, p, acts)
    | _ => none
  let some (low, first, fork, []) := rows.find? (·.1 == "invariant [2]") | return false
  let some (high, second, prior, acts) := rows.find? (·.1 == "invariant [3]") | return false
  let some (.join _ _ [_, _]) := c.table.lookup fork | return false
  let some before := stateAt c srcDerives fork | return false
  let some mid := stateAt c srcDerives prior | return false
  let some final := stateAt c srcDerives second | return false
  let targets := fun (s : State (sourceStateSettingOf (typeDeclsOf tree))) =>
    (s.facts.filter (·.source == .invariant)).map (·.id)
  return prior == first && targets before == [] && targets (mid.applyAll acts) == [low] &&
    targets final == [low, high]

#guard sequenceFacts

private def chosen := include_str "JoinPaths/chosen.wf"

/-- Supply the prelude variants to the fragment reader in both trials.
Only the separate whole-array control changes the source's effect row. -/
private def indexCheck (text : String) (expected : Nat) : IO Unit := do
  let some tree := treeOf text | throw (IO.userError "no index tree")
  let src := readSource tree
  let d := typeDeclsOf tree
  let d := { d with enums := ("Option", [("None", []), ("Some", [("value", .int .u64)])]) :: d.enums }
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  let got := refusalsOf sp src c srcDerives
  let bad := codeProblems prm src c srcDerives
  unless bad.isEmpty && got == { invariant := expected } do
    throw (IO.userError s!"index: {repr got}, {bad}")

#eval indexCheck chosen 1
#eval indexCheck (chosen.replace "pure contract" "reads(v) contract") 0
#eval indexCheck ((chosen.replace "pure contract" "reads(v) contract").replace "  requires v^[k] is Some;" "") 1

private def truth := include_str "JoinPaths/truth.wf"

/-- Inspect the actual post-branch state at the first executable statement.
The second assignment has a distinct version even when both copy i. -/
private def copies (text : String) (direct same : Bool) : Except String Bool := do
  let some tree := treeOf text | .error "no scalar tree"
  let code := symOf tree none (paramsFor [])
  let some (pt, _) := code.table.find? (fun (p, _) =>
    p.fn == "same" && p.tag == "" && p.phase == 0 && p.pos == [2]) | .error "no probe"
  let some st := stateAt code srcDerives pt | .error "no scalar state"
  let root := binderName "x" [0]
  let some ver := st.rootVer root | .error "missing x"
  let view := (st.readInto "probe x" root []).readInto "probe i" "i" []
  unless view.has (view.canon "probe x") && view.has (view.canon "probe i") do throw "missing read"
  let matchesI := fun x => view.oneValue view.nodes.length x "probe i"
  unless matchesI "probe x" == same do throw s!"wrong read identity in {text}"
  if direct then return (st.valueOf ver).any matchesI
  let some ⟨_, .ver (.joined j vs), _⟩ := st.node? ver | .error "no joined version"
  let some (_, _, indices) := st.joins.find? (·.2.1 == j) | .error "no selector"
  let ends := vs.filterMap st.valueOf
  return indices == [0, 1] && vs.eraseDups.length == 2 && ends.length == 2 &&
    (ends.filter matchesI).length == (if same then 2 else 1)

private def scalar (isTruth direct same delayed : Bool) : IO Unit := do
  let base := if isTruth then truth else equal
  let body := if direct then
      base.replace "    set x = i;" "    let local_copy = i;" |>.replace
        (if isTruth then "let x = b;" else "let x = 0_u64;") "let x = i;"
    else if same then base else base.replace "else {\n    set x = i;" "else {\n    set x = b;"
  let next := if isTruth then "  if i {" else "  invariant low"
  let probe := body.replace next ("  let after = x;\n" ++ next)
  let label := s!"truth={isTruth} direct={direct} same={same} delayed={delayed}"
  check label (if delayed then probe else body) { invariant := if same then 0 else if isTruth then 1 else 3 }
  if delayed then
    match copies probe direct same with
    | .ok true => pure ()
    | .ok false => throw (IO.userError label)
    | .error e => throw (IO.userError (label ++ " " ++ e))

#eval do
  for t in [false, true] do
    for (direct, same) in [(true, true), (false, true), (false, false)] do
      for delayed in [false, true] do scalar t direct same delayed

/-- The loop entry and the continue both pass the header and the same
two local judgments before executing the if. -/
private def headerReads : Except String Bool := do
  let text := program "" ["  let i = 0_u64;", "  loop {",
    "    invariant low: 0_u64 <= i;", "    invariant again: i >= 0_u64;",
    "    if i == 0_u64 {", "      set i = 1_u64;", "      continue;", "    }",
    "    break;", "  }"]
  let some tree := treeOf text | .error "no loop tree"
  let code := symOf tree
  let rows := code.arrivals.flatMap fun ((p, q), arrivals) =>
    arrivals.filterMap fun a => if p.fn == "main" && a.passes.isSome then
      some (p.pos, q.pos, a.afterHeader.length, a.events) else none
  let expected := [EdgeEvent.read [1, 0, 0], .read [1, 0, 1]]
  unless rows.length == 2 && rows.any (·.1 == [1]) && rows.any (·.1 == [1, 0, 2, 0, 1]) &&
      rows.all (fun (_, q, n, log) => q == [1, 0, 2] && n == 2 && log == expected) do
    throw s!"loop reads {repr rows}"
  return true

#eval expectRun "reads after header" id headerReads

end JoinPaths
