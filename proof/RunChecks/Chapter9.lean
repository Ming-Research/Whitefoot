import Cases
import Fixtures.CallFragment
import Fixtures.Fragment.Parser

/-!
The pass of `lake exe runs` (`Runs.lean`) that judges every case of the
fragment by chapter 9's judgments (part L6), through
`Fixtures/CallFragment.lean`, against its verdict in the manifest. A `run` or `accept` case must
pass chapter 9; a `reject` case whose rule is of chapter 9 must be rejected by
that rule; and any other `reject` case must
not be rejected by chapter 9, since another part's rule rejects it. Every body view the reading gives a judged case
must be numbered (`BodyView.numbered`), so the search of FN-11 closes within
its count of vertices on each.
-/

namespace Kernel.CallRuns

/-- The rules of chapter 9, part L6's. -/
def l6Rules : List String :=
  ["FN-1", "FN-11", "FN-7", "FN-10", "WAIT-1", "EFF-1", "EFF-2", "EFF-3", "EFF-5", "ERR-1", "ERR-2",
    "ERR-3", "HOST-2", "HOST-3"]

/-- Judge every case of the fragment by chapter 9 against its verdict in the
manifest; the problems found, and a line of counts. -/
def l6Pass (listed : List String) (cases : List Conformance.Case) :
    IO (Array String × String) := do
  let mut problems : Array String := #[]
  let mut judged := 0
  let mut passed := 0
  let mut rejectedByL6 := 0
  let mut leftToOthers := 0
  let mut unread := 0
  for o in cases do
    let id := o.id
    unless listed.contains id do continue
    let kind := o.kind
    let src ← IO.FS.readFile s!"../{o.source}"
    match Whitefoot.parseProgram src with
    | .error _ => unread := unread + 1
    | .ok p =>
      judged := judged + 1
      unless CallFragment.viewsNumbered p do
        problems := problems.push s!"{id}: a body view the fragment's reading gives is not numbered"
      let v := CallFragment.verdict p
      if kind == "run" || kind == "accept" then
        match v with
        | none => passed := passed + 1
        | some (f, r) => problems := problems.push s!"{id} ({kind}): chapter 9 rejects {f} by {r}"
      else if kind == "reject" then
        let rules := o.rejections
        if rules.any l6Rules.contains then
          match v with
          | some (_, r) =>
            if rules.contains r then rejectedByL6 := rejectedByL6 + 1
            else problems := problems.push s!"{id} (reject {rules}): chapter 9 rejects it by {r}"
          | none => problems := problems.push s!"{id} (reject {rules}): chapter 9 does not reject it"
        else
          match v with
          | none => leftToOthers := leftToOthers + 1
          | some (f, r) =>
            problems := problems.push s!"{id} (reject {rules}): chapter 9 rejects {f} by {r}, but no rule of it is among {rules}"
      else problems := problems.push s!"{id}: the manifest gives the kind {kind}"
  return (problems, s!"runs (chapter 9): {judged} fragment cases judged by L6: {passed} run or accept cases " ++
    s!"pass, {rejectedByL6} reject cases rejected by their chapter 9 rule, {leftToOthers} reject cases of " ++
    s!"other rules not rejected; {unread} cases the fragment's parser does not read")

end Kernel.CallRuns
