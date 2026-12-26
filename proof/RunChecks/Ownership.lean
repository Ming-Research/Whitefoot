import Lean.Data.Json
import Overlay
import Fixtures.OwnershipCases

/-!
The check of `lake exe runs` (`Runs.lean`) on the record of each case
transcribed for part L4 (`Fixtures/OwnershipCases.lean`) against its case in
the overlay `check-spec-next.py --overlay` writes. A record must cite the
rules its manifest case cites, have the overlaid kind, a `run` case counting
as `accept`, and, for a rejection, the rule its case's rule maps to, or one of
that rule's destinations while the case owes a ledger entry. A case the ledger
removes, or one the overlay does not give, fails.
-/

open Kernel

/-- The problems of the records of the cases transcribed for part L4 against
their cases in the overlay, and how many agree. A case the ledger removes has
no line in the overlay, so it is reported as not in it. -/
def checkOwnershipCases (manifest : List (String × Lean.Json)) (overlay : List Overlay.Case) :
    Array String × Nat := Id.run do
  let mut problems : Array String := #[]
  let mut agree := 0
  for c in OwnFixture.cases do
    let some id := c.id | continue
    if let some m := manifest.lookup id then
      let cited := (m.getObjValAs? (List String) "rules").toOption.getD []
      if cited != c.oldRules then
        problems := problems.push s!"{id}: the record cites {c.oldRules}, the manifest case {cited}"
        continue
    match overlay.find? (·.id == id) with
    | none => problems := problems.push s!"{id}: the overlay has no such case: the manifest lacks it or the ledger removes it"
    | some o =>
      let rejectionRules := o.rejections.flatMap fun rs => rs
      let kind := if o.kind == "run" then "accept" else o.kind
      let ruleAgrees :=
        if o.owed then (c.modelRule.map rejectionRules.contains).getD false
        else rejectionRules == c.modelRule.toList
      if kind != c.kind then
        problems := problems.push s!"{id}: the record's kind is {c.kind}, the draft's verdict {o.kind}"
      else if kind == "reject" && !ruleAgrees then
        problems := problems.push s!"{id}: the record's rule is {c.modelRule}, the draft's verdict {rejectionRules}"
      else agree := agree + 1
  return (problems, agree)
