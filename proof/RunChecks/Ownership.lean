import Cases
import Fixtures.OwnershipCases

/-!
The check of `lake exe runs` (`Runs.lean`) on the record of each case
transcribed for part L4 (`Fixtures/OwnershipCases.lean`) against its case in
the manifest. A record must cite the case's rules and have its kind, a `run` case counting as
`accept`, and, for a rejection, the case's rule. A record whose case the
manifest lacks fails.
-/

open Kernel

/-- The problems of the records of the cases transcribed for part L4 against
their cases in the manifest, and how many agree. -/
def checkOwnershipCases (cases : List Conformance.Case) : Array String × Nat := Id.run do
  let mut problems : Array String := #[]
  let mut agree := 0
  for c in OwnFixture.cases do
    let some id := c.id | continue
    match cases.find? (·.id == id) with
    | none => problems := problems.push s!"{id}: the manifest has no such case"
    | some o =>
      let kind := if o.kind == "run" then "accept" else o.kind
      if c.rules != o.rules then
        problems := problems.push s!"{id}: the record cites {c.rules}, the manifest case {o.rules}"
      else if kind != c.kind then
        problems := problems.push s!"{id}: the record's kind is {c.kind}, the case's {o.kind}"
      else if kind == "reject" && o.rejections != c.modelRule.toList then
        problems := problems.push s!"{id}: the record's rule is {c.modelRule}, the case's {o.rejections}"
      else agree := agree + 1
  return (problems, agree)
