import Fixtures.FormalProbeDefs

def namesC1 : List String := [
  "const-actual-fits.ok",
  "const-beside-formal-tight.REL6",
  "contradictory-actual.REL6",
  "crossed-names-written.REL6",
  "formal-writes-more.REL6",
  "interface-twice-first.ok",
  "loop-with-the-actuals-promise.REL6",
  "member-of-binding-fits.ok",
  "nested-argument.ok",
  "recursion-formal-requires-more.REL6",
  "reference-kept.ok",
  "results-in-order.ok",
  "routes-crossed.REL6",
  "row-of-the-formal.ok",
  "type-in-binding-argument-ok.ok",
  "type-in-enum-payload.REL6",
  "type-in-instance-argument-ok.ok",
  "type-in-instance-body.REL6",
  "type-in-nested-generic-ok.ok",
  "type-in-struct-field.REL6",
  "written-invariant-enough.ok"]

#eval FormalProbe.runAll namesC1 "Fixtures/FormalProbe" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
