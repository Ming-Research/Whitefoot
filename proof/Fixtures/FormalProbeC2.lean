import Fixtures.FormalProbeDefs

def namesC2 : List String := [
  "const-actual-wide.REL6",
  "const-member-fits.ok",
  "contradictory-both.ok",
  "crossed-values-other-order.REL6",
  "formal-writes-nothing.ok",
  "interface-twice-second.REL6",
  "member-in-scope-fits.ok",
  "member-of-binding-tight.REL6",
  "overlap-apart.ok",
  "recursion-passes-the-formal.ok",
  "result-named-as-parameter-reversed.REL6",
  "results-second-used.REL6",
  "routes-in-another-order.ok",
  "type-in-behind-box-ok.ok",
  "type-in-binding-argument.REL6",
  "type-in-formal-signature-ok.ok",
  "type-in-instance-argument.REL6",
  "type-in-member-signature-ok.ok",
  "type-in-nested-generic.REL6",
  "type-in-window-element-ok.ok",
  "written-invariant-not-enough.REL6"]

#eval FormalProbe.runAll namesC2 "Fixtures/FormalProbe" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
