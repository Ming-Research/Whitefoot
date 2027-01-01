import Fixtures.FormalProbeDefs

def namesC0 : List String := [
  "argument-breaks-its-invariant.REL6",
  "const-beside-formal-fits.ok",
  "const-member-tight.REL6",
  "crossed-names-frame.ok",
  "crossed-values-same-order.ok",
  "interface-twice-equal.ok",
  "loop-keeps-the-formals-promise.ok",
  "member-in-scope-tight.REL6",
  "nested-argument-tight.REL6",
  "overlap-by-the-formal.EFF5",
  "reference-ended-by-the-formal.REF2",
  "result-named-as-parameter.ok",
  "results-swapped.REL6",
  "row-of-the-actual.EFF2",
  "type-in-behind-box.REL6",
  "type-in-enum-payload-ok.ok",
  "type-in-formal-signature.REL6",
  "type-in-instance-body-ok.ok",
  "type-in-member-signature.REL6",
  "type-in-struct-field-ok.ok",
  "type-in-window-element.REL6"]

#eval FormalProbe.runAll namesC0 "Fixtures/FormalProbe" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
