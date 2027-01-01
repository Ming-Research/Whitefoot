import Fixtures.FormalProbeDefs

def namesS1 : List String := [
  "type11-neg-formal-written-length-strengthening",
  "fn3-pos-two-explicit-actuals",
  "fn3-pos-generic-formal",
  "fn4-neg-function-signature-mismatch",
  "fn4-neg-member-region-bound",
  "fn2-pos-qualified-member-specialization-2",
  "eff2-pos-formal-row-through-instance-1",
  "type11-neg-interface-bound-call",
  "eff5-neg-contract-function-formal-alias",
  "type11-pos-generic-function-formal",
  "fn9-neg-recursive-formal-stronger-actual",
  "fn4-pos-partial-row-frame-binding",
  "fn4-neg-different-place-frame-binding",
  "fn4-pos-indexed-field-frame-binding",
  "type5-pos-nominal-of-the-same-binding",
  "fn4-pos-page-count-read-named-by-the-length",
  "fn4-neg-supplied-read-of-an-element-length-through-a-range",
  "call6-pos-bounds-of-two-routes-contradictory-together",
  "fn3-pos-unsuffixed-formal-actual",
  "type11-neg-shared-close-function-actual",
  "fn4-pos-a-promise-reads-an-element-on-its-route",
  "fn5-neg-one-element-read-and-written",
  "fn4-neg-a-written-struct-is-not-unchanged",
  "fn4-neg-an-actual-requiring-more-than-the-formal",
  "eff2-pos-measure-argument-through-formal",
  "fn4-neg-unrepeatable-raw-actual-for-a-repeatable-formal",
  "rel6-neg-argument-invariant-over-ceiling"]

#eval FormalProbe.runAll namesS1 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
