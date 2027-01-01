import Fixtures.FormalProbeDefs

def namesS3 : List String := [
  "decision-cell-neg-guard-interface-group",
  "fn4-neg-requires-mismatch",
  "fn3-pos-empty-marker-conformance",
  "fn4-neg-input-owner-for-fresh-result",
  "prov6-pos-actual-captured-bound-2",
  "fn3-pos-distinct-actual-names",
  "fn8-neg-formal-requirement-place-unbounded-subscript",
  "range1-neg-function-signature",
  "eff5-neg-contract-member-alias",
  "type11-pos-enum-generated-route-refines-written",
  "range3-neg-unrelated-formal-index-write",
  "fn4-neg-nonframe-result-binding",
  "eff5-neg-frame-binding-alias-call",
  "fn4-pos-routed-frame-binding",
  "fn4-neg-supplied-ensures-reads-an-unnamed-place",
  "fn4-neg-forwarded-formal-states-more-than-the-next",
  "ref2-neg-field-after-a-function-parameter-writes-its-owner",
  "fn3-pos-complete-generic-actual",
  "fn4-neg-bound-actual-signature",
  "fn5-neg-a-member-without-the-promise",
  "fn5-pos-an-unbound-promise-is-used",
  "fn4-neg-a-promise-without-that-requirement",
  "rel3-neg-a-member-s-requirement-reads-an-element-without-a-bound",
  "op6-pos-generic-conversions-test-undecided",
  "rep1-run-generic-guard-with-a-repeatable-formal",
  "fn4-pos-supplied-functions-for-repeatable-formals",
  "rel6-pos-binding-no-invariant"]

#eval FormalProbe.runAll namesS3 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
