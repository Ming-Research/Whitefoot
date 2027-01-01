import Fixtures.FormalProbeDefs

def namesS2 : List String := [
  "decision-cell-neg-guard-function-kind",
  "fn6-pos-closed-term-callback-cycle",
  "fn3-pos-normalized-region-effects",
  "fn4-neg-weaker-ensures-does-not-refine",
  "fn4-pos-formal-owned-result-transfer-2",
  "fn3-pos-formal-generic-header-1",
  "eff2-neg-formal-row-through-instance-2",
  "type11-pos-interface-generic-formal",
  "eff5-pos-contract-function-formal-separate",
  "fn9-pos-enum-interface-member-route",
  "range2-neg-call-formal-row-not-narrowed",
  "fn4-neg-written-frame-binding",
  "fn4-neg-inequality-frame-binding",
  "fn4-neg-index-alias-frame-binding",
  "eff5-neg-key-set-written-by-an-interface-member",
  "fn4-neg-bound-member-reads-an-unnamed-place",
  "ref2-neg-field-after-an-interface-call-writes-its-owner",
  "call6-pos-a-requirement-against-its-parameter-type-s-invariant",
  "fn3-pos-unsuffixed-ordinary-actual",
  "fn5-pos-a-members-promise-gives-the-callers",
  "fn4-neg-a-parameter-passes-on-an-unbounded-read",
  "fn4-pos-a-promise-under-the-members-requirement",
  "rel3-pos-a-member-s-contract-states-the-draft-s-forms",
  "fn4-pos-a-range-guarantee-bound-to-a-function-formal",
  "share2-neg-cancel-formal",
  "share2-neg-guard-calls-a-plain-formal-with-a-repeatable-actual",
  "rel6-pos-binding-small-invariant"]

#eval FormalProbe.runAll namesS2 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
