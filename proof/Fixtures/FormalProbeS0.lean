import Fixtures.FormalProbeDefs

def namesS0 : List String := [
  "type11-pos-formal-written-length-publication",
  "fn3-pos-contract-conform",
  "fn3-pos-interface-import-forwarding",
  "fn1-pos-result-provenance-zero-candidate",
  "run-generic-owning-map-behavior",
  "form8-pos-captured-brand-before-loan",
  "fn4-neg-formal-region-position",
  "type11-pos-interface-member",
  "type8-pos-paged-run-function-kind",
  "share-pos-entries-run-call-separation",
  "fn4-neg-enum-missing-route-promise",
  "fn4-pos-pure-frame-binding",
  "fn4-neg-displaced-frame-binding",
  "fn4-pos-indexed-frame-binding",
  "fn4-neg-row-subscript-of-another-parameter",
  "fn4-pos-formal-names-the-supplied-read",
  "fn4-pos-supplied-read-of-a-captured-length",
  "ref2-pos-before-window-operations",
  "fn3-pos-unsuffixed-binding-entry",
  "fn12-pos-group-member-signature-applies-a-struct-once",
  "fn4-pos-a-promise-reads-a-required-element",
  "fn4-pos-two-elements-of-one-argument",
  "fn4-neg-a-written-struct-may-change",
  "fn4-neg-an-actual-guaranteeing-less-than-the-formal",
  "eff1-pos-part-row-with-the-length",
  "fn4-neg-unrepeatable-actual-for-a-repeatable-formal",
  "rel6-neg-binding-invariant-over-ceiling"]

#eval FormalProbe.runAll namesS0 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
