import Fixtures.FormalProbeDefs

def namesS4 : List String := [
  "decision-cell-pos-cell-free-generic-guard",
  "fn4-neg-formal-row-coverage",
  "fn3-pos-const-binder-binding-and-forwarding",
  "fn5-neg-ambiguous-formal-member",
  "fn4-pos-member-region-bound-2",
  "fn4-pos-member-effect-ordinals-1",
  "fn8-pos-formal-requirement-place-bounded-by-earlier-requirement",
  "range1-neg-signature-postcondition",
  "eff5-pos-contract-member-separate",
  "fn4-neg-enum-different-variant-route",
  "range3-neg-unrelated-formal-range-write",
  "fn4-pos-affine-field-frame-binding",
  "fn4-pos-cross-parameter-frame-binding",
  "fn4-neg-frame-premise-isolation",
  "fn4-neg-supplied-requires-reads-an-unnamed-place",
  "eff5-neg-formal-call-reads-a-place-the-caller-does-not-name",
  "ref2-neg-slot-after-a-function-parameter-shortens-its-window",
  "fn3-pos-forward-bound-actual",
  "fn4-neg-bound-entry-signature",
  "fn5-pos-a-members-promise-keeps-a-length",
  "fn4-pos-append-gives-the-sum-of-the-lengths",
  "fn4-pos-an-unwritten-struct-keeps-its-value",
  "rel3-pos-a-function-formal-s-requirement-reads-a-constant-s-element",
  "eff5-neg-one-window-visited-and-appended-to",
  "rep1-run-guard-calls-a-repeatable-member",
  "fn4-neg-plain-formal-forwarded-to-a-repeatable-one"]

#eval FormalProbe.runAll namesS4 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
