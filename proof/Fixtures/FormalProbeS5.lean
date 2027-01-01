import Fixtures.FormalProbeDefs

def namesS5 : List String := [
  "type6-pos-gparam-beside-value",
  "fn3-pos-zero-argument-interface-import",
  "fn4-neg-pure-member-binds-release",
  "run-generic-priority-behavior",
  "fn4-neg-member-region-bound-3",
  "fn4-neg-member-effect-ordinals-2",
  "fn4-neg-waiting-actual-for-plain-formal",
  "type9-pos-function-actual-box-swap",
  "type11-pos-enum-payload-interface-member",
  "fn4-neg-enum-different-field-route",
  "msr3-pos-entry-written-reference-ensures",
  "fn4-neg-descendant-write-frame-binding",
  "fn4-pos-reads-only-host-binding",
  "fn4-pos-row-subscript-by-ordinal",
  "fn4-neg-supplied-function-passes-on-more-than-the-formal",
  "fn4-pos-supplied-read-at-a-const-argument",
  "ref2-pos-before-writes",
  "fn3-pos-forward-bound-binding-entry",
  "fn5-pos-member-with-interface-qualifier",
  "fn4-neg-a-promise-reads-an-unbounded-element",
  "fn4-neg-append-gives-one-more-than-the-sum",
  "fn4-pos-an-unwritten-struct-is-unchanged",
  "rel3-neg-a-function-formal-s-requirement-reads-a-constant-s-element",
  "eff5-neg-page-count-read-beside-an-append",
  "fn4-pos-a-plain-formal-admits-a-repeatable-actual",
  "rep1-neg-calls-a-plain-formal"]

#eval FormalProbe.runAll namesS5 "../tests/conformance/cases" 0 1
#eval (throw (IO.userError "probe end") : IO Unit)
