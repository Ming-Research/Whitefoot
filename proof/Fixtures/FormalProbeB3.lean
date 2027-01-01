import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("type6-pos-gparam-beside-value", "run "),
  ("fn3-pos-zero-argument-interface-import", "run "),
  ("fn4-neg-pure-member-binds-release", "reject FN-4"),
  ("run-generic-owning-map-behavior", "run "),
  ("form8-pos-captured-brand-before-loan", "accept "),
  ("fn4-neg-formal-region-position", "reject FN-4"),
  ("type11-neg-interface-bound-call", "reject REL-6"),
  ("eff5-pos-contract-function-formal-separate", "accept "),
  ("type11-pos-enum-generated-route-refines-written", "run "),
  ("range3-neg-unrelated-formal-index-write", "reject REL-6"),
  ("fn4-neg-nonframe-result-binding", "reject REL-6"),
  ("fn4-pos-cross-parameter-frame-binding", "run "),
  ("fn4-neg-frame-premise-isolation", "accept "),
  ("fn4-neg-supplied-function-passes-on-more-than-the-formal", "reject FN-4"),
  ("fn4-pos-supplied-read-of-a-captured-length", "accept "),
  ("fn3-pos-complete-generic-actual", "accept "),
  ("fn4-neg-bound-actual-signature", "reject FN-4"),
  ("fn5-neg-a-member-without-the-promise", "reject REL-6"),
  ("fn5-pos-an-unbound-promise-is-used", "accept "),
  ("fn4-pos-an-unwritten-struct-keeps-its-value", "accept "),
  ("rel3-pos-a-function-formal-s-requirement-reads-a-constant-s-element", "accept "),
  ("eff1-pos-part-row-with-the-length", "run "),
  ("fn4-neg-unrepeatable-raw-actual-for-a-repeatable-formal", "reject FN-4"),
  ("rel6-pos-binding-no-invariant", "accept ")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
