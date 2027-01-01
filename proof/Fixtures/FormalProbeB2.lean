import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("decision-cell-pos-cell-free-generic-guard", "run "),
  ("fn4-neg-formal-row-coverage", "reject FN-4"),
  ("fn3-pos-const-binder-binding-and-forwarding", "run "),
  ("run-generic-priority-behavior", "run "),
  ("fn4-neg-member-region-bound-3", "reject FN-4"),
  ("fn4-neg-member-effect-ordinals-2", "reject FN-4"),
  ("type11-pos-interface-member", "run "),
  ("type8-pos-paged-run-function-kind", "run "),
  ("fn9-pos-enum-interface-member-route", "run "),
  ("range2-neg-call-formal-row-not-narrowed", "reject REL-6"),
  ("fn4-neg-written-frame-binding", "reject REL-6"),
  ("fn4-neg-inequality-frame-binding", "accept "),
  ("fn4-pos-routed-frame-binding", "accept "),
  ("fn4-neg-supplied-requires-reads-an-unnamed-place", "reject FN-4"),
  ("fn4-pos-supplied-read-at-a-const-argument", "accept "),
  ("call6-pos-a-requirement-against-its-parameter-type-s-invariant", "accept "),
  ("fn3-pos-unsuffixed-ordinary-actual", "accept "),
  ("fn5-pos-a-members-promise-gives-the-callers", "accept "),
  ("fn4-neg-a-parameter-passes-on-an-unbounded-read", "reject REL-6"),
  ("fn4-neg-a-promise-without-that-requirement", "reject REL-6"),
  ("rel3-neg-a-member-s-requirement-reads-an-element-without-a-bound", "reject REL-6"),
  ("op6-pos-generic-conversions-test-undecided", "run "),
  ("fn4-neg-unrepeatable-actual-for-a-repeatable-formal", "reject FN-4"),
  ("rel6-pos-binding-small-invariant", "accept ")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
