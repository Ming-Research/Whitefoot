import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("fn3-pos-contract-conform", "accept "),
  ("fn3-pos-interface-import-forwarding", "run "),
  ("fn1-pos-result-provenance-zero-candidate", "accept "),
  ("fn4-neg-member-region-bound", "reject FN-4"),
  ("fn2-pos-qualified-member-specialization-2", "accept "),
  ("eff2-pos-formal-row-through-instance-1", "accept "),
  ("type11-pos-interface-generic-formal", "run "),
  ("eff5-pos-contract-member-separate", "accept "),
  ("fn4-neg-enum-different-variant-route", "reject REL-6"),
  ("range3-neg-unrelated-formal-range-write", "reject REL-6"),
  ("fn4-pos-affine-field-frame-binding", "accept "),
  ("fn4-pos-reads-only-host-binding", "run "),
  ("fn4-pos-row-subscript-by-ordinal", "accept "),
  ("fn4-pos-formal-names-the-supplied-read", "run "),
  ("fn4-neg-supplied-read-of-an-element-length-through-a-range", "reject FN-4"),
  ("fn3-pos-forward-bound-actual", "accept "),
  ("fn4-neg-bound-entry-signature", "reject FN-4"),
  ("fn5-pos-a-members-promise-keeps-a-length", "accept "),
  ("fn4-pos-append-gives-the-sum-of-the-lengths", "accept "),
  ("fn4-pos-an-unwritten-struct-is-unchanged", "accept "),
  ("rel3-neg-a-function-formal-s-requirement-reads-a-constant-s-element", "reject REL-6"),
  ("eff2-pos-measure-argument-through-formal", "accept "),
  ("fn4-pos-supplied-functions-for-repeatable-formals", "accept ")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
