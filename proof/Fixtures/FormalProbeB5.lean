import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("fn3-pos-two-explicit-actuals", "accept "),
  ("fn3-pos-generic-formal", "accept "),
  ("fn4-neg-function-signature-mismatch", "reject FN-4"),
  ("fn4-pos-formal-owned-result-transfer-2", "accept "),
  ("fn3-pos-formal-generic-header-1", "accept "),
  ("fn8-neg-formal-requirement-place-unbounded-subscript", "reject REL-6"),
  ("range1-neg-function-signature", "accept "),
  ("type11-pos-enum-payload-interface-member", "run "),
  ("fn4-neg-enum-different-field-route", "reject REL-6"),
  ("msr3-pos-entry-written-reference-ensures", "accept "),
  ("fn4-neg-descendant-write-frame-binding", "reject REL-6"),
  ("fn4-pos-indexed-frame-binding", "accept "),
  ("fn4-neg-row-subscript-of-another-parameter", "reject FN-4"),
  ("fn4-pos-page-count-read-named-by-the-length", "run "),
  ("ref2-pos-before-writes", "accept "),
  ("fn3-pos-forward-bound-binding-entry", "accept "),
  ("fn5-pos-member-with-interface-qualifier", "accept "),
  ("fn4-neg-a-promise-reads-an-unbounded-element", "reject REL-6"),
  ("fn4-neg-append-gives-one-more-than-the-sum", "reject REL-6"),
  ("fn4-neg-a-written-struct-may-change", "reject REL-6"),
  ("fn4-neg-an-actual-guaranteeing-less-than-the-formal", "reject REL-6"),
  ("rep1-run-generic-guard-with-a-repeatable-formal", "run "),
  ("fn4-neg-plain-formal-forwarded-to-a-repeatable-one", "reject FN-4")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
