import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("type11-pos-formal-written-length-publication", "accept "),
  ("fn6-pos-closed-term-callback-cycle", "run "),
  ("fn3-pos-normalized-region-effects", "accept "),
  ("fn4-neg-weaker-ensures-does-not-refine", "reject REL-6"),
  ("prov6-pos-actual-captured-bound-2", "accept "),
  ("fn3-pos-distinct-actual-names", "accept "),
  ("fn8-pos-formal-requirement-place-bounded-by-earlier-requirement", "run "),
  ("range1-neg-signature-postcondition", "accept "),
  ("share-pos-entries-run-call-separation", "accept "),
  ("fn4-neg-enum-missing-route-promise", "reject REL-6"),
  ("fn4-pos-pure-frame-binding", "accept "),
  ("fn4-neg-displaced-frame-binding", "reject REL-6"),
  ("fn4-pos-indexed-field-frame-binding", "accept "),
  ("type5-pos-nominal-of-the-same-binding", "accept "),
  ("fn4-neg-bound-member-reads-an-unnamed-place", "reject FN-4"),
  ("ref2-pos-before-window-operations", "accept "),
  ("fn3-pos-unsuffixed-binding-entry", "accept "),
  ("fn12-pos-group-member-signature-applies-a-struct-once", "accept "),
  ("fn4-pos-a-promise-reads-a-required-element", "accept "),
  ("fn4-pos-two-elements-of-one-argument", "accept "),
  ("fn4-neg-a-written-struct-is-not-unchanged", "reject REL-6"),
  ("fn4-neg-an-actual-requiring-more-than-the-formal", "reject REL-6"),
  ("rep1-run-guard-calls-a-repeatable-member", "run "),
  ("rel6-neg-binding-invariant-over-ceiling", "reject REL-6")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
