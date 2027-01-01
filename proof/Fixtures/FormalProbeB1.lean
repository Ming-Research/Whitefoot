import Fixtures.FormalProbeDefs

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures in
#eval show IO Unit from do
  let mut out := ""
  for (n, e) in [
  ("type11-neg-formal-written-length-strengthening", "reject REL-6"),
  ("fn4-neg-requires-mismatch", "reject REL-6"),
  ("fn3-pos-empty-marker-conformance", "accept "),
  ("fn4-neg-input-owner-for-fresh-result", "accept "),
  ("fn4-pos-member-region-bound-2", "accept "),
  ("fn4-pos-member-effect-ordinals-1", "accept "),
  ("fn4-neg-waiting-actual-for-plain-formal", "reject FN-4"),
  ("type9-pos-function-actual-box-swap", "run "),
  ("type11-pos-generic-function-formal", "run "),
  ("fn9-neg-recursive-formal-stronger-actual", "reject REL-6"),
  ("fn4-pos-partial-row-frame-binding", "accept "),
  ("fn4-neg-different-place-frame-binding", "reject REL-6"),
  ("fn4-neg-index-alias-frame-binding", "reject REL-6"),
  ("fn4-neg-supplied-ensures-reads-an-unnamed-place", "reject FN-4"),
  ("fn4-neg-forwarded-formal-states-more-than-the-next", "reject FN-4"),
  ("call6-pos-bounds-of-two-routes-contradictory-together", "accept "),
  ("fn3-pos-unsuffixed-formal-actual", "accept "),
  ("type11-neg-shared-close-function-actual", "reject REL-6"),
  ("fn4-pos-a-promise-reads-an-element-on-its-route", "accept "),
  ("fn4-pos-a-promise-under-the-members-requirement", "accept "),
  ("rel3-pos-a-member-s-contract-states-the-draft-s-forms", "accept "),
  ("fn4-pos-a-range-guarantee-bound-to-a-function-formal", "accept "),
  ("fn4-pos-a-plain-formal-admits-a-repeatable-actual", "accept "),
  ("rel6-neg-argument-invariant-over-ceiling", "reject REL-6")] do
    let t ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/{n}.wf"
    let some text := String.fromUTF8? bytes | continue
    let src := processBundle text
    let bs := bindingsWritten (Kernel.ReadProgram.builtOf given src)
    let got := bindingRefusals src
    let odd := if got.isEmpty then e.startsWith "reject" && bs.length != 0 else !e.startsWith "reject" || got.any fun x => "unread".isPrefixOf x.1
    if odd || bs.length == 0 then out := out ++ s!"{n} [{e}] {bs.length} {got} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
