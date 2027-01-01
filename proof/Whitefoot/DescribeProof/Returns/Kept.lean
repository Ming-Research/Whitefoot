module

public import Whitefoot.DescribeProof.Returns.ObservationResult
public import Whitefoot.DescribeProof.Returns.Body
public import Whitefoot.DescribeProof.Returns.SuppliedSteps

/-!
# The store after a call that ran a body and returned

The machine at which the callee returned, and the store edits up to it,
come from the turns executed before the caller's arrival
(`returned_edits`). `body_kept` builds the arrival after the call from them.
-/

@[expose] public section


namespace Kernel

open DescribeProof DescribeProof.Returns in
/-- A call that ran a body leaves the caller an arrival that is `BodyKept`. -/
theorem returnsKeepStore : ReturnsKeepStore := by
  intro frames reach led named resolve lengths rowsPass argsApart entered writes covered
    formed typed others rows ways references reads R w permits src env start received h free m prior so
    s f ready arrived made earlier g strand store events entry passed dests resume row q before info after st
    inputs a1 args at_ given
  have earlierSo := soFar_before so row.before
  obtain ⟨n, later, under, k, rs, atEnd, _, ends, running, source⟩ :=
    returned_edits h covered free so ready arrived row at_ given
  let b : BodyReturn R src m prior :=
    { s, f, made, earlier, g, strand, store, events, entry, passed, dests, resume, q, before, info, after, st, inputs,
      a1, args, k, under, rs, atEnd, ready, arrived, row, at_, given, ends, running }
  have lib := suppliedCallsKept frames reach led rowsPass argsApart entered writes covered formed typed others rows ways
    references R w permits src env start received h free m prior so b
  have places := named frames reach led rowsPass argsApart entered writes covered formed typed others rows ways
    references R w permits src env start received h free m prior so b
  have parts := resolve frames reach led rowsPass argsApart entered writes covered formed typed others rows ways
    references R w permits src env start received h free m prior so b
  have alike := shownPartsAlike frames reach led rowsPass argsApart entered writes covered formed typed others rows ways
    references R w permits src env start received h free m prior so b
  have words := lengths frames reach led rowsPass argsApart entered writes covered formed typed others rows ways
    references R w permits src env start received h free m prior so b
  obtain ⟨a2, kept⟩ := body_kept h rowsPass covered formed typed others rows ways references free so
    (rowsPass covered formed typed others rows R w permits src env start received h free made earlier earlierSo)
    (references covered formed ways R w permits src env start received h free made earlier earlierSo)
    (writes covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
    ready arrived row at_ given ends running
    (argsApart rowsPass covered formed typed others rows ways references)
    (fun inst => (lib inst).1) frames reach source (fun inst => (lib inst).2)
    (led covered formed ways references R w permits src env start received h free made earlier earlierSo)
    parts (fun {D} a2 restored => alike D a2 restored) (fun {D} a2 restored => words D a2 restored)
    places
  exact ⟨a2, _, _, atEnd, k, rs, kept⟩

end Kernel
