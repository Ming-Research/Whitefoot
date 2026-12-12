import Whitefoot.OwnProofs.Cover

/-!
# Part L4, block F, part 4 (#1082): the frames that wait on calls

`SuspendedFramesAgree` covers the entire caller suffix after a row,
exempting the control's pending destination. `CreateKeepsSuspended`
removes that exemption after the creation writes the object's state and
the handle. Both may use `writesUnderRow` and block B's overlap lemmas
and take block D's `RowEventsAgree` as a hypothesis. Neither assumes
`FramesAgree`.

See "Block F's parts" in `research/investigations/spec-redesign/LEAN-L4.md`.
-/
