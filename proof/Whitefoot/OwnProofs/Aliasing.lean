import Whitefoot.OwnProofs.Cover

/-!
# Part L4, block F, part 4 (#1147): the writes of a live call

The stronger lemma for `CallAliasing` fixes the call or update that pushed
the activation before quantifying over writes. Two calls can share the same
callee and resume point. Carry the originating node through the run, then
project its witness for each write in the current store.

Coverage for one call (#1148) uses the segment law in `LawfulCells`
(#1083) when an element of a selected segment changes.
The proof over the run may use `writesUnderRow` and block B's overlap lemmas and take
`RowEventsAgree` and `FramesAgree` as hypotheses. See "Block F's parts" in
`research/investigations/spec-redesign/LEAN-L4.md`.
-/
