import Whitefoot.OwnProofs.CallCover

/-!
# Part L4, block F, part 4 (#1147): the writes of a live call

`CallAliasing` fixes the call or update that pushed the callee's activation
and covers each write for the call's duration, measured by depth, by a place
the call's written paths select in the store its calling row left.
`entry_places_selected` (#1148) gives that each `writes` entry of the callee
selects such a place in the machine the call step leaves, and
`writes_under_call` the cover of a step's writes from the places its entries
select. What is left is an induction along `ReachesAbove`: a self-tail
transfer only narrows the places the entries select. It may use block B's
overlap lemmas and take `RowEventsAgree` and `FramesAgree` as hypotheses. See
"Block F's parts" in `research/investigations/spec-redesign/LEAN-L4.md`.
-/
