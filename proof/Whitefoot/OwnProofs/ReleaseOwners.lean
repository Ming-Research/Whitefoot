import Whitefoot.OwnProofs.Handles

/-!
# Part L4, block H, part 2 (#1037) — scope exits and returns

`Realized.ScopeAndReturn` concerns the store after a successful row.
`RowEventsAgree` applies there even when the input order prevents the
control from committing. The return case must also account for the
argument temporaries that `ownersLive` permits before a self transfer.
-/
