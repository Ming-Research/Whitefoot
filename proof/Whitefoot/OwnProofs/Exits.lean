import Whitefoot.OwnProofs.ExitStacks
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E: a scope exit keeps the frame invariant

For the acting strand, `ScopeExitStepAgrees` uses `RowEventsAgreeShared`,
`edgeKeepsAgreement` and `SuspendedFramesAgree` with `ExitStackOrigins` and
`ScopeExitRecords`. `OtherExitStacksAgree` covers every other strand.
The scope end follows the row events and precedes the first pending release.
-/
