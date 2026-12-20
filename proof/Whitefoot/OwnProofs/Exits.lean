import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1071): a scope exit keeps the frame invariant

`ScopeExitStepAgrees` uses `RowEventsAgree`, `EdgeKeepsAgreement` and
`SuspendedFramesAgree` with `ExitStackOrigins` and `ScopeExitRecords`.
The scope end follows the row events and precedes the first pending release.
-/
