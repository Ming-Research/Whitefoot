import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1072): pending releases and ends of life keep the frame invariant

`OwedStepAgrees` uses `ExitStackOrigins` and `PendingHeadOrigin`. A release
of a part leaves another release under the same root in the tail. New work
from handle ends precedes that tail. The release of an unreceived spawn
result and the retirement of the strand's own activation run with no frame.
-/
