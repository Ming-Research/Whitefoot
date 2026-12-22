import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1072): pending releases and ends of life keep the frame invariant

`OwedStepAgrees` is still open. Its proof reads `ExitStackOrigins`,
`PendingHeadOrigin` and `StateRootsHeld`. The last is needed because
`ExitFacts.accessible` lets a reference be formed through a statement's
binding to an object's state, so a frame may select a state a release then
consumes; `StateRootsHeld` gives that a frame selects only states its strand
holds. A release of the root of an
object concerns an object whose life has ended
(`ExitHistory.pendingObjectsEnded`, in `OwnProofs/PendingObjectsEnded.lean`),
which no strand holds or has begun on (`StatementObjectsLive`). A release of
a part leaves another release under the same root in the tail. New work from
handle ends precedes that tail. The release of an unreceived spawn result and
the retirement of the strand's own activation run with no frame.

The step that releases a place under a binding root is proved in
`OwnProofs/OwedBinding.lean` (`OwedBindingStepAgrees`).
-/
