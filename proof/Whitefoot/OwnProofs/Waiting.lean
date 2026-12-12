import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 4 (#931): the frames that wait on calls

The proofs of `SuspendedFramesAgree` and `CallAliasing`, each a theorem of
namespace `Kernel` whose type is the statement, or `CallAliasing` under
`FramesAgree`, listed in `Whitefoot/theorems.txt` under this file. Each may
take part 2's `WritesUnderRow`, block D's `RowEventsAgree` and block B's
statements as premises; `CallAliasing` takes `FramesAgree`, as block G's
statements do. `research/investigations/spec-redesign/LEAN-L4.md`, "Block F's
parts", gives the argument and the corrections of other blocks this part waits
for.
-/
