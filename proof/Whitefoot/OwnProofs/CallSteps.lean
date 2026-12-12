import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

The proofs of `CallEntryAgrees` and `ReturnAgrees`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Each may take block D's
`RowEventsAgree`, block E's `EdgeKeepsAgreement`, part 4's
`SuspendedFramesAgree`, block B's `OverlapSound` and the soundness of the
judgment that a write may be a proper prefix of a reference's place for a
call's written paths as premises.
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
the argument and the corrections of other blocks this part waits for.
-/
