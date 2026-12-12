import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block D, part 3 (#920): a step to a node of its function, and a creation

The proofs of `GotoStepAgrees` and `CreateStepAgrees`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Each may take `RowEventsAgree`,
block E's `EdgeKeepsAgreement` and block F's `SuspendedFramesAgree` as
premises, and block B's statements. A transfer's node has no successor, so
its edge to node 0 is proved from what a transfer leaves (`transferLeaves`,
`entryHeld`). `research/investigations/spec-redesign/LEAN-L4.md` gives block
D's parts and what each may take as a premise.
-/
