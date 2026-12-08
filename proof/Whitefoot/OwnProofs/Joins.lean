import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#818): joins, loop heads and scope exits keep the frame invariant

The proofs of `StartAgrees`, `EdgeKeepsAgreement`, `ScopeExitStepAgrees` and
`OwedStepAgrees`, each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file.
`ScopeExitStepAgrees` may take block D's `RowEventsAgree` and block F's
`SuspendedFramesAgree` as premises, and every one block B's and block C's
statements. `research/investigations/spec-redesign/LEAN-L4.md` gives the
blocks and what each may take as a premise.
-/
