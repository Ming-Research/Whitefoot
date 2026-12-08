import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block D (#817): a row step keeps the frame invariant

The proofs of `RowEventsAgree`, `GotoStepAgrees` and `CreateStepAgrees`, each
a theorem of namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. `GotoStepAgrees` may take
`RowEventsAgree`, block E's `EdgeKeepsAgreement` and block F's
`SuspendedFramesAgree` as premises, and any of the three may take block B's
statements. `research/investigations/spec-redesign/LEAN-L4.md` gives the
blocks and what each may take as a premise.
-/
