import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#927): scope exits and the steps they owe keep the frame invariant

The proofs of `ScopeExitStepAgrees` and `OwedStepAgrees`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Either may take block B's and block
C's statements as premises, and `ScopeExitStepAgrees` also block D's
`RowEventsAgree` and block F's `SuspendedFramesAgree`. Block E's other two
statements, `StartAgrees` and `EdgeKeepsAgreement`, are #926's, in
`OwnProofs/Joins.lean`. `research/investigations/spec-redesign/LEAN-L4.md`
gives the blocks, what each may take as a premise, and the argument block E's
research reached for each statement.
-/
