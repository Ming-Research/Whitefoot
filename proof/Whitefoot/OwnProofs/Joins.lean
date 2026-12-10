import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#926): joins and loop heads keep the frame invariant, and the start agrees

The proofs of `StartAgrees` and `EdgeKeepsAgreement`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Either may take block B's and block
C's statements as premises. Block E's other two statements,
`ScopeExitStepAgrees` and `OwedStepAgrees`, are #927's, in
`OwnProofs/Exits.lean`. `research/investigations/spec-redesign/LEAN-L4.md`
gives the blocks, what each may take as a premise, and the argument block E's
research reached for each statement.
-/
