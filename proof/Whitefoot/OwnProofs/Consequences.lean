import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block G (#820): the statements the frame invariant gives

The proofs of `ConsumedNotReused`, `ValidReferenceExists`,
`HeaderSummaryCovers`, `StaticValidityIsRefValid`,
`ResolveAgreesWithConcretize`, `NoHoleObserved`, `RangeLenIsDifference`,
`NoReferenceInValues`, `ReleaseFixedPerEdge` and `ReleaseWalkOrder`, each a
theorem of namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Each may take `FramesAgree` as a
premise, and block B's statements.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/
