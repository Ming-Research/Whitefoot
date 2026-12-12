import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block C (#916): the static procedures terminate

The proofs of `HeaderSummaryConverges`, `ReleaseTraversalTerminates` and
`NodropNeverReleased`, each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file. They are facts
of the analysis and of the release's type traversal, and read no other block's
statement. `research/investigations/spec-redesign/LEAN-L4.md` gives the blocks
and what each may take as a premise.
-/
