import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block B (#815): the overlap judgment is sound

The proofs of `OverlapSound`, `SameOrDisjointSound`, `CoverSound`,
`ContentWriteKeepsValidity` and `WindowPartsSound`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. They are facts of the judgment and
of concretization at one machine, and read no other block's statement.
`OverlapSound` takes lawful subscript cells (`LawfulSubscripts`, the form of
part L3's `SlotMapInjective`) and places whose subscripts and ranges the state
bounds by `len` through storage of window shape (`boundedIn`, `shapedAlong`).
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/
