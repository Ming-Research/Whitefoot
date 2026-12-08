import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block H: a value is released exactly once

Item 821 corrected `ReleasedExactlyOnce` and the shared definitions it rests
on; the proofs, each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file, are the item
that continues #821. They may take as premises `FramesAgree`, block D's
`RowEventsAgree`, part L1's `ReachableWellFormed` (#777) and block E's
statements; `RowEventsAgree` takes nothing from this block.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks, what
each may take as a premise, and the method this block's proofs follow.
-/
