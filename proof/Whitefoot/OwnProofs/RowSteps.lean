import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block D, part 2 (#924): a row's events keep the frame invariant

The proof of `RowEventsAgree`, a theorem of namespace `Kernel` whose type is
the statement, listed in `Whitefoot/theorems.txt` under this file, from the
statements of block D's parts 4 to 6, which part 2 states one per conjunct of
`frameAgrees`, and block B's statements as premises. Part 1 (#817) corrected
the shared definitions and wrote the lemmas on valuations in
`OwnProofs/Common.lean` and `OwnProofs/Interface.lean`.
`research/investigations/spec-redesign/LEAN-L4.md` gives block D's parts and
what each may take as a premise.
-/
