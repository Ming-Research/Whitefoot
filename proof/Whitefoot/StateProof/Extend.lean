import Whitefoot.StateProof.Basics

/-!
# Piece 3 of part L8's proofs: every transfer only adds and keeps a state well formed (#896)

This file will hold the proof of `TransfersExtend`: a function's entry state
is well formed, and each transfer extends its state and keeps it well formed,
from `Act.formedIn`, `joinFormed`, `HeaderInfo.formedIn`, `CallInfo.formedIn`
and the three naming laws of `StateLaws`. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take no other piece's statement as
the premise of an implication. `research/investigations/spec-redesign/LEAN-L8.md`,
"The pieces of the proofs", says what it proves and what it may take.
-/
