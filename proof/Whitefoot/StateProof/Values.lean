import Whitefoot.StateProof.Basics

/-!
# Piece 1 of part L8's proofs: the acts that make values (#894)

This file will hold the proof of `ValueActsCovered`: a literal, a read, a read through a reference, a row's application, a measure's read, a constant's read, a value of its own, a reference's formation and a payload binder's referent keep a covered arrival covered. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `TransfersExtend` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.
-/
