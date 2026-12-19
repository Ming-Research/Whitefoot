import Whitefoot.StateProof.Basics

/-!
# Piece 2 of part L8's proofs: the acts that change roots, and the edges (#895)

This file will hold the proof of `WriteKeepsCovered` and `EdgeActsCovered`: a write, a write through a reference, a binding's coming to exist, a branch's edge, a selection's arm, a counted binder's edge, the entry of an atomic statement's block and a root's leaving scope keep a covered arrival covered. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `TransfersExtend` and `ValuesForCovered` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.
-/
