import Whitefoot.StateProof.Basics

/-!
# Piece 1 of part L8's proofs: the acts that make values (#894)

This file will hold the proof of `ValueActsCovered`: a literal, a read, a read through a reference, a row's application, a measure's read, a constant's read, a value of its own, a reference's formation and a payload binder's referent keep a covered arrival covered. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `TransfersExtend` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.

It also gives `SourceFactsHold` from `ValueActsCovered` and `EdgeActsCovered`
by cases on the act (`sourceFactsHold_of_pieces`). The case split is
exhaustive, so a constructor of `Act` that neither statement lists, and that
is no write, fails this file's build.
-/

namespace Kernel

/-- Every act but a write is listed by `ValueActsCovered` or by
`EdgeActsCovered`, so the two give `SourceFactsHold`. -/
theorem sourceFactsHold_of_pieces (hv : ValueActsCovered) (he : EdgeActsCovered) :
    SourceFactsHold := by
  intro σ st a a' v act hl hwf hf hc hw ht htk
  cases act with
  | lit n x ty => exact hv σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, rfl⟩) htk
  | read n r p => exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | readThrough n r p =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))) htk
  | row n r args ty =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | measure n x m =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))))) htk
  | constant n k =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))) htk
  | own n ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))) htk
  | form n r p ty e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, rfl⟩)))))))) htk
  | formRange n len r p ty sel e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩))))))))) htk
  | payloadRef n s vn f ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, _, _, _, rfl⟩))))))))) htk
  | declare x r y ver => exact he σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, _, rfl⟩) htk
  | write r p w ver => exact (hw _ _ _ _ rfl).elim
  | through r p w ver => exact (ht _ _ _ _ rfl).elim
  | branch c t site => exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | arm s arms k site =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) htk
  | atomic r ver ty site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))) htk
  | binder x u inside site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | leave r =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))) htk

end Kernel
