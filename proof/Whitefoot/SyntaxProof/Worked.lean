module

public import Whitefoot.SyntaxProof.LiteralRecord
public import Whitefoot.SyntaxProof.WorkedTokens
public import Whitefoot.SyntaxProof.WorkedShapes
public import Whitefoot.SyntaxProof.WorkedSegments
public import Whitefoot.SyntaxProof.WorkedCanon
public import Whitefoot.SyntaxProof.WorkedBytes
public import Whitefoot.SyntaxProof.WorkedGive

/-!
# The proof that the worked example passes the syntactic stages

Proves `WorkedExampleCanonical`: EX-1 derives, is its own canonical rendering
and meets GIVE-1. It takes `RecognitionExact` and `GrammarUnambiguous` as
the premise of an implication. `research/investigations/spec-
redesign/LEAN-L2.md`, "The pieces of the proofs", names every piece's
statements and premises.

The kernel cannot run the model's judgment of the example, so it checks
facts of literal data, each in a module of its own (`WorkedData.lean`): the
example's bytes, the tokens of its derivation tree, that each item of the
tree is a derivation of `item`, its lines and segments, the rendering and
the deliveries. The example is a literal record, and the facts of its
tokens, items and segments are those `LitFacts` names, from which it derives
its literal tree (`LiteralRecord.lean`).
-/

@[expose] public section


namespace Kernel

/-- What the kernel checks of the worked example as a literal record. -/
theorem exFacts : LitFacts exBytes exItems exWords exOffs exRanges exCut :=
  ⟨exBytes_nonempty, exWords_own, exLines_known, exItems_tokGood, exItems_derive, exRanges_form, exCuts_hold⟩

/-- EX-1, given that the recognizer is exact and the grammar unambiguous. -/
theorem workedExampleCanonical_of (hR : RecognitionExact) (hU : GrammarUnambiguous) :
    WorkedExampleCanonical := by
  unfold WorkedExampleCanonical
  refine ⟨exTree, (CTree.ctoksList exItems).map CTok.tok, ?_, canonical_ex, giveFailures_ex⟩
  rw [workedExample_eq]
  exact literal_derives hR hU exFacts

end Kernel
