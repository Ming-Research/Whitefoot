import Whitefoot.SyntaxProof.WorkedDerive
import Whitefoot.SyntaxProof.WorkedSplit
import Whitefoot.SyntaxProof.WorkedCanon
import Whitefoot.SyntaxProof.WorkedBytes
import Whitefoot.SyntaxProof.WorkedGive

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
tree is a derivation of `item`, raw formation of each segment, the
rendering and the deliveries. The segments of a source record start at the
lines whose column-zero lower word the FIRST set of `item` holds, which the
kernel cannot compute either; the example's lines begin with no lower word,
`alias`, `enum` or `fn`, and every choice of which of the three start a
segment gives segments that pass (`WorkedSplit.lean`). With the segments
passing, the recognizer derives each segment and the whole record
(`RecognitionExact`), and the tree it gives is the literal one
(`GrammarUnambiguous`, `WorkedDerive.lean`).
-/

namespace Kernel

/-- Each segment any choice gives passes segment judgment. -/
theorem judge_range (hR : RecognitionExact) (p : Nat × Nat) (hp : p ∈ allRanges) :
    judgeSegment .source (offAt p.1) (sliceAt p.1 p.2) = ([], (CTree.ctoksList (runOf p.1 p.2)).map CTok.tok) := by
  have hrun : ∀ c ∈ runOf p.1 p.2, c ∈ exItems :=
    fun c hc => List.mem_of_mem_drop (List.mem_of_mem_take hc)
  obtain ⟨n, hn⟩ := derive_run hR (runOf p.1 p.2) hrun
  refine judgeSegment_pass (formsTo_eq (ranges_form p hp)) ?_ hn
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  have g := good_tok t' (ctoks_sub _ hrun t' ht')
  exact ⟨g.2.1, g.2.2⟩

/-- The example passes segment judgment with its tokens. -/
theorem segmentFailures_ex (hR : RecognitionExact) :
    segmentFailures .source exBytes = ([], (CTree.ctoksList exItems).map CTok.tok) := by
  obtain ⟨a, e, f, hseg⟩ := segments_ex
  obtain ⟨h1, h2, h3⟩ := case_facts a e f
  rw [h1] at hseg
  rw [segmentFailures_of .source exBytes _ offAt (fun p => (CTree.ctoksList (runOf p.1 p.2)).map CTok.tok) hseg
    (fun p hp => judge_range hR p (h2 p hp)), ← h3, List.map_flatMap]

/-- EX-1, given that the recognizer is exact and the grammar unambiguous. -/
theorem workedExampleCanonical_of (hR : RecognitionExact) (hU : GrammarUnambiguous) :
    WorkedExampleCanonical := by
  unfold WorkedExampleCanonical
  refine ⟨exTree, (CTree.ctoksList exItems).map CTok.tok, ?_, canonical_ex, giveFailures_ex⟩
  rw [workedExample_eq]
  exact judgeRecord_pass (segmentFailures_ex hR) (derive_ex hR hU)

end Kernel
