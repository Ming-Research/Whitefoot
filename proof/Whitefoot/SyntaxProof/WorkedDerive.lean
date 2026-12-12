import Whitefoot.SyntaxProof.WorkedSound
import Whitefoot.SyntaxProof.WorkedToks
import Whitefoot.SyntaxProof.WorkedShapes

/-!
# The recognizer derives the worked example's literal tree

Each item of the literal tree derives `item` (`WorkedShapes.lean`,
`WorkedSound.lean`); with `RecognitionExact` the recognizer derives every run
of items and the whole record, and with `GrammarUnambiguous` the tree it
gives is the literal one.
-/

namespace Kernel

/-- Each item of the example derives `item`. -/
theorem item_shapes (c : CTree) (hc : c ∈ exItems) : Shapes (.ref "item") [CTree.toTree c] := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (exItems_derive c hc)
  rw [List.isEmpty_iff.mp he] at hr
  obtain ⟨pre, hpre, hs⟩ :=
    rhsRests_sound (satC wordsLit) (fun t x h => by rw [sat_fun]; exact h) 100000 (.ref "item") [c] [] hr
  rw [List.append_nil] at hpre
  rw [← hpre] at hs
  exact hs

/-- A run of the example's items derives a repetition of `item`. -/
theorem star_items (run : List CTree) (h : ∀ c ∈ run, c ∈ exItems) :
    Shapes (.star (.ref "item")) (CTree.toTreeList run) := by
  induction run with
  | nil => exact Shapes.starNil
  | cons c cs ih =>
    have hc := item_shapes c (h c (by simp))
    have hcs := ih (fun d hd => h d (by simp [hd]))
    have hst := Shapes.starCons hc hcs
    exact hst

/-- A run of the example's items derives `program`. -/
theorem program_shapes (run : List CTree) (h : ∀ c ∈ run, c ∈ exItems) :
    Shapes (.ref "program") [Tree.node "program" (CTree.toTreeList run)] :=
  Shapes.ref production_program (star_items run h)

/-- The recognizer derives the tokens of a run of the example's items. -/
theorem derive_run (hR : RecognitionExact) (run : List CTree) (hrun : ∀ c ∈ run, c ∈ exItems) :
    ∃ n, derive "program" ((CTree.ctoksList run).map CTok.tok) = .ok n := by
  have hstart : "program" ∈ startNames := by
    unfold startNames
    exact List.Mem.head _
  refine (hR "program" _).2 hstart ?_ ?_
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (good_tok t' (ctoks_sub run hrun t' ht')).1
  · rw [derives_iff_shapes]
    refine ⟨[Tree.node "program" (CTree.toTreeList run)], program_shapes run hrun, ?_⟩
    simp [Tree.tokensList, Tree.tokens, CTree.tokens_toTreeList]

/-- The recognizer derives the example's tree from its tokens. -/
theorem derive_ex (hR : RecognitionExact) (hU : GrammarUnambiguous) :
    derive "program" ((CTree.ctoksList exItems).map CTok.tok) = .ok exTree := by
  obtain ⟨n, hn⟩ := derive_run hR exItems (fun c hc => hc)
  have hsome : (production? "program").isSome = true := by simp [production_program]
  obtain ⟨hsh, htok⟩ := (hR "program" _).1 hsome n hn
  have hT : Shapes (.ref "program") [exTree] := program_shapes exItems (fun c hc => hc)
  have hTtok : exTree.tokens = (CTree.ctoksList exItems).map CTok.tok := by
    simp only [exTree, Tree.tokens, CTree.tokens_toTreeList]
  have hshaped : ∀ t ∈ n.tokens, t.shaped = true := by
    rw [htok]
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (good_tok t' ht').1
  have heq : n = exTree := hU "program" n exTree hsh hT hshaped (by rw [htok, hTtok])
  rw [hn, heq]

end Kernel
