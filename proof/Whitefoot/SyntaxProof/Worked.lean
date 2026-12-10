import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.WorkedFacts
import Whitefoot.SyntaxProof.WorkedTables
import Whitefoot.SyntaxProof.WorkedBytes
import Whitefoot.SyntaxProof.WorkedTokens
import Whitefoot.SyntaxProof.WorkedShapes
import Whitefoot.SyntaxProof.WorkedSegments
import Whitefoot.SyntaxProof.WorkedRender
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
segment gives segments that pass. With the
segments passing, the recognizer derives each segment and the whole record
(`RecognitionExact`), and the tree it gives is the literal one
(`GrammarUnambiguous`).
-/

namespace Kernel

/-! ## The checker of derivation trees is sound -/

/-- A tail the checker gives follows a prefix the right-hand side derives. -/
theorem rhsRests_sound (sat : CTok → Terminal → Bool)
    (hsat : ∀ t x, sat t x = true → satisfies t.tok x = true) :
    ∀ (f : Nat) (e : Ebnf) (ts r : List CTree), r ∈ rhsRests sat f e ts →
      ∃ pre, ts = pre ++ r ∧ Shapes e (CTree.toTreeList pre) := by
  intro f
  induction f with
  | zero => intro e ts r h; simp [rhsRests] at h
  | succ f ih =>
    intro e ts r h
    cases e with
    | term x =>
      rcases ts with _ | ⟨c, rest⟩
      · simp [rhsRests] at h
      · cases c with
        | leaf t =>
          simp only [rhsRests] at h
          by_cases hs : sat t x = true
          · rw [ite_eq_left hs, List.mem_singleton] at h
            refine ⟨[CTree.leaf t], by simp [h], ?_⟩
            simp only [CTree.toTreeList, CTree.toTree]
            exact Shapes.term (hsat t x hs)
          · rw [ite_eq_right hs] at h
            simp at h
        | node p kids => simp [rhsRests] at h
    | ref name =>
      rcases ts with _ | ⟨c, rest⟩
      · simp [rhsRests] at h
      · cases c with
        | leaf t => simp [rhsRests] at h
        | node p kids =>
          simp only [rhsRests] at h
          by_cases hp : p = name
          · rw [ite_eq_left hp] at h
            cases hpr : production? name with
            | none => simp [hpr] at h
            | some pr =>
              simp only [hpr] at h
              by_cases ha : (rhsRests sat f pr.rhs kids).any List.isEmpty = true
              · rw [ite_eq_left ha, List.mem_singleton] at h
                obtain ⟨r', hr', he⟩ := List.any_eq_true.mp ha
                have hr0 : r' = [] := List.isEmpty_iff.mp he
                rw [hr0] at hr'
                obtain ⟨pre, hk, hs⟩ := ih pr.rhs kids [] hr'
                rw [List.append_nil] at hk
                rw [← hk] at hs
                refine ⟨[CTree.node p kids], by simp [h], ?_⟩
                simp only [CTree.toTreeList, CTree.toTree]
                rw [hp]
                exact Shapes.ref hpr hs
              · rw [ite_eq_right ha] at h
                simp at h
          · rw [ite_eq_right hp] at h
            simp at h
    | seq xs =>
      rcases xs with _ | ⟨x, xs⟩
      · simp only [rhsRests, List.mem_singleton] at h
        exact ⟨[], by simp [h], Shapes.seqNil⟩
      · simp only [rhsRests, List.mem_flatMap] at h
        obtain ⟨m, hm, hr⟩ := h
        obtain ⟨a1, h1, s1⟩ := ih x ts m hm
        obtain ⟨a2, h2, s2⟩ := ih (.seq xs) m r hr
        refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
        rw [CTree.toTreeList_append]
        exact Shapes.seqCons s1 s2
    | alt xs =>
      simp only [rhsRests, List.mem_flatMap] at h
      obtain ⟨x, hx, hr⟩ := h
      obtain ⟨pre, h1, s1⟩ := ih x ts r hr
      exact ⟨pre, h1, Shapes.alt hx s1⟩
    | opt x =>
      simp only [rhsRests, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨[], by simp [h], Shapes.optNone⟩
      · obtain ⟨pre, h1, s1⟩ := ih x ts r h
        exact ⟨pre, h1, Shapes.optSome s1⟩
    | star x =>
      simp only [rhsRests, List.mem_cons, List.mem_flatMap] at h
      rcases h with h | ⟨m, hm, hr⟩
      · exact ⟨[], by simp [h], Shapes.starNil⟩
      · obtain ⟨a1, h1, s1⟩ := ih x ts m hm
        obtain ⟨a2, h2, s2⟩ := ih (.star x) m r hr
        refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
        rw [CTree.toTreeList_append]
        exact Shapes.starCons s1 s2
    | plus x =>
      simp only [rhsRests, List.mem_flatMap] at h
      obtain ⟨m, hm, hr⟩ := h
      obtain ⟨a1, h1, s1⟩ := ih x ts m hm
      obtain ⟨a2, h2, s2⟩ := ih (.star x) m r hr
      refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
      rw [CTree.toTreeList_append]
      exact Shapes.plus s1 s2

/-! ## The example's tokens and derivations -/

/-- `satC` with the literal reserved words is `satisfies`. -/
theorem sat_fun (t : CTok) : satisfies t.tok = satC wordsLit t := by
  funext x
  rw [satisfies_tok, reservedWords_eq]

/-- `Tok.shaped` is `shapedOf` of the token's own shape, text and bytes. -/
theorem shaped_eq (u : Tok) : u.shaped = shapedOf u.shape u.text (bytesOf u.text) := by
  unfold Tok.shaped shapedOf
  cases formSegment 0 (bytesOf u.text) with
  | error e => rfl
  | ok l => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- `shapedC` is `Tok.shaped`. -/
theorem shaped_tok (t : CTok) : t.tok.shaped = shapedC t := by
  rw [shapedC_eq]
  exact shaped_eq t.tok

/-- Every token of the example is shaped, satisfies a terminal predicate and
is legal in value. -/
theorem good_tok (t : CTok) (ht : t ∈ CTree.ctoksList exItems) :
    t.tok.shaped = true ∧ (tokSats t.tok).isEmpty = false ∧ valueLegal t.tok = true := by
  have h := exItems_tokGood t ht
  simp only [tokGood, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [shaped_tok]; exact h1, ?_, by rw [valueLegal_tok]; exact h3⟩
  rw [tokSats_eq, grammarTerms_eq, sat_fun]
  show (tokSatsBy termsLit (satC wordsLit t) (String.ofList t.chars)).isEmpty = false
  simpa using h2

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

/-! ## The example's segments -/

/-- The offsets of the example's lines that a line test selects, when the
test depends on the lower word alone and holds of no line without one. -/
theorem filter_starts (q : Bytes → Bool)
    (hq : ∀ bs bs', lowerWordAt bs = lowerWordAt bs' → q bs = q bs')
    (hn : ∀ bs, lowerWordAt bs = none → q bs = false) :
    ((lineStarts 0 true exBytes).filter fun x => q x.2).map (·.1) = boundsAEF (q aliasB) (q enumB) (q fnB) := by
  have hc : ∀ x ∈ lineStarts 0 true exBytes, q x.2 = qOf (q aliasB) (q enumB) (q fnB) (wordClass x.2) :=
    fun x hx => isStart_class q hq hn x.2 (starts_class x hx)
  rw [List.filter_congr hc]
  exact starts_bounds (q aliasB) (q enumB) (q fnB)

/-- The example's segments are those of some choice of which of `alias`,
`enum` and `fn` start a segment; the choice is left opaque, so that nothing
evaluates the FIRST set. -/
theorem segments_ex : ∃ a e f, segments .source exBytes = segsFormula a e f := by
  have hne : ¬ (exBytes.isEmpty = true) := by
    have h : exBytes.isEmpty = false := rfl
    rw [h]
    exact Bool.false_ne_true
  refine ⟨isStart .source aliasB, isStart .source enumB, isStart .source fnB, ?_⟩
  rw [segments, ite_eq_right hne, startsFrom_eq, exBytes_length,
    filter_starts (isStart .source) (fun _ _ h => isStart_congr h) (fun _ h => isStart_none h)]
  simp only [segsFormula, List.reverse_nil, List.nil_append]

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

/-- The example is its own canonical rendering. -/
theorem canonical_ex : canonical exTree workedExample = true := by
  unfold canonical
  rw [rendering_ex]
  exact beq_self_eq_true _

/-- EX-1, given that the recognizer is exact and the grammar unambiguous. -/
theorem workedExampleCanonical_of (hR : RecognitionExact) (hU : GrammarUnambiguous) :
    WorkedExampleCanonical := by
  unfold WorkedExampleCanonical
  refine ⟨exTree, (CTree.ctoksList exItems).map CTok.tok, ?_, canonical_ex, giveFailures_ex⟩
  rw [workedExample_eq]
  exact judgeRecord_pass (segmentFailures_ex hR) (derive_ex hR hU)

end Kernel
