module

public import Whitefoot.SyntaxProof.WorkedSound
public import Whitefoot.SyntaxProof.WorkedToks

/-!
# A literal source record derives its literal tree

A source record given as literal bytes `bs`, with the items of its
derivation tree as a literal `items`, derives the tree of those items once
the kernel has checked facts of the literals (`LitFacts`): each token is
shaped, satisfies a terminal predicate and is legal in value; each item is a
derivation of `item`; each line begins with no lower word or with one of the
record's words `ws`; raw formation of each range of chunks forms the tokens
of its items; and, for each choice of which words start a segment, the
segments are runs of chunks whose tokens are the record's
(`WorkedChars.lean`, "A literal record's diagnostic segments").

The segments of a source record start at its lines whose column-zero lower
word the FIRST set of `item` holds, which the kernel cannot compute; every
choice gives segments that pass, and the record's own is one of them. The
line test stays a variable or an opaque witness, so that nothing evaluates
that FIRST set (`research/investigations/spec-redesign/LEAN-L2.md`, "What
the kernel evaluates"). With the segments passing, the recognizer derives
each segment and the whole record (`RecognitionExact`), and the tree it
gives is the literal one (`GrammarUnambiguous`). The worked example
(`Worked.lean`), the two programs of the first concurrent case
(`FirstCaseProof/Parses.lean`) and the first overlap case with its two
controls (`OverlapCaseProof/Parses.lean`) are such records.
-/

@[expose] public section


namespace Kernel

/-- What the kernel checks of a literal source record: its bytes `bs`, the
items `items` of its derivation tree, the lower words `ws` its lines may
begin with, its chunk boundaries `offs`, every range of chunks `ranges` that
some choice makes a segment, and the chunk boundaries `cut c` of its
segments when the words start a segment as the choice `c` says. -/
structure LitFacts (bs : Bytes) (items : List CTree) (ws : List Bytes) (offs : List Nat)
    (ranges : List (Nat × Nat)) (cut : List Bool → List Nat) : Prop where
  /-- The record is not empty. -/
  nonempty : bs.isEmpty = false
  /-- Each word is the lower word its own bytes begin with. -/
  wordsOwn : ∀ w ∈ ws, lowerBytesAt w = some w
  /-- Each line begins with no lower word or with one of the words. -/
  linesKnown : ∀ x ∈ lineStarts 0 true bs, knownWords ws x.2 = true
  /-- Each token is shaped, satisfies a terminal predicate and is legal in
  value, with the literal tables. -/
  tokensGood : ∀ t ∈ CTree.ctoksList items, tokGood termsLit wordsLit t = true
  /-- Each item is a derivation of `item`. -/
  itemsDerive : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true
  /-- Raw formation of each range forms the tokens of its items. -/
  rangesForm : ∀ p ∈ ranges,
    formsTo (offAt offs p.1) (sliceOf bs (offAt offs p.1) (offAt offs p.2)) (CTree.ctoksList (runOf items p.1 p.2)) = true
  /-- For each choice, the segments are the chunk runs of `cut`, each among
  `ranges`, and their items' tokens are the record's. -/
  cutsHold : ∀ c ∈ startChoices ws.length,
    segsBy ws c bs = (adjacent (cut c)).map (fun p => (offAt offs p.1, offAt offs p.2)) ∧
    (∀ p ∈ adjacent (cut c), p ∈ ranges) ∧
    (adjacent (cut c)).flatMap (fun p => CTree.ctoksList (runOf items p.1 p.2)) = CTree.ctoksList items

/-! ## Tokens and items -/

/-- A token of some of a record's items is a token of the record. -/
theorem ctoks_sub {items run : List CTree} (hrun : ∀ c ∈ run, c ∈ items) :
    ∀ t ∈ CTree.ctoksList run, t ∈ CTree.ctoksList items := by
  intro t ht
  rw [CTree.ctoksList_eq] at ht ⊢
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
  exact List.mem_flatMap.mpr ⟨c, hrun c hc, htc⟩

/-- Each token the kernel's check passes is shaped, satisfies a terminal
predicate and is legal in value, with the model's tables. -/
theorem good_tok {items : List CTree} (hT : ∀ t ∈ CTree.ctoksList items, tokGood termsLit wordsLit t = true)
    (t : CTok) (ht : t ∈ CTree.ctoksList items) :
    t.tok.shaped = true ∧ (tokSats t.tok).isEmpty = false ∧ valueLegal t.tok = true := by
  have h := hT t ht
  simp only [tokGood, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [shaped_tok]; exact h1, ?_, by rw [valueLegal_tok]; exact h3⟩
  rw [tokSats_eq, grammarTerms_eq, sat_fun]
  show (tokSatsBy termsLit (satC wordsLit t) (String.ofList t.chars)).isEmpty = false
  simpa using h2

/-- Each item the kernel's check passes derives `item`. -/
theorem item_shapes {items : List CTree}
    (hI : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true)
    (c : CTree) (hc : c ∈ items) : Shapes (.ref "item") [CTree.toTree c] := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (hI c hc)
  rw [List.isEmpty_iff.mp he] at hr
  obtain ⟨pre, hpre, hs⟩ :=
    rhsRests_sound (satC wordsLit) (fun t x h => by rw [sat_fun]; exact h) 100000 (.ref "item") [c] [] hr
  rw [List.append_nil] at hpre
  rw [← hpre] at hs
  exact hs

/-- A run of such items derives a repetition of `item`. -/
theorem star_items {items : List CTree}
    (hI : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true)
    (run : List CTree) (h : ∀ c ∈ run, c ∈ items) :
    Shapes (.star (.ref "item")) (CTree.toTreeList run) := by
  induction run with
  | nil => exact Shapes.starNil
  | cons c cs ih =>
    have hc := item_shapes hI c (h c (by simp))
    have hcs := ih (fun d hd => h d (by simp [hd]))
    exact Shapes.starCons hc hcs

/-- A run of such items derives `program`. -/
theorem program_shapes {items : List CTree}
    (hI : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true)
    (run : List CTree) (h : ∀ c ∈ run, c ∈ items) :
    Shapes (.ref "program") [Tree.node "program" (CTree.toTreeList run)] :=
  Shapes.ref production_program (star_items hI run h)

/-- The recognizer derives the tokens of a run of such items. -/
theorem derive_run (hR : RecognitionExact) {items : List CTree}
    (hT : ∀ t ∈ CTree.ctoksList items, tokGood termsLit wordsLit t = true)
    (hI : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true)
    (run : List CTree) (hrun : ∀ c ∈ run, c ∈ items) :
    ∃ n, derive "program" ((CTree.ctoksList run).map CTok.tok) = .ok n := by
  have hstart : "program" ∈ startNames := by
    unfold startNames
    exact List.Mem.head _
  refine (hR "program" _).2 hstart ?_ ?_
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (good_tok hT t' (ctoks_sub hrun t' ht')).1
  · rw [derives_iff_shapes]
    refine ⟨[Tree.node "program" (CTree.toTreeList run)], program_shapes hI run hrun, ?_⟩
    simp [Tree.tokensList, Tree.tokens, CTree.tokens_toTreeList]

/-- The recognizer derives the tree of the items from their tokens. -/
theorem derive_tree (hR : RecognitionExact) (hU : GrammarUnambiguous) {items : List CTree}
    (hT : ∀ t ∈ CTree.ctoksList items, tokGood termsLit wordsLit t = true)
    (hI : ∀ c ∈ items, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true) :
    derive "program" ((CTree.ctoksList items).map CTok.tok) = .ok (.node "program" (CTree.toTreeList items)) := by
  obtain ⟨n, hn⟩ := derive_run hR hT hI items (fun c hc => hc)
  have hsome : (production? "program").isSome = true := by simp [production_program]
  obtain ⟨hsh, htok⟩ := (hR "program" _).1 hsome n hn
  have hP : Shapes (.ref "program") [Tree.node "program" (CTree.toTreeList items)] :=
    program_shapes hI items (fun c hc => hc)
  have hPtok : (Tree.node "program" (CTree.toTreeList items)).tokens = (CTree.ctoksList items).map CTok.tok := by
    simp only [Tree.tokens, CTree.tokens_toTreeList]
  have hshaped : ∀ t ∈ n.tokens, t.shaped = true := by
    rw [htok]
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (good_tok hT t' ht').1
  have heq : n = Tree.node "program" (CTree.toTreeList items) :=
    hU "program" n _ hsh hP hshaped (by rw [htok, hPtok])
  rw [hn, heq]

/-! ## Segments -/

section
variable {bs : Bytes} {items : List CTree} {ws : List Bytes} {offs : List Nat}
  {ranges : List (Nat × Nat)} {cut : List Bool → List Nat}

/-- The record's segments, for the line test of any record kind: those of
the choice the test makes of the words. -/
theorem segments_kind (hne : bs.isEmpty = false) (hW : ∀ w ∈ ws, lowerBytesAt w = some w)
    (hL : ∀ x ∈ lineStarts 0 true bs, knownWords ws x.2 = true) (k : RecordKind) :
    segments k bs = segsBy ws (ws.map (isStart k)) bs := by
  have hne' : ¬ (bs.isEmpty = true) := by
    rw [hne]
    exact Bool.false_ne_true
  have hc : ∀ x ∈ lineStarts 0 true bs, isStart k x.2 = lineQ ws (ws.map (isStart k)) x.2 :=
    fun x hx => lineQ_eq (isStart k) (fun _ _ h => isStart_congr h) (fun _ h => isStart_none h) ws hW x.2 (hL x hx)
  rw [segments, ite_eq_right hne', startsFrom_eq]
  simp only [List.reverse_nil, List.nil_append]
  rw [List.filter_congr hc]
  rfl

/-- The record's segments are those of some choice of which of its words
start a segment; the choice is left opaque. -/
theorem segments_lit (hne : bs.isEmpty = false) (hW : ∀ w ∈ ws, lowerBytesAt w = some w)
    (hL : ∀ x ∈ lineStarts 0 true bs, knownWords ws x.2 = true) :
    ∃ c ∈ startChoices ws.length, segments .source bs = segsBy ws c bs := by
  refine ⟨ws.map (isStart .source), ?_, segments_kind hne hW hL .source⟩
  have h := mem_startChoices (ws.map (isStart .source))
  rw [List.length_map] at h
  exact h

/-- Each segment any choice gives passes segment judgment. -/
theorem judge_range (hR : RecognitionExact) (h : LitFacts bs items ws offs ranges cut)
    (p : Nat × Nat) (hp : p ∈ ranges) :
    judgeSegment .source (offAt offs p.1) (sliceOf bs (offAt offs p.1) (offAt offs p.2)) =
      ([], (CTree.ctoksList (runOf items p.1 p.2)).map CTok.tok) := by
  have hrun : ∀ c ∈ runOf items p.1 p.2, c ∈ items :=
    fun c hc => List.mem_of_mem_drop (List.mem_of_mem_take hc)
  obtain ⟨n, hn⟩ := derive_run hR h.tokensGood h.itemsDerive (runOf items p.1 p.2) hrun
  refine judgeSegment_pass (formsTo_eq (h.rangesForm p hp)) ?_ hn
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  have g := good_tok h.tokensGood t' (ctoks_sub hrun t' ht')
  exact ⟨g.2.1, g.2.2⟩

/-- The record passes segment judgment with its items' tokens. -/
theorem segmentFailures_lit (hR : RecognitionExact) (h : LitFacts bs items ws offs ranges cut) :
    segmentFailures .source bs = ([], (CTree.ctoksList items).map CTok.tok) := by
  obtain ⟨c, hc, hseg⟩ := segments_lit h.nonempty h.wordsOwn h.linesKnown
  obtain ⟨h1, h2, h3⟩ := h.cutsHold c hc
  rw [h1] at hseg
  rw [segmentFailures_of .source bs _ (offAt offs) (fun p => (CTree.ctoksList (runOf items p.1 p.2)).map CTok.tok) hseg
    (fun p hp => judge_range hR h p (h2 p hp)), ← h3, List.map_flatMap]

/-- A literal record whose facts the kernel has checked derives the tree of
its items, given that the recognizer is exact and the grammar unambiguous. -/
theorem literal_derives (hR : RecognitionExact) (hU : GrammarUnambiguous) (h : LitFacts bs items ws offs ranges cut) :
    judgeRecord .source bs = .derived (.node "program" (CTree.toTreeList items)) ((CTree.ctoksList items).map CTok.tok) :=
  judgeRecord_pass (segmentFailures_lit hR h) (derive_tree hR hU h.tokensGood h.itemsDerive)

end

end Kernel
