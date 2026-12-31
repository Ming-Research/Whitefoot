module

public import Whitefoot.ReadTrees
public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.SyntaxProof.DeliveryTrees

/-!
# What holds of a readable tree

A tree a record derives is readable (`readable_of_derived`). A name the reader
gives is spelled as no fixed word, and it satisfies the terminal of its shape
alone (`given_terminal`).
-/

@[expose] public section


namespace Kernel.ReadTrees

/-! ## Shapes and tokens of the children -/

/-- A node among the trees of a derivation is one of its production's. -/
theorem shapes_node {e : Ebnf} {ks : List Tree} (h : Shapes e ks) :
    ∀ n cs, Tree.node n cs ∈ ks → Shapes (.ref n) [.node n cs] := by
  induction h with
  | term _ =>
    intro n cs mem
    cases List.mem_singleton.1 mem
  | ref hp hk _ =>
    intro n cs mem
    cases List.mem_singleton.1 mem
    exact .ref hp hk
  | seqNil =>
    intro _ _ mem
    cases mem
  | seqCons _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)
  | alt _ _ ih => exact ih
  | optNone =>
    intro _ _ mem
    cases mem
  | optSome _ ih => exact ih
  | starNil =>
    intro _ _ mem
    cases mem
  | starCons _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)
  | plus _ _ a b => exact fun n cs mem => (List.mem_append.1 mem).elim (a n cs) (b n cs)

theorem shapes_kids {n : String} {ks : List Tree} (h : Shapes (.ref n) [.node n ks]) :
    ∃ p, production? n = some p ∧ Shapes p.rhs ks := by
  cases h with
  | ref hp hk => exact ⟨_, hp, hk⟩

theorem shapes_kid {n m : String} {ks cs : List Tree} (h : Shapes (.ref n) [.node n ks]) (mem : .node m cs ∈ ks) :
    Shapes (.ref m) [.node m cs] := by
  obtain ⟨_, _, inner⟩ := shapes_kids h
  exact shapes_node inner m cs mem

theorem tokens_kid {n : String} {k : Tree} {ks : List Tree} {t : Tok} (mem : k ∈ ks) (there : t ∈ k.tokens) :
    t ∈ (Tree.node n ks).tokens := RenderInv.mem_tokensList mem there

/-! ## The words of parameters -/

theorem params_kids : ∀ {ks : List Tree}, Tree.paramsShapedList ks = true → ∀ k ∈ ks, k.paramsShaped = true
  | [], _, _, mem => by cases mem
  | k :: ks, h, x, mem => by
    rw [show Tree.paramsShapedList (k :: ks) = (k.paramsShaped && Tree.paramsShapedList ks) from by
      rw [Tree.paramsShapedList], Bool.and_eq_true] at h
    rcases List.mem_cons.1 mem with rfl | mem
    · exact h.1
    · exact params_kids h.2 x mem

theorem params_node {p : String} {ks : List Tree} (h : (Tree.node p ks).paramsShaped = true) :
    (p != "param" || ks.all fun
      | .leaf t => t.shaped
      | .node .. => true) = true ∧ Tree.paramsShapedList ks = true := by
  rw [Tree.paramsShaped, Bool.and_eq_true] at h
  exact h

theorem params_kid {p : String} {ks : List Tree} (h : (Tree.node p ks).paramsShaped = true) {k : Tree} (mem : k ∈ ks) :
    k.paramsShaped = true := params_kids (params_node h).2 k mem

/-- A word a parameter writes itself is one the lexer forms. -/
theorem param_shaped {ks : List Tree} (h : (Tree.node "param" ks).paramsShaped = true) {t : Tok}
    (mem : Tree.leaf t ∈ ks) : t.shaped = true := by
  have h := (params_node h).1
  rw [show (("param" : String) != "param") = false from by decide, Bool.false_or] at h
  exact List.all_eq_true.1 h _ mem

mutual
theorem params_of_shaped : ∀ (n : Tree), (∀ t ∈ n.tokens, t.shaped = true) → n.paramsShaped = true
  | .leaf _, _ => by rw [Tree.paramsShaped]
  | .node p ks, h => by
    have h : ∀ t ∈ Tree.tokensList ks, t.shaped = true := h
    rw [Tree.paramsShaped, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨.inr (List.all_eq_true.2 fun k mem => ?_), params_of_shapedList ks h⟩
    cases k with
    | leaf t => exact h t (RenderInv.mem_tokensList mem (by simp [Tree.tokens]))
    | node _ _ => rfl

theorem params_of_shapedList : ∀ (ks : List Tree), (∀ t ∈ Tree.tokensList ks, t.shaped = true) →
    Tree.paramsShapedList ks = true
  | [], _ => by rw [Tree.paramsShapedList]
  | k :: ks, h => by
    rw [Tree.paramsShapedList, Bool.and_eq_true]
    exact ⟨params_of_shaped k fun t mem => h t (List.mem_append_left _ mem),
      params_of_shapedList ks fun t mem => h t (List.mem_append_right _ mem)⟩
end

/-! ## The spans of tokens -/

def segment (kind : RecordKind) (bs : Bytes) (p : Nat × Nat) :=
  judgeSegment kind p.1 ((bs.drop p.1).take (p.2 - p.1))

/-- The tokens of a record's segments are each there once and have a width. -/
private theorem ordered (kind : RecordKind) (bs : Bytes) (ss : List (Nat × Nat))
    (pass : ∀ r ∈ ss.map (segment kind bs), r.1 = [])
    (link : ∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1)
    (width : ∀ p ∈ ss, p.1 ≤ p.2) (lo : Nat) (first : ∀ p, ss.head? = some p → lo ≤ p.1) :
    let ts := (ss.map (segment kind bs)).flatMap (·.2)
    (∀ t ∈ ts, lo ≤ t.start ∧ t.start < t.stop) ∧ ts.Nodup := by
  induction ss generalizing lo with
  | nil => simp
  | cons p ps ih =>
    have ok := pass _ (List.mem_map_of_mem List.mem_cons_self)
    have formed := (RenderInv.judgeSegment_pass (kind := kind) (pos := p.1)
      (bs := (bs.drop p.1).take (p.2 - p.1)) ok).1
    obtain ⟨placed, sorted, _⟩ := lexLossless _ _ _ formed
    have after : ∀ q, ps.head? = some q → p.2 ≤ q.1 := by
      intro q eq
      cases ps with
      | nil => cases eq
      | cons r rs =>
        cases eq
        exact Nat.le_of_eq (link 0 (by simp))
    obtain ⟨later, distinct⟩ := ih (fun r hr => pass r (List.mem_cons_of_mem _ hr))
      (fun i hi => link (i+1) (by simpa using hi)) (fun r hr => width r (List.mem_cons_of_mem _ hr)) p.2 after
    have bounds : ∀ t ∈ (segment kind bs p).2, lo ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ p.2 := by
      intro t ht
      obtain ⟨start, pos, stop, _⟩ := placed t ht
      have lower := first p rfl
      have w := width p List.mem_cons_self
      rw [List.length_take] at stop
      omega
    have uniq : (segment kind bs p).2.Nodup := by
      have aux : ∀ l : List Tok, (∀ t ∈ l, t.start < t.stop) →
          l.Pairwise (fun a b => a.stop ≤ b.start) → l.Nodup := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          intro pos order
          obtain ⟨before, rest⟩ := List.pairwise_cons.mp order
          exact List.nodup_cons.mpr ⟨fun h => Nat.not_le_of_gt (pos t List.mem_cons_self) (before t h),
            ih (fun x hx => pos x (List.mem_cons_of_mem _ hx)) rest⟩
      exact aux _ (fun t ht => (bounds t ht).2.1) sorted
    simp only [List.map_cons, List.flatMap_cons]
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact ⟨(bounds t h).1, (bounds t h).2.1⟩
      · exact ⟨Nat.le_trans (first p rfl) (Nat.le_trans (width p List.mem_cons_self) (later t h).1), (later t h).2⟩
    · rw [List.Nodup, List.pairwise_append]
      refine ⟨uniq, distinct, ?_⟩
      intro t ht u hu same
      subst u
      exact Nat.not_le_of_gt (bounds t ht).2.1 (Nat.le_trans (bounds t ht).2.2 (later t hu).1)

/-- Every token of a tree a record derives is there once and has a width. -/
theorem derived_spans {kind : RecordKind} {bs : Bytes} {tree : Tree} {toks : List Tok}
    (derived : judgeRecord kind bs = .derived tree toks) :
    tree.tokens.Nodup ∧ ∀ t ∈ tree.tokens, t.start < t.stop := by
  obtain ⟨all, flat, der⟩ := RenderInv.judgeRecord_derived derived
  have same := ((recognitionExact kind.start toks).1 (RenderInv.start_isSome kind) tree der).2
  obtain ⟨_, _, _, link, strict⟩ := segmentsPartition kind bs
  have width : ∀ p ∈ segments kind bs, p.1 ≤ p.2 := by
    by_cases empty : bs = []
    · subst bs
      simp [segments]
    · exact fun p hp => Nat.le_of_lt (strict empty p hp)
  have ord := ordered kind bs (segments kind bs) all link width 0 (fun _ _ => Nat.zero_le _)
  rw [same, ← flat]
  exact ⟨ord.2, fun t ht => (ord.1 t ht).2⟩

theorem kid_tokens {n : String} {k : Tree} {ks : List Tree} (mem : k ∈ ks) : k.tokens.Sublist (Tree.node n ks).tokens := by
  show k.tokens.Sublist (Tree.tokensList ks)
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem mem
  rw [Tree.tokensList_append, Tree.tokensList]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- Tokens in the order of their offsets are each there once and have a width. -/
theorem ascending_spans : ∀ {ts : List Tok} {lo : Nat}, ascending lo ts = true →
    (∀ t ∈ ts, lo ≤ t.start ∧ t.start < t.stop) ∧ ts.Nodup
  | [], _, _ => ⟨fun _ mem => (List.not_mem_nil mem).elim, List.nodup_nil⟩
  | t :: ts, lo, h => by
    rw [ascending, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨⟨low, wide⟩, rest⟩ := h
    obtain ⟨later, once⟩ := ascending_spans rest
    refine ⟨fun u mem => ?_, List.nodup_cons.2 ⟨fun mem => ?_, once⟩⟩
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨low, wide⟩
      · have := later u mem
        omega
    · have := (later t mem).1
      omega

/-! ## Derived trees -/

theorem kid_of_kids {k n : Tree} (mem : k ∈ n.kids) : ∃ p ks, n = .node p ks ∧ k ∈ ks := by
  cases n with
  | leaf t => cases mem
  | node p ks => exact ⟨p, ks, rfl, mem⟩

/-- A declaration of a tree a record derives is readable. -/
theorem readable_of_derived {kind : RecordKind} {bs : Bytes} {tree item d : Tree} {toks : List Tok}
    (derived : judgeRecord kind bs = .derived tree toks) (hi : item ∈ tree.kids) (hd : d ∈ item.kids)
    (node : d.prod ≠ "") : d.Readable := by
  obtain ⟨hall, hflat, hder⟩ := RenderInv.judgeRecord_derived derived
  obtain ⟨shapes, tokens⟩ := (recognitionExact _ toks).1 (RenderInv.start_isSome kind) tree hder
  have shaped : ∀ t ∈ tree.tokens, t.shaped = true := fun t mem => by
    rw [tokens, ← hflat] at mem
    exact (RenderInv.judged_tokens lexShaped hall t mem).1
  obtain ⟨start, items, rfl, hi⟩ := kid_of_kids hi
  obtain ⟨ip, iks, rfl, hd⟩ := kid_of_kids hd
  have words : ∀ t ∈ d.tokens, t.shaped = true := fun t mem => shaped t (tokens_kid hi (tokens_kid hd mem))
  cases d with
  | leaf t => exact absurd rfl node
  | node p ks =>
    have itemShapes := shapes_node shapes start items (List.mem_singleton.2 rfl)
    have spans := derived_spans derived
    have within := (kid_tokens (n := ip) hd).trans (kid_tokens (n := start) hi)
    exact ⟨shapes_kid (shapes_kid itemShapes hi) hd, fun t mem => by rw [Tok.readable, words t mem, Bool.true_or],
      params_of_shaped _ words, spans.1.sublist within, fun t mem => spans.2 t (within.subset mem)⟩

/-! ## The names a reader gives -/

theorem given_head {t : Tok} (h : t.given = true) : t.text.toList.head? = some '@' := by
  unfold Tok.given at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact eq_of_beq h.1.2

/-- A readable token that does not start as a given name is one the lexer
forms. -/
theorem readable_shaped {t : Tok} (h : t.readable = true) (plain : t.text.toList.head? ≠ some '@') : t.shaped = true :=
  (Bool.or_eq_true_iff.1 h).resolve_right fun given => plain (given_head given)

theorem given_shape {t : Tok} (h : t.given = true) : t.shape = .lower ∨ t.shape = .upper := by
  unfold Tok.given at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1.1.imp eq_of_beq eq_of_beq

theorem fixed_plain : ∀ w ∈ reservedWords, w.toList.head? ≠ some '@' := by decide +kernel

/-- A given name satisfies the terminal of its shape, whatever word it is. -/
theorem given_ident {t : Tok} (h : t.given = true) (low : t.shape = .lower) : satisfies t .ident = true := by
  have free : reservedWords.contains t.text = false := by
    cases e : reservedWords.contains t.text with
    | false => rfl
    | true => exact absurd (given_head h) (fixed_plain _ (List.contains_iff_mem.1 e))
  simp only [satisfies, low, free]
  decide

theorem given_typeid {t : Tok} (up : t.shape = .upper) : satisfies t .typeid = true := by
  simp [satisfies, up]

/-- A given name satisfies no other terminal than its shape's and a fixed word
spelled as it is. -/
theorem given_terminal {t : Tok} (h : t.given = true) {x : Terminal} (sat : satisfies t x = true) :
    (x = .ident ∧ t.shape = .lower) ∨ (x = .typeid ∧ t.shape = .upper) ∨ x = .fixed t.text := by
  cases x with
  | fixed s => exact .inr (.inr (by rw [show t.text = s from eq_of_beq sat]))
  | ident =>
    refine .inl ⟨rfl, ?_⟩
    simp [satisfies] at sat
    exact sat.1
  | typeid => exact .inr (.inl ⟨rfl, eq_of_beq sat⟩)
  | literal =>
    have other : t.text ≠ "unit" := fun e => by
      have head := given_head h
      rw [e] at head
      exact absurd head (by decide +kernel)
    rcases given_shape h with s | s <;> simp [satisfies, literalShape?, s, other] at sat
  | _ => rcases given_shape h with s | s <;> simp [satisfies, s] at sat

end Kernel.ReadTrees
