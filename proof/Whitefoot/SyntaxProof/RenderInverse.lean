module

public import Whitefoot.SyntaxProof.RenderInverseLex
public import Whitefoot.SyntaxProof.RenderInverseLayout
public import Whitefoot.SyntaxProof.RenderInverseChunks

/-!
# The proof that rendering and judgment are inverse

Proves `RenderParseInverse` as an implication from `RenderLexes`,
`LexShaped`, `LexDeterministic`, `SegmentsPartition`, `RecognitionExact` and
`GrammarUnambiguous` (`renderParseInverse_of`). A record's rendering is its
items one after another, each with the line ends after it
(`RenderInverseLayout.lean`); no segment start of GRAM-2 falls inside an
item, so every segment of the rendering is a run of whole items
(`RenderInverseChunks.lean`). A run that is a record of its kind on its own
forms its tokens again by `RenderLexes`; a run of a graph record's package
rows or entry rows alone is one end of such a run, and the split of raw
formation at an LF (`RenderInverseLex.lean`) leaves its own tokens. So every
segment passes, and the whole rendering derives a tree of the same erased
tokens, which is the record's tree by `GrammarUnambiguous`. The rendering
reads no token range, so two canonical records of one erased tree are one
byte sequence (`RenderInverseTree.lean`).
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

@[expose] public section


namespace Kernel

namespace RenderInv

/-! ## Runs of items -/

/-- The items from the `a`th to the one before the `b`th. -/
def itemsIn (ns : List Tree) (a b : Nat) : List Tree := (ns.drop a).take (b - a)

/-- The bytes of the chunks of the items from the `a`th to the one before the
`b`th. -/
def bytesIn (ns : List Tree) (a b : Nat) : Bytes := (((chunks ns).drop a).take (b - a)).flatten

theorem mem_itemsIn {ns : List Tree} {a b : Nat} {n : Tree} (h : n ∈ itemsIn ns a b) : n ∈ ns :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem itemsIn_split (ns : List Tree) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    itemsIn ns a c = itemsIn ns a b ++ itemsIn ns b c :=
  mid_split ns a b c h1 h2

theorem bytesIn_split (ns : List Tree) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    bytesIn ns a c = bytesIn ns a b ++ bytesIn ns b c := by
  unfold bytesIn
  rw [mid_split (chunks ns) a b c h1 h2, List.flatten_append]

theorem itemsIn_all (ns : List Tree) : itemsIn ns 0 ns.length = ns := by
  unfold itemsIn
  simp

theorem tokensList_single (n : Tree) : Tree.tokensList [n] = n.tokens := by
  rw [tokensList_cons, tokensList_nil, List.append_nil]

theorem mem_tokensList : ∀ {ns : List Tree} {n : Tree} {u : Tok}, n ∈ ns → u ∈ n.tokens → u ∈ Tree.tokensList ns
  | [], _, _, hn, _ => by simp at hn
  | m :: ms, n, u, hn, hu => by
    rw [tokensList_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact List.mem_append_left _ hu
    · exact List.mem_append_right _ (mem_tokensList hn hu)

/-- The tokens of a run of items lie in the record's tokens, between two
other lists. -/
theorem tokensList_itemsIn (ns : List Tree) (a b : Nat) :
    ∃ pre post, Tree.tokensList ns = pre ++ Tree.tokensList (itemsIn ns a b) ++ post := by
  refine ⟨Tree.tokensList (ns.take a), Tree.tokensList ((ns.drop a).drop (b - a)), ?_⟩
  have e : ns = ns.take a ++ ((ns.drop a).take (b - a) ++ (ns.drop a).drop (b - a)) := by
    simp only [List.take_append_drop]
  conv => lhs; rw [e]
  unfold itemsIn
  rw [Tree.tokensList_append, Tree.tokensList_append, List.append_assoc]

/-- The bytes of a run of items: the bodies of their items with the line
ends between them, then one LF or an empty line. -/
theorem bytesIn_eq (ns : List Tree) {a b : Nat} (hab : a < b) (hb : b ≤ ns.length) :
    ∃ g, (g = [10] ∨ g = [10, 10]) ∧ bytesIn ns a b = bodyB (itemsIn ns a b) ++ g := by
  unfold bytesIn itemsIn
  rw [chunks_drop]
  exact chunks_take (ns.drop a) (b - a) (by omega) (by rw [List.length_drop]; omega)

theorem bytesIn_endsLF (ns : List Tree) (a b : Nat) (hb : b ≤ ns.length) : EndsLF (bytesIn ns a b) := by
  by_cases hab : a < b
  · obtain ⟨g, hg, e⟩ := bytesIn_eq ns hab hb
    rw [e]
    rcases hg with rfl | rfl
    · exact endsLF_append_ten _
    · exact .inr ⟨bodyB (itemsIn ns a b) ++ [10], by simp⟩
  · have h0 : b - a = 0 := by omega
    refine .inl ?_
    unfold bytesIn
    rw [h0, List.take_zero, List.flatten_nil]

/-! ## The field steps of a run of tokens -/

theorem modeStepFree_cons3 (x y z : Tok) (r : List Tok) :
    modeStepFree (x :: y :: z :: r) =
      (!(x.shape == .lower && y.text == "." && modeWords.contains z.text) && modeStepFree (y :: z :: r)) := by
  first | rfl | simp [modeStepFree]

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem and_both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

theorem modeStepFree_tail : ∀ (x : Tok) (l : List Tok), modeStepFree (x :: l) = true → modeStepFree l = true
  | _, [], _ => by first | rfl | (unfold modeStepFree; rfl) | simp [modeStepFree]
  | _, [_], _ => by first | rfl | (unfold modeStepFree; rfl) | simp [modeStepFree]
  | x, y :: z :: r, h => by
    rw [modeStepFree_cons3] at h
    exact and_right h

theorem modeStepFree_drop : ∀ (pre l : List Tok), modeStepFree (pre ++ l) = true → modeStepFree l = true
  | [], _, h => h
  | x :: pre, l, h => modeStepFree_drop pre l (modeStepFree_tail x (pre ++ l) h)

theorem modeStepFree_take : ∀ (l post : List Tok), modeStepFree (l ++ post) = true → modeStepFree l = true
  | [], _, _ => by first | rfl | (unfold modeStepFree; rfl) | simp [modeStepFree]
  | [_], _, _ => by first | rfl | (unfold modeStepFree; rfl) | simp [modeStepFree]
  | [_, _], _, _ => by first | rfl | (unfold modeStepFree; rfl) | simp [modeStepFree]
  | x :: y :: z :: r, post, h => by
    have h' : modeStepFree (x :: y :: z :: (r ++ post)) = true := h
    rw [modeStepFree_cons3] at h'
    rw [modeStepFree_cons3]
    exact and_both (and_left h') (modeStepFree_take (y :: z :: r) post (and_right h'))

theorem modeStepFree_mid {pre mid post : List Tok} (h : modeStepFree (pre ++ mid ++ post) = true) :
    modeStepFree mid = true :=
  modeStepFree_take mid post (modeStepFree_drop pre (mid ++ post) (by rw [← List.append_assoc]; exact h))

/-- The tokens of a run of a record's items are shaped and name no field by
a mode word when the record's are and do. -/
theorem run_facts {ns : List Tree} (hs : ∀ x ∈ Tree.tokensList ns, x.shaped = true)
    (hm : modeStepFree (Tree.tokensList ns) = true) (a b : Nat) :
    (∀ x ∈ Tree.tokensList (itemsIn ns a b), x.shaped = true) ∧
      modeStepFree (Tree.tokensList (itemsIn ns a b)) = true := by
  obtain ⟨pre, post, e⟩ := tokensList_itemsIn ns a b
  rw [e] at hs hm
  exact ⟨fun x hx => hs x (List.mem_append_left _ (List.mem_append_right _ hx)), modeStepFree_mid hm⟩

/-! ## The formation of a run of items -/

/-- Two formations of one byte sequence give one token list up to ranges. -/
theorem form_same (hDet : LexDeterministic) {p q : Nat} {bs : Bytes} {X Y : List Tok}
    (hx : formSegment p bs = .ok X) (hy : formSegment q bs = .ok Y) : Same X Y := by
  have e1 := (hDet p bs).1
  have e2 := (hDet q bs).1
  rw [hx] at e1
  rw [hy] at e2
  cases h0 : formSegment 0 bs with
  | error e =>
    rw [h0] at e1
    first | cases e1 | simp [Except.toOption] at e1
  | ok Z =>
    rw [h0] at e1 e2
    have h1 : X = Z.map (shiftTok p) := Option.some.inj e1
    have h2 : Y = Z.map (shiftTok q) := Option.some.inj e2
    rw [h1, h2]
    exact same_trans (same_shift p Z) (same_symm (same_shift q Z))

/-- Bytes that form at one offset form at every other. -/
theorem form_move (hDet : LexDeterministic) {p q : Nat} {bs : Bytes} {X : List Tok}
    (hx : formSegment p bs = .ok X) : ∃ Y, formSegment q bs = .ok Y ∧ Same Y X := by
  have e1 := (hDet p bs).1
  have e2 := (hDet q bs).1
  rw [hx] at e1
  cases h0 : formSegment 0 bs with
  | error e =>
    rw [h0] at e1
    first | cases e1 | simp [Except.toOption] at e1
  | ok Z =>
    rw [h0] at e2
    cases hq : formSegment q bs with
    | error e =>
      rw [hq] at e2
      first | cases e2 | simp [Except.toOption] at e2
    | ok Y => exact ⟨Y, rfl, form_same hDet hq hx⟩

/-- A run of items that is a record of its kind on its own forms its tokens
again from its bytes. -/
theorem form_run (hRL : RenderLexes) {kind : RecordKind} {ns : List Tree} (hl : ∀ n ∈ ns, Leads [n])
    (hs : ∀ x ∈ Tree.tokensList ns, x.shaped = true) (hm : modeStepFree (Tree.tokensList ns) = true)
    {a b : Nat} (hab : a < b) (hb : b ≤ ns.length)
    (hv : Shapes (.ref kind.start) [.node kind.start (itemsIn ns a b)]) :
    ∃ T, formSegment 0 (bytesIn ns a b) = .ok T ∧ Same T (Tree.tokensList (itemsIn ns a b)) := by
  obtain ⟨hs', hm'⟩ := run_facts hs hm a b
  obtain ⟨T, hf, hT⟩ := hRL kind (.node kind.start (itemsIn ns a b)) hv
    (by rw [tokens_node]; exact hs') (by rw [tokens_node]; exact hm')
  rw [tokens_node] at hT
  rw [rendering_bytes kind.start (itemsIn ns a b) (fun n hn => hl n (mem_itemsIn hn))] at hf
  refine ⟨T, ?_, hT⟩
  obtain ⟨g, hg, e⟩ := bytesIn_eq ns hab hb
  rw [e]
  rcases hg with rfl | rfl
  · exact hf
  · have h2 := formSegment_lf_tail (endsLF_append_ten _) hf
    rw [List.append_assoc] at h2
    exact h2

/-- A run that begins a longer run whose other part forms its tokens forms
its own. -/
theorem form_right (hDet : LexDeterministic) {ns : List Tree} {a b d : Nat} (h1 : a ≤ b) (h2 : b ≤ d)
    (hd : d ≤ ns.length) {T Z : List Tok}
    (hT : formSegment 0 (bytesIn ns a d) = .ok T) (hTs : Same T (Tree.tokensList (itemsIn ns a d)))
    (hZ : formSegment 0 (bytesIn ns b d) = .ok Z) (hZs : Same Z (Tree.tokensList (itemsIn ns b d))) :
    ∃ Y, formSegment 0 (bytesIn ns a b) = .ok Y ∧ Same Y (Tree.tokensList (itemsIn ns a b)) := by
  rw [bytesIn_split ns h1 h2] at hT
  obtain ⟨y, z, hy, hz, rfl⟩ := formSegment_split (bytesIn_endsLF ns a b (by omega)) hT
  rw [itemsIn_split ns h1 h2, Tree.tokensList_append] at hTs
  exact ⟨y, hy, same_cancel_right hTs (same_trans (form_same hDet hz hZ) hZs)⟩

/-- A run that ends a longer run whose other part forms its tokens forms its
own. -/
theorem form_left {ns : List Tree} {c a b : Nat} (h1 : c ≤ a) (h2 : a ≤ b) (hb : b ≤ ns.length)
    {T X : List Tok}
    (hT : formSegment 0 (bytesIn ns c b) = .ok T) (hTs : Same T (Tree.tokensList (itemsIn ns c b)))
    (hX : formSegment 0 (bytesIn ns c a) = .ok X) (hXs : Same X (Tree.tokensList (itemsIn ns c a))) :
    ∃ Y, formSegment (bytesIn ns c a).length (bytesIn ns a b) = .ok Y ∧
      Same Y (Tree.tokensList (itemsIn ns a b)) := by
  rw [bytesIn_split ns h1 h2] at hT
  obtain ⟨x, y, hx, hy, rfl⟩ := formSegment_split (bytesIn_endsLF ns c a (by omega)) hT
  rw [hX] at hx
  cases hx
  rw [itemsIn_split ns h1 h2, Tree.tokensList_append] at hTs
  rw [Nat.zero_add] at hy
  exact ⟨y, hy, same_cancel_left hTs hXs⟩

/-! ## The productions of a record -/

theorem source_inv {t : Tree} (h : Shapes (.ref "program") [t]) :
    ∃ ns, t = .node "program" ns ∧ ∀ n ∈ ns, Shapes (.ref "item") [n] := by
  obtain ⟨p, kids, hp, e, hk⟩ := shapes_ref_inv h
  obtain ⟨p', hp', hr⟩ := prod_program
  have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
  subst hpp
  rw [hr] at hk
  exact ⟨kids, (List.cons.inj e).1, star_ref_each' hk⟩

theorem source_valid {L : List Tree} (h : ∀ n ∈ L, Shapes (.ref "item") [n]) :
    Shapes (.ref "program") [.node "program" L] := by
  obtain ⟨p, hp, hr⟩ := prod_program
  exact .ref hp (by rw [hr]; exact each_star_ref L h)

theorem graph_inv {t : Tree} (h : Shapes (.ref "graph_file") [t]) :
    ∃ P M E, t = .node "graph_file" (P ++ (M ++ E)) ∧ (∀ n ∈ P, Shapes (.ref "package_decl") [n]) ∧
      (∀ n ∈ M, Shapes (.ref "module_row") [n]) ∧ M ≠ [] ∧ (∀ n ∈ E, Shapes (.ref "entry_decl") [n]) := by
  obtain ⟨p, kids, hp, e, hk⟩ := shapes_ref_inv h
  obtain ⟨p', hp', hr⟩ := prod_graph_file
  have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
  subst hpp
  rw [hr] at hk
  obtain ⟨A, B, rfl, hA, hB⟩ := shapes_seq_cons_inv hk
  obtain ⟨C, D, rfl, hC, hD⟩ := shapes_seq_cons_inv hB
  obtain ⟨E, F, rfl, hE, hF⟩ := shapes_seq_cons_inv hD
  have hF0 := shapes_seq_nil_inv hF
  subst hF0
  obtain ⟨C1, C2, rfl, hC1, hC2⟩ := shapes_plus_inv hC
  obtain ⟨q, kq, _, hC1e, _⟩ := shapes_ref_inv hC1
  subst hC1e
  refine ⟨A, .node "module_row" kq :: C2, E, ?_, star_ref_each' hA, ?_, List.cons_ne_nil _ _, star_ref_each' hE⟩
  · rw [(List.cons.inj e).1]
    simp
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact hC1
    · exact star_ref_each' hC2 n hn

theorem graph_valid {P M E : List Tree} (hP : ∀ n ∈ P, Shapes (.ref "package_decl") [n])
    (hM : ∀ n ∈ M, Shapes (.ref "module_row") [n]) (hne : M ≠ [])
    (hE : ∀ n ∈ E, Shapes (.ref "entry_decl") [n]) :
    Shapes (.ref "graph_file") [.node "graph_file" (P ++ (M ++ E))] := by
  obtain ⟨p, hp, hr⟩ := prod_graph_file
  refine .ref hp ?_
  rw [hr]
  cases M with
  | nil => exact absurd rfl hne
  | cons m Mr =>
    have h1 : Shapes (.plus (.ref "module_row")) ([m] ++ Mr) :=
      .plus (hM m (by simp)) (each_star_ref Mr (fun x hx => hM x (List.mem_cons_of_mem _ hx)))
    have h2 : Shapes (.seq [.star (.ref "entry_decl")]) (E ++ []) := .seqCons (each_star_ref E hE) .seqNil
    have h4 := Shapes.seqCons (each_star_ref P hP) (Shapes.seqCons h1 h2)
    rw [List.append_nil, List.singleton_append] at h4
    exact h4

theorem drop_app {α : Type} (l₁ l₂ : List α) (n : Nat) :
    (l₁ ++ l₂).drop n = l₁.drop n ++ l₂.drop (n - l₁.length) := by
  induction l₁ generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.cons_append, List.drop_succ_cons, List.drop_succ_cons, ih n, List.length_cons,
        show n + 1 - (l.length + 1) = n - l.length by omega]

theorem run_parts {α : Type} (X Y : List α) (a k : Nat) :
    ((X ++ Y).drop a).take k = (X.drop a).take k ++ (Y.drop (a - X.length)).take (k - (X.length - a)) := by
  rw [drop_app, take_app, List.length_drop]

/-- A run of a graph record's rows that holds a module row is a graph record
on its own. -/
theorem graph_run_valid {P M E : List Tree} (hP : ∀ n ∈ P, Shapes (.ref "package_decl") [n])
    (hM : ∀ n ∈ M, Shapes (.ref "module_row") [n]) (hE : ∀ n ∈ E, Shapes (.ref "entry_decl") [n])
    (hMl : 1 ≤ M.length) {a b : Nat} (hab : a < b) (ha : a < P.length + M.length) (hb : P.length < b) :
    Shapes (.ref "graph_file") [.node "graph_file" (itemsIn (P ++ (M ++ E)) a b)] := by
  unfold itemsIn
  rw [run_parts P (M ++ E), run_parts M E]
  apply graph_valid
  · intro n hn
    exact hP n (List.mem_of_mem_drop (List.mem_of_mem_take hn))
  · intro n hn
    exact hM n (List.mem_of_mem_drop (List.mem_of_mem_take hn))
  · intro h0
    have hlen := congrArg List.length h0
    rw [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  · intro n hn
    exact hE n (List.mem_of_mem_drop (List.mem_of_mem_take hn))

/-- The rows of a graph segment's derivation: package, module and entry rows
in any order. -/
theorem derives_rows : ∀ {L : List Tree},
    (∀ n ∈ L, Shapes (.ref "package_decl") [n] ∨ Shapes (.ref "module_row") [n] ∨
      Shapes (.ref "entry_decl") [n]) →
    Derives (.star (.alt [.ref "package_decl", .ref "module_row", .ref "entry_decl"])) (Tree.tokensList L)
  | [], _ => by
    rw [tokensList_nil]
    exact .starNil
  | n :: L, h => by
    have hn : Derives (.alt [.ref "package_decl", .ref "module_row", .ref "entry_decl"]) n.tokens := by
      rcases h n (by simp) with h1 | h1 | h1
      · exact .alt (by simp) (derives_iff_shapes.mpr ⟨[n], h1, tokensList_single n⟩)
      · exact .alt (by simp) (derives_iff_shapes.mpr ⟨[n], h1, tokensList_single n⟩)
      · exact .alt (by simp) (derives_iff_shapes.mpr ⟨[n], h1, tokensList_single n⟩)
    rw [tokensList_cons]
    exact .starCons hn (derives_rows (fun m hm => h m (List.mem_cons_of_mem _ hm)))

/-! ## What the proof reads of a record's items -/

/-- What the proof reads of a record's items: each leads with a leaf, every
run of them forms its tokens again, and a segment's start production derives
every run of them. -/
structure Runs (kind : RecordKind) (ns : List Tree) : Prop where
  lead : ∀ n ∈ ns, Leads [n]
  forms : ∀ a b, a < b → b ≤ ns.length →
    ∃ T, formSegment 0 (bytesIn ns a b) = .ok T ∧ Same T (Tree.tokensList (itemsIn ns a b))
  derives : ∀ a b, Derives (.ref kind.segmentStart) (Tree.tokensList (itemsIn ns a b))

theorem source_runs (hRL : RenderLexes) {ns : List Tree} (hi : ∀ n ∈ ns, Shapes (.ref "item") [n])
    (hs : ∀ x ∈ Tree.tokensList ns, x.shaped = true) (hm : modeStepFree (Tree.tokensList ns) = true) :
    Runs .source ns := by
  have hl : ∀ n ∈ ns, Leads [n] := fun n hn => leads_of_ref (hi n hn) leads_item_data
  have hv : ∀ a b, Shapes (.ref "program") [.node "program" (itemsIn ns a b)] :=
    fun a b => source_valid (fun n hn => hi n (mem_itemsIn hn))
  refine ⟨hl, fun a b hab hb => form_run hRL (kind := .source) hl hs hm hab hb (hv a b), fun a b => ?_⟩
  exact derives_iff_shapes.mpr ⟨[.node "program" (itemsIn ns a b)], hv a b,
    by rw [tokensList_single, tokens_node]⟩

theorem graph_runs (hRL : RenderLexes) (hDet : LexDeterministic) {P M E : List Tree}
    (hP : ∀ n ∈ P, Shapes (.ref "package_decl") [n]) (hM : ∀ n ∈ M, Shapes (.ref "module_row") [n])
    (hne : M ≠ []) (hE : ∀ n ∈ E, Shapes (.ref "entry_decl") [n])
    (hs : ∀ x ∈ Tree.tokensList (P ++ (M ++ E)), x.shaped = true)
    (hm : modeStepFree (Tree.tokensList (P ++ (M ++ E))) = true) :
    Runs .graph (P ++ (M ++ E)) := by
  have hrow : ∀ n ∈ P ++ (M ++ E), Shapes (.ref "package_decl") [n] ∨ Shapes (.ref "module_row") [n] ∨
      Shapes (.ref "entry_decl") [n] := by
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact .inl (hP n hn)
    rcases List.mem_append.mp hn with hn | hn
    · exact .inr (.inl (hM n hn))
    · exact .inr (.inr (hE n hn))
  have hl : ∀ n ∈ P ++ (M ++ E), Leads [n] := by
    intro n hn
    rcases hrow n hn with h | h | h
    · exact leads_of_ref h leads_package_data
    · exact leads_of_ref h leads_module_data
    · exact leads_of_ref h leads_entry_data
  have hMl : 1 ≤ M.length := by
    cases M with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlen : (P ++ (M ++ E)).length = P.length + M.length + E.length := by
    simp only [List.length_append]
    omega
  have hf : ∀ a b, a < b → b ≤ (P ++ (M ++ E)).length → a < P.length + M.length → P.length < b →
      ∃ T, formSegment 0 (bytesIn (P ++ (M ++ E)) a b) = .ok T ∧
        Same T (Tree.tokensList (itemsIn (P ++ (M ++ E)) a b)) :=
    fun a b hab hb ha hb' => form_run hRL (kind := .graph) hl hs hm hab hb (graph_run_valid hP hM hE hMl hab ha hb')
  refine ⟨hl, fun a b hab hb => ?_, fun a b => ?_⟩
  · by_cases hA : a < P.length + M.length ∧ P.length < b
    · exact hf a b hab hb hA.1 hA.2
    · by_cases hB : b ≤ P.length
      · -- package rows alone: the run up to the first module row
        obtain ⟨T, hT, hTs⟩ := hf a (P.length + 1) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨Z, hZ, hZs⟩ := hf b (P.length + 1) (by omega) (by omega) (by omega) (by omega)
        exact form_right hDet (Nat.le_of_lt hab) (by omega) (by omega) hT hTs hZ hZs
      · -- entry rows alone: the run from the last module row
        have ha : P.length + M.length ≤ a := by omega
        obtain ⟨T, hT, hTs⟩ := hf (P.length + M.length - 1) b (by omega) hb (by omega) (by omega)
        obtain ⟨X, hX, hXs⟩ := hf (P.length + M.length - 1) a (by omega) (by omega) (by omega) (by omega)
        obtain ⟨Y, hY, hYs⟩ := form_left (by omega) (Nat.le_of_lt hab) hb hT hTs hX hXs
        obtain ⟨Y', hY', hY's⟩ := form_move hDet (q := 0) hY
        exact ⟨Y', hY', same_trans hY's hYs⟩
  · obtain ⟨p, hp, hr⟩ := prod_graph_segment
    refine .ref hp ?_
    rw [hr]
    exact derives_rows (fun n hn => hrow n (mem_itemsIn hn))

/-! ## The segments of a rendering -/

theorem itemQuiet_ne {bs : Bytes} (h : ItemQuiet bs) : bs ≠ [] := by
  obtain ⟨c, w, rfl, -, -⟩ := h
  exact List.cons_ne_nil _ _

theorem chunk_quiet {i g : Bytes} (h : ItemQuiet i) (hg : g = [10] ∨ g = [10, 10]) : ItemQuiet (i ++ g) := by
  obtain ⟨c, w, rfl, hc, hw⟩ := h
  refine ⟨c, w ++ g, rfl, hc, ?_⟩
  rw [quietAfter_append]
  refine ⟨hw, ?_⟩
  rcases hg with rfl | rfl
  · exact ⟨fun _ => rfl, trivial⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, trivial⟩

/-- Each bound of a segment of a rendering is the start of a chunk or its
end. -/
theorem bound_index (kind : RecordKind) {cs : List Bytes} (hq : ∀ c ∈ cs, ItemQuiet c) {x : Nat}
    (h : x = 0 ∨ x ∈ startsFrom kind [] 0 true cs.flatten ∨ x = cs.flatten.length) :
    ∃ a, a ≤ cs.length ∧ x = offAt cs a := by
  rcases h with rfl | h | rfl
  · exact ⟨0, Nat.zero_le _, (offAt_zero cs).symm⟩
  · rcases startsFrom_chunks kind cs [] 0 true hq x h with h | ⟨j, hj, rfl⟩
    · cases h
    · exact ⟨j, Nat.le_of_lt hj, Nat.zero_add _⟩
  · exact ⟨cs.length, Nat.le_refl _, (offAt_length cs).symm⟩

/-- The segments of a rendering that tile it from the start of the `a`th
chunk: each passes, and their tokens are those of the items from the `a`th
on. -/
theorem chain_pass (hDet : LexDeterministic) (hRec : RecognitionExact) {kind : RecordKind} {ns : List Tree}
    (hr : Runs kind ns) (hpass : ∀ x ∈ Tree.tokensList ns, x.shaped = true ∧ Passes x)
    (hq : ∀ c ∈ chunks ns, ItemQuiet c) (f : Nat × Nat → List SyntaxFailure × List Tok)
    (hf : ∀ s e, f (s, e) = judgeSegment kind s ((((chunks ns).flatten).drop s).take (e - s))) :
    ∀ (L : List (Nat × Nat)) (a : Nat), a ≤ ns.length →
      Chain (offAt (chunks ns) a) L (offAt (chunks ns) ns.length) →
      (∀ p ∈ L, (∃ b, b ≤ ns.length ∧ p.2 = offAt (chunks ns) b) ∧ p.1 < p.2) →
      (∀ r ∈ L.map f, r.1 = []) ∧ Same ((L.map f).flatMap (·.2)) (Tree.tokensList (itemsIn ns a ns.length))
  | [], a, ha, hc, _ => by
    have hcne : ∀ c ∈ chunks ns, c ≠ [] := fun c hc' => itemQuiet_ne (hq c hc')
    have e : a = ns.length :=
      offAt_inj (chunks ns) hcne a ns.length (by rw [chunks_length]; exact ha)
        (Nat.le_of_eq (chunks_length ns).symm) hc
    subst e
    refine ⟨fun r hr' => by simp at hr', ?_⟩
    have h0 : itemsIn ns ns.length ns.length = [] := by
      unfold itemsIn
      rw [Nat.sub_self, List.take_zero]
    rw [h0, tokensList_nil]
    unfold Same
    rfl
  | (s, e) :: rest, a, ha, hc, hb => by
    obtain ⟨hs, hc'⟩ := hc
    obtain ⟨⟨b, hbl, he⟩, hse⟩ := hb (s, e) (List.mem_cons_self ..)
    dsimp only at hs he hse hc'
    subst hs
    subst he
    have hab : a < b := by
      rcases Nat.lt_or_ge a b with h | h
      · exact h
      · have := offAt_mono (chunks ns) b a h
        omega
    have hslice : (((chunks ns).flatten).drop (offAt (chunks ns) a)).take
        (offAt (chunks ns) b - offAt (chunks ns) a) = bytesIn ns a b :=
      slice_eq (chunks ns) a b (Nat.le_of_lt hab)
    obtain ⟨T, hT, hTs⟩ := hr.forms a b hab hbl
    obtain ⟨Y, hY, hYs⟩ := form_move hDet (q := offAt (chunks ns) a) hT
    have hYs' : Same Y (Tree.tokensList (itemsIn ns a b)) := same_trans hYs hTs
    have hYp : ∀ x ∈ Y, x.shaped = true ∧ Passes x := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := same_mem hYs' hx
      obtain ⟨pre, post, ep⟩ := tokensList_itemsIn ns a b
      exact passes_of_erase hxu
        (hpass u (by rw [ep]; exact List.mem_append_left _ (List.mem_append_right _ hu)))
    obtain ⟨n, hn⟩ := (hRec kind.segmentStart Y).2 (segmentStart_mem kind) (fun x hx => (hYp x hx).1)
      (derives_of_same (hr.derives a b) hYs')
    have hj : judgeSegment kind (offAt (chunks ns) a) (bytesIn ns a b) = ([], Y) :=
      judgeSegment_good hY (fun x hx => (hYp x hx).2) hn
    obtain ⟨ih1, ih2⟩ := chain_pass hDet hRec hr hpass hq f hf rest b hbl hc'
      (fun p hp => hb p (List.mem_cons_of_mem _ hp))
    have e1 : List.map f ((offAt (chunks ns) a, offAt (chunks ns) b) :: rest) = ([], Y) :: rest.map f := by
      rw [List.map_cons, hf, hslice, hj]
    rw [e1]
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · rfl
      · exact ih1 r hr'
    · rw [List.flatMap_cons, itemsIn_split ns (Nat.le_of_lt hab) hbl, Tree.tokensList_append]
      exact same_append hYs' ih2

/-- Every segment of the rendering of a record's items passes, and their
tokens are the items' tokens. -/
theorem segments_pass (hDet : LexDeterministic) (hPart : SegmentsPartition) (hRec : RecognitionExact)
    {kind : RecordKind} {ns : List Tree} (hr : Runs kind ns) (hne : ns ≠ [])
    (hpass : ∀ x ∈ Tree.tokensList ns, x.shaped = true ∧ Passes x) :
    (∀ r ∈ segJudged kind (chunks ns).flatten, r.1 = []) ∧
      Same ((segJudged kind (chunks ns).flatten).flatMap (·.2)) (Tree.tokensList ns) := by
  have hT : ∀ n ∈ ns, ∀ u ∈ n.tokens, TextOK u.text := by
    intro n hn u hu
    have hs := (hpass u (mem_tokensList hn hu)).1
    exact ⟨shaped_ne_nil hs, shaped_noLF hs⟩
  have hq : ∀ c ∈ chunks ns, ItemQuiet c := by
    intro c hc
    obtain ⟨n, hn, g, hg, rfl⟩ := chunks_mem ns c hc
    exact chunk_quiet (itemBytes_quiet (hr.lead n hn) (hT n hn)) hg
  have hRne : (chunks ns).flatten ≠ [] := by
    rw [chunks_flatten ns hne]
    simp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hPart kind (chunks ns).flatten
  have hchain := chain_of _ 0 _ h1 h2 h3 h4
  have hlen : (chunks ns).flatten.length = offAt (chunks ns) ns.length := by
    rw [← offAt_length, chunks_length]
  have hchain' : Chain (offAt (chunks ns) 0) (segments kind (chunks ns).flatten) (offAt (chunks ns) ns.length) := by
    rw [offAt_zero, ← hlen]
    exact hchain
  have hb : ∀ p ∈ segments kind (chunks ns).flatten,
      (∃ b, b ≤ ns.length ∧ p.2 = offAt (chunks ns) b) ∧ p.1 < p.2 := by
    intro ⟨s, e⟩ hp
    obtain ⟨-, he⟩ := segments_bounds kind _ hRne s e hp
    obtain ⟨b, hbl, hbe⟩ := bound_index kind hq he
    exact ⟨⟨b, by rw [← chunks_length ns]; exact hbl, hbe⟩, h5 hRne (s, e) hp⟩
  have key := chain_pass hDet hRec hr hpass hq
    (fun (s, e) => judgeSegment kind s ((((chunks ns).flatten).drop s).take (e - s))) (fun _ _ => rfl)
    (segments kind (chunks ns).flatten) 0 (Nat.zero_le _) hchain' hb
  rw [itemsIn_all] at key
  exact key

/-- The one segment of a record with no item passes and gives no token. -/
theorem empty_pass (hRec : RecognitionExact) (kind : RecordKind) (hd : Derives (.ref kind.segmentStart) []) :
    (∀ r ∈ segJudged kind [10], r.1 = []) ∧ (segJudged kind [10]).flatMap (·.2) = [] := by
  obtain ⟨n, hn⟩ := (hRec kind.segmentStart []).2 (segmentStart_mem kind) (fun x hx => by cases hx) hd
  have hj : judgeSegment kind 0 [10] = ([], []) :=
    judgeSegment_good (formSegment_ten 0) (fun x hx => by cases hx) hn
  have e : segJudged kind [10] = [judgeSegment kind 0 [10]] := by
    unfold segJudged
    rw [segments_lf]
    first | rfl | simp
  rw [e, hj]
  refine ⟨fun r hr => ?_, rfl⟩
  rw [List.mem_singleton.mp hr]

/-- A record whose segments all pass and whose tokens its start production
derives is derived. -/
theorem judgeRecord_of {kind : RecordKind} {bs : Bytes} {n : Tree}
    (h : ∀ r ∈ segJudged kind bs, r.1 = []) (hd : derive kind.start ((segJudged kind bs).flatMap (·.2)) = .ok n) :
    judgeRecord kind bs = .derived n ((segJudged kind bs).flatMap (·.2)) := by
  have hf : (((segJudged kind bs).map (·.1)).filter fun fs => !fs.isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro fs hfs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfs
    simp [h r hr]
  unfold judgeRecord
  rw [segmentFailures_eq]
  first
    | (simp only [hf, hd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; done)
    | simp [hf, hd]

/-! ## The statement -/

/-- FORM-1 and FORM-2: the rendering of a derived record that names no field
by a mode word derives the record's tree again, up to token ranges, and two
canonical records of one tree are one byte sequence; from the joints of the
lexer, the segments, the recognizer and the grammar. -/
theorem renderParseInverse_of (hRL : RenderLexes) (hShaped : LexShaped) (hDet : LexDeterministic)
    (hPart : SegmentsPartition) (hRec : RecognitionExact) (hUnamb : GrammarUnambiguous) :
    RenderParseInverse := by
  intro kind bs t toks h
  refine ⟨fun hmode => ?_, fun bs' t' toks' _ he hc hc' => canonical_unique t t' bs bs' he hc hc'⟩
  obtain ⟨hall, hflat, hder⟩ := judgeRecord_derived h
  have hpass : ∀ x ∈ toks, x.shaped = true ∧ Passes x := by
    rw [← hflat]
    exact judged_tokens hShaped hall
  obtain ⟨hsh, htt⟩ := (hRec kind.start toks).1 (start_isSome kind) t hder
  have hkind : ∃ ns, t = .node kind.start ns ∧ Runs kind ns := by
    have hs : ∀ x ∈ t.tokens, x.shaped = true := fun x hx => (hpass x (by rw [← htt]; exact hx)).1
    have hm : modeStepFree t.tokens = true := by
      rw [htt]
      exact hmode
    cases kind with
    | source =>
      obtain ⟨ns, rfl, hi⟩ := source_inv hsh
      rw [tokens_node] at hs hm
      exact ⟨ns, rfl, source_runs hRL hi hs hm⟩
    | graph =>
      obtain ⟨P, M, E, rfl, hP, hM, hne, hE⟩ := graph_inv hsh
      rw [tokens_node] at hs hm
      exact ⟨_, rfl, graph_runs hRL hDet hP hM hne hE hs hm⟩
  obtain ⟨ns, rfl, hr⟩ := hkind
  have hpass' : ∀ x ∈ Tree.tokensList ns, x.shaped = true ∧ Passes x :=
    fun x hx => hpass x (by rw [← htt, tokens_node]; exact hx)
  have hseg : (∀ r ∈ segJudged kind (bytesOf (rendering (.node kind.start ns))), r.1 = []) ∧
      Same ((segJudged kind (bytesOf (rendering (.node kind.start ns)))).flatMap (·.2)) (Tree.tokensList ns) := by
    rw [rendering_bytes kind.start ns hr.lead]
    by_cases hne : ns = []
    · subst hne
      have hd := hr.derives 0 0
      have hi0 : itemsIn [] 0 0 = [] := by
        unfold itemsIn
        simp
      rw [hi0, tokensList_nil] at hd
      have hb0 : bodyB ([] : List Tree) ++ [10] = [10] := by simp [bodyB]
      rw [hb0, tokensList_nil]
      obtain ⟨h1, h2⟩ := empty_pass hRec kind hd
      refine ⟨h1, ?_⟩
      unfold Same
      rw [h2]
    · rw [← chunks_flatten ns hne]
      exact segments_pass hDet hPart hRec hr hne hpass'
  obtain ⟨hall', hsame⟩ := hseg
  have hsh' : ∀ x ∈ (segJudged kind (bytesOf (rendering (.node kind.start ns)))).flatMap (·.2),
      x.shaped = true := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := same_mem hsame hx
    exact (passes_of_erase hxu (hpass' u hu)).1
  have hder' : Derives (.ref kind.start)
      ((segJudged kind (bytesOf (rendering (.node kind.start ns)))).flatMap (·.2)) := by
    have h0 : Derives (.ref kind.start) (Tree.tokensList ns) :=
      derives_iff_shapes.mpr ⟨[.node kind.start ns], hsh, by rw [tokensList_single, tokens_node]⟩
    exact derives_of_same h0 hsame
  obtain ⟨n, hn⟩ := (hRec kind.start _).2 (start_mem kind) hsh' hder'
  obtain ⟨hshn, hnt⟩ := (hRec kind.start _).1 (start_isSome kind) n hn
  refine ⟨n, _, judgeRecord_of hall' hn, ?_⟩
  apply hUnamb kind.start
  · have h1 := shapes_erase hshn
    rw [eraseList_single] at h1
    exact h1
  · have h1 := shapes_erase hsh
    rw [eraseList_single] at h1
    exact h1
  · intro x hx
    rw [tokens_erase] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [shaped_eraseTok]
    exact hsh' y (by rw [← hnt]; exact hy)
  · rw [tokens_erase, tokens_erase, hnt, tokens_node]
    exact hsame

end RenderInv

end Kernel
