import Whitefoot.SyntaxProof.DeliveryCore
import Whitefoot.SyntaxProof.DeliveryGrammar

/-!
# The statement structure of a derivation

A derivation from `program` over shaped tokens gives every statement, value
form and arm the children `W` states (`shapes_ok`), a binding at most one
value form, and a node that holds no statement inert. Its size is at most
fifteen times its tokens and one (`size_bound`), so the fuel of GIVE-1's
functions, its tokens and one times 128, is more than twice its size.
-/

namespace Kernel

namespace DeliveryProof

open Ebnf

/-! ## Inverting a derivation -/

theorem inv_term {t : Terminal} {ns : List Tree} (h : Shapes (.term t) ns) :
    ∃ tok, ns = [.leaf tok] ∧ satisfies tok t = true := by
  cases h with
  | term hs => exact ⟨_, rfl, hs⟩

theorem inv_ref {q : String} {ns : List Tree} (h : Shapes (.ref q) ns) :
    ∃ p kids, ns = [.node q kids] ∧ production? q = some p ∧ Shapes p.rhs kids := by
  cases h with
  | ref hp hs => exact ⟨_, _, rfl, hp, hs⟩

theorem inv_alt {xs : List Ebnf} {ns : List Tree} (h : Shapes (.alt xs) ns) : ∃ x ∈ xs, Shapes x ns := by
  cases h with
  | alt hx ha => exact ⟨_, hx, ha⟩

theorem inv_opt {x : Ebnf} {ns : List Tree} (h : Shapes (.opt x) ns) : ns = [] ∨ Shapes x ns := by
  cases h with
  | optNone => exact Or.inl rfl
  | optSome ha => exact Or.inr ha

theorem inv_seqApp : ∀ {xs ys : List Ebnf} {ns : List Tree}, Shapes (.seq (xs ++ ys)) ns →
    ∃ a b, ns = a ++ b ∧ Shapes (.seq xs) a ∧ Shapes (.seq ys) b
  | [], _, ns, h => ⟨[], ns, rfl, .seqNil, h⟩
  | x :: xs, ys, _, h => by
    rw [List.cons_append] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := shapes_seq_cons_inv h
    obtain ⟨b1, b2, rfl, hb1, hb2⟩ := inv_seqApp (xs := xs) (ys := ys) hb
    exact ⟨a ++ b1, b2, (List.append_assoc _ _ _).symm, .seqCons ha hb1, hb2⟩

/-- A fixed atom's leaf spells the atom. -/
theorem text_of_fixed {tok : Tok} {s : String} (h : satisfies tok (.fixed s) = true) : tok.text = s := by
  simpa [satisfies] using h

theorem inv_block {post : List Ebnf} {ns : List Tree} (h : Shapes (.seq (blockTail post)) ns) :
    ∃ o S c rest, ns = .leaf o :: (S ++ .leaf c :: rest) ∧ o.text = "{" ∧ c.text = "}" ∧
      Shapes (.star (r "stmt")) S ∧ Shapes (.seq post) rest := by
  unfold blockTail at h
  obtain ⟨a1, b1, rfl, h1, hb1⟩ := shapes_seq_cons_inv h
  obtain ⟨o, rfl, ho⟩ := inv_term h1
  obtain ⟨S, b2, rfl, hS, hb2⟩ := shapes_seq_cons_inv hb1
  obtain ⟨a3, rest, rfl, h3, hrest⟩ := shapes_seq_cons_inv hb2
  obtain ⟨c, rfl, hc⟩ := inv_term h3
  exact ⟨o, S, c, rest, by simp, text_of_fixed ho, text_of_fixed hc, hS, hrest⟩

theorem star_nodes {q : String} {S : List Tree} (h : Shapes (.star (r q)) S) : ∀ n ∈ S, ∃ ks, n = .node q ks := by
  generalize he : Ebnf.star (r q) = e at h
  induction h with
  | starNil => intro n hn; cases hn
  | starCons ha _ _ ihb =>
    cases he
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨_, kids, rfl, _, _⟩ := inv_ref ha
      rw [List.mem_singleton.mp hn]
      exact ⟨kids, rfl⟩
    · exact ihb rfl n hn
  | term => cases he
  | ref => cases he
  | seqNil => cases he
  | seqCons => cases he
  | alt => cases he
  | optNone => cases he
  | optSome => cases he
  | plus => cases he

theorem plus_nodes {q : String} {S : List Tree} (h : Shapes (.plus (r q)) S) : ∀ n ∈ S, ∃ ks, n = .node q ks := by
  obtain ⟨a, b, rfl, ha, hb⟩ := shapes_plus_inv h
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨_, kids, rfl, _, _⟩ := inv_ref ha
    rw [List.mem_singleton.mp hn]
    exact ⟨kids, rfl⟩
  · exact star_nodes hb n hn

/-! ## Tokens of a list -/

theorem mem_tokensList {tok : Tok} : ∀ {ns : List Tree}, tok ∈ Tree.tokensList ns ↔ ∃ n ∈ ns, tok ∈ n.tokens
  | [] => by simp [Tree.tokensList]
  | n :: ns => by
    rw [show Tree.tokensList (n :: ns) = n.tokens ++ Tree.tokensList ns from rfl, List.mem_append,
      mem_tokensList]
    simp

theorem toks_sub {P : Tok → Prop} {a b : List Tree} (hab : ∀ x ∈ a, x ∈ b) (h : ∀ tok ∈ Tree.tokensList b, P tok) :
    ∀ tok ∈ Tree.tokensList a, P tok := by
  intro tok ht
  obtain ⟨n, hn, htn⟩ := mem_tokensList.mp ht
  exact h tok (mem_tokensList.mpr ⟨n, hab n hn, htn⟩)

/-! ## Where a node of a derivation may lie -/

theorem refsL_mem {q : String} {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → q ∈ refsE x → q ∈ refsL xs
  | [], hx, _ => by cases hx
  | y :: ys, hx, hq => by
    rw [show refsL (y :: ys) = refsE y ++ refsL ys from rfl, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hq
    · exact Or.inr (refsL_mem hx hq)

/-- A node of a derivation is of a production its right-hand side refers to. -/
theorem kid_ref {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : ∀ {q ks}, Tree.node q ks ∈ ns → q ∈ refsE x := by
  induction h with
  | term _ => intro q ks hn; cases List.mem_singleton.mp hn
  | ref _ _ _ =>
    intro q ks hn
    cases List.mem_singleton.mp hn
    exact List.mem_singleton.mpr rfl
  | seqNil => intro q ks hn; cases hn
  | @seqCons y ys a b _ _ iha ihb =>
    intro q ks hn
    rw [show refsE (.seq (y :: ys)) = refsE y ++ refsL ys from rfl, List.mem_append]
    rcases List.mem_append.mp hn with hn | hn
    · exact Or.inl (iha hn)
    · exact Or.inr (ihb hn)
  | alt hx _ ih => intro q ks hn; exact refsL_mem hx (ih hn)
  | optNone => intro q ks hn; cases hn
  | optSome _ ih => intro q ks hn; exact ih hn
  | starNil => intro q ks hn; cases hn
  | starCons _ _ iha ihb =>
    intro q ks hn
    rcases List.mem_append.mp hn with hn | hn
    · exact iha hn
    · exact ihb hn
  | plus _ _ iha ihb =>
    intro q ks hn
    rcases List.mem_append.mp hn with hn | hn
    · exact iha hn
    · exact ihb hn

/-! ## Leaves that open a block -/

/-- A shaped token spelled `{` is punctuation. -/
theorem shaped_brace {t : Tok} (h : t.shaped = true) (ht : t.text = "{") : t.shape = .punct := by
  have hb := brace_formed
  unfold Tok.shaped at h
  rw [ht] at h
  revert h hb
  cases formSegment 0 (bytesOf "{") with
  | error e => intro h; simp at h
  | ok l =>
    rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
    · intro h; simp at h
    · intro h hb
      simp only [Bool.and_eq_true, beq_iff_eq] at h hb
      rw [← h.1, hb]
    · intro h; simp at h

/-- A shaped token spelled `{` satisfies only the fixed atom `{`. -/
theorem sat_brace {tok : Tok} {x : Terminal} (hs : satisfies tok x = true) (hsh : tok.shaped = true)
    (ht : tok.text = "{") : x = .fixed "{" := by
  have hp := shaped_brace hsh ht
  cases x
  case fixed s =>
    rw [← text_of_fixed hs, ht]
  all_goals simp [satisfies, literalShape?, hp] at hs

mutual
/-- Whether a right-hand side writes the fixed atom `{`. -/
def opensE : Ebnf → Bool
  | .term (.fixed s) => s == "{"
  | .term _ => false
  | .ref _ => false
  | .seq xs => opensL xs
  | .alt xs => opensL xs
  | .opt x => opensE x
  | .star x => opensE x
  | .plus x => opensE x

/-- Whether a list of right-hand sides writes the fixed atom `{`. -/
def opensL : List Ebnf → Bool
  | [] => false
  | x :: xs => opensE x || opensL xs
end

theorem opensL_mem {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → opensL xs = false → opensE x = false
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [show opensL (y :: ys) = (opensE y || opensL ys) from rfl, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact opensL_mem hx h.2

theorem noOpen_app {a b : List Tree} (ha : NoOpen a) (hb : NoOpen b) : NoOpen (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

/-- A derivation of a right-hand side that writes no `{`, over shaped tokens,
has no leaf that opens a block. -/
theorem noOpen_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    opensE x = false → (∀ tok ∈ Tree.tokensList ns, tok.shaped = true) → NoOpen ns := by
  induction h with
  | @term y tok hs =>
    intro ho ht n hn t hnt hbr
    rw [List.mem_singleton.mp hn] at hnt
    injection hnt with e
    rw [← e] at hbr
    have hy := sat_brace hs (ht tok (by rw [show Tree.tokensList [Tree.leaf tok] = [tok] ++ [] from rfl]; simp)) hbr
    subst hy
    simp [opensE] at ho
  | ref _ _ _ =>
    intro _ _ n hn t hnt
    rw [List.mem_singleton.mp hn] at hnt
    cases hnt
  | seqNil => intro _ _ n hn; cases hn
  | @seqCons y ys a b _ _ iha ihb =>
    intro ho ht
    rw [show opensE (.seq (y :: ys)) = (opensE y || opensL ys) from rfl, Bool.or_eq_false_iff] at ho
    rw [Tree.tokensList_append] at ht
    exact noOpen_app (iha ho.1 fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1)))
      (ihb ho.2 fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1)))
  | alt hx _ ih => intro ho ht; exact ih (opensL_mem hx ho) ht
  | optNone => intro _ _ n hn; cases hn
  | optSome _ ih => intro ho ht; exact ih ho ht
  | starNil => intro _ _ n hn; cases hn
  | starCons _ _ iha ihb =>
    intro ho ht
    rw [Tree.tokensList_append] at ht
    exact noOpen_app (iha ho fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1)))
      (ihb ho fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1)))
  | plus _ _ iha ihb =>
    intro ho ht
    rw [Tree.tokensList_append] at ht
    exact noOpen_app (iha ho fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1)))
      (ihb ho fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1)))

/-! ## What a derivation gives each node -/

/-- What a derivation gives a node of each production GIVE-1 reads: a
statement, a statement node's one statement, a value form and an arm have the
children `W` states; a binding binds the one value form it holds; a node
that holds no statement is inert. -/
def NodeOK (q : String) (ks : List Tree) : Prop :=
  (q ∈ stmtNames → W .stmt (.node q ks)) ∧
  (q = "stmt" → ∃ y, ks = [y] ∧ W .stmt y) ∧
  (q = "value_if" ∨ q = "value_match" → W .value (.node q ks)) ∧
  (q = "arm" → W .arm (.node q ks)) ∧
  (q = "let_stmt" → ∀ v ∈ ks, (v.prod == "value_match" || v.prod == "value_if") = true →
    valueForm? (.node q ks) = some v) ∧
  (q ∉ holdNames → inert (.node q ks) = true)

/-- `NodeOK` of a node; a leaf has nothing to hold. -/
def OK : Tree → Prop
  | .leaf _ => True
  | .node q ks => NodeOK q ks

theorem ok_node {q : String} {ks : List Tree} (h : OK (.node q ks)) : NodeOK q ks := h

theorem quiet_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns)
    (hr : (refsE x).all (fun q => decide (q ∉ holdNames)) = true) (hk : ∀ n ∈ ns, OK n) : Quiet ns := by
  intro n hn
  cases n with
  | leaf t => rfl
  | node q ks =>
    have hq : q ∈ refsE x := kid_ref h hn
    have hb : q ∉ holdNames := of_decide_eq_true (List.all_eq_true.mp hr q hq)
    exact (ok_node (hk _ hn)).2.2.2.2.2 hb

theorem plain_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns)
    (hr : (refsE x).all (fun q => decide (q ∉ holdNames)) = true) (ho : opensE x = false)
    (ht : ∀ tok ∈ Tree.tokensList ns, tok.shaped = true) (hk : ∀ n ∈ ns, OK n) : Plain ns :=
  ⟨quiet_of h hr hk, noOpen_of h ho ht⟩

theorem stmts_ok {S : List Tree} (hS : Shapes (.star (r "stmt")) S) (hk : ∀ c ∈ S, OK c) :
    Wrapped S ∧ ∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨ks, rfl⟩ := star_nodes hS x hx
    obtain ⟨y, rfl, _⟩ := (ok_node (hk _ hx)).2.1 rfl
    exact ⟨y, rfl⟩
  · obtain ⟨y', he, hw⟩ := (ok_node (hk _ hy)).2.1 rfl
    cases he
    exact hw

/-- A form of one block between braces after plain children. -/
theorem form_inv {pre post : List Ebnf} {kids : List Tree} (h : Shapes (.seq (pre ++ blockTail post)) kids)
    (hr : (refsE (.seq pre)).all (fun q => decide (q ∉ holdNames)) = true) (ho : opensE (.seq pre) = false)
    (hk : ∀ c ∈ kids, OK c) (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) :
    ∃ A o S c rest, kids = A ++ .leaf o :: (S ++ .leaf c :: rest) ∧ Plain A ∧ o.text = "{" ∧ c.text = "}" ∧
      Wrapped S ∧ (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) ∧ Shapes (.seq post) rest ∧
      (∀ x ∈ rest, OK x) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := inv_seqApp h
  obtain ⟨o, S, c, rest, rfl, ho', hc, hS, hrest⟩ := inv_block hB
  have hPA : Plain A := plain_of hA hr ho (toks_sub (fun x hx => by simp [hx]) ht) (fun x hx => hk x (by simp [hx]))
  obtain ⟨hWS, hWy⟩ := stmts_ok hS (fun x hx => hk x (by simp [hx]))
  exact ⟨A, o, S, c, rest, rfl, hPA, ho', hc, hWS, hWy, hrest, fun x hx => hk x (by simp [hx])⟩

/-- A match's arms between braces after plain children. -/
theorem arms_inv {kids : List Tree} (h : Shapes (.seq (matchPre ++ armsTail)) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) :
    ∃ A o arms c, kids = A ++ .leaf o :: (arms ++ [.leaf c]) ∧ Plain A ∧ o.text = "{" ∧ c.text = "}" ∧
      ∀ a ∈ arms, W .arm a := by
  obtain ⟨A, B, rfl, hA, hB⟩ := inv_seqApp h
  unfold armsTail at hB
  obtain ⟨b1, b2, rfl, h1, h2⟩ := shapes_seq_cons_inv hB
  obtain ⟨o, rfl, ho⟩ := inv_term h1
  obtain ⟨arms, b3, rfl, harms, h3⟩ := shapes_seq_cons_inv h2
  obtain ⟨b4, b5, rfl, h4, h5⟩ := shapes_seq_cons_inv h3
  obtain ⟨c, rfl, hc⟩ := inv_term h4
  obtain rfl := shapes_seq_nil_inv h5
  have hPA : Plain A := plain_of hA (by decide +kernel) (by decide +kernel)
    (toks_sub (fun x hx => by simp [hx]) ht) (fun x hx => hk x (by simp [hx]))
  refine ⟨A, o, arms, c, by simp, hPA, text_of_fixed ho, text_of_fixed hc, fun a ha => ?_⟩
  obtain ⟨ks, rfl⟩ := plus_nodes harms a ha
  exact (ok_node (hk _ (by simp [ha]))).2.2.2.1 rfl

/-- The list normal form of the children the inversions give. -/
theorem else_kids (A S S2 : List Tree) (o c e o2 c2 : Tok) :
    A ++ .leaf o :: (S ++ .leaf c :: (([Tree.leaf e] ++ ((Tree.leaf o2 :: (S2 ++ Tree.leaf c2 :: [])) ++ [])) ++ [])) =
      A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])) := by
  simp

theorem vif_else_kids (A S S2 : List Tree) (o c e o2 c2 : Tok) :
    A ++ .leaf o :: (S ++ .leaf c :: ([Tree.leaf e] ++ ((Tree.leaf o2 :: (S2 ++ Tree.leaf c2 :: [])) ++ []))) =
      A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])) := by
  simp

theorem text_else {e : Tok} (h : satisfies e (.fixed "else") = true) : e.text ≠ "{" := by
  rw [text_of_fixed h]
  decide

theorem w_if {kids : List Tree} (h : Shapes (.seq (condPre ++ blockTail ifPost)) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .stmt (.node "if_stmt" kids) := by
  obtain ⟨A, o, S, c, rest, rfl, hA, ho, hc, hWS, hWy, hrest, hkr⟩ :=
    form_inv h (by decide +kernel) (by decide +kernel) hk ht
  unfold ifPost at hrest
  obtain ⟨r1, r2, rfl, h1, h2⟩ := shapes_seq_cons_inv hrest
  obtain rfl := shapes_seq_nil_inv h2
  rcases inv_opt h1 with rfl | h1
  · exact W.ifThen hA ho hc hWS hWy
  · obtain ⟨e1, e2, rfl, he1, he2⟩ := shapes_seq_cons_inv h1
    obtain ⟨e, rfl, he⟩ := inv_term he1
    obtain ⟨e3, e4, rfl, he3, he4⟩ := shapes_seq_cons_inv he2
    obtain rfl := shapes_seq_nil_inv he4
    obtain ⟨y, hy, hy3⟩ := inv_alt he3
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hy3
      have hz : W .stmt (.node "if_stmt" ks) := (ok_node (hkr _ (by simp))).1 (by decide)
      exact W.ifElif hA ho hc hWS hWy (text_else he) hz rfl
    · obtain ⟨o2, S2, c2, rest2, rfl, ho2, hc2, hS2, hrest2⟩ := inv_block hy3
      obtain rfl := shapes_seq_nil_inv hrest2
      obtain ⟨hWS2, hWy2⟩ := stmts_ok hS2 (fun x hx => hkr x (by simp [hx]))
      rw [else_kids]
      exact W.ifElse hA ho hc hWS hWy (text_else he) ho2 hc2 hWS2 hWy2

theorem w_vif {kids : List Tree} (h : Shapes (.seq (condPre ++ blockTail vifPost)) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .value (.node "value_if" kids) := by
  obtain ⟨A, o, S, c, rest, rfl, hA, ho, hc, hWS, hWy, hrest, hkr⟩ :=
    form_inv h (by decide +kernel) (by decide +kernel) hk ht
  unfold vifPost at hrest
  obtain ⟨e1, e2, rfl, he1, he2⟩ := shapes_seq_cons_inv hrest
  obtain ⟨e, rfl, he⟩ := inv_term he1
  obtain ⟨e3, e4, rfl, he3, he4⟩ := shapes_seq_cons_inv he2
  obtain rfl := shapes_seq_nil_inv he4
  obtain ⟨y, hy, hy3⟩ := inv_alt he3
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl
  · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hy3
    have hz : W .value (.node "value_if" ks) := (ok_node (hkr _ (by simp))).2.2.1 (Or.inl rfl)
    exact W.vifElif hA ho hc hWS hWy (text_else he) hz rfl
  · obtain ⟨o2, S2, c2, rest2, rfl, ho2, hc2, hS2, hrest2⟩ := inv_block hy3
    obtain rfl := shapes_seq_nil_inv hrest2
    obtain ⟨hWS2, hWy2⟩ := stmts_ok hS2 (fun x hx => hkr x (by simp [hx]))
    rw [vif_else_kids]
    exact W.vifElse hA ho hc hWS hWy (text_else he) ho2 hc2 hWS2 hWy2

/-- A form of one block and nothing after it. -/
theorem block1_inv {pre : List Ebnf} {kids : List Tree} (h : Shapes (.seq (pre ++ blockTail [])) kids)
    (hr : (refsE (.seq pre)).all (fun q => decide (q ∉ holdNames)) = true) (ho : opensE (.seq pre) = false)
    (hk : ∀ c ∈ kids, OK c) (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) :
    ∃ A o S c, kids = A ++ .leaf o :: (S ++ [.leaf c]) ∧ Plain A ∧ o.text = "{" ∧ c.text = "}" ∧
      Wrapped S ∧ (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) := by
  obtain ⟨A, o, S, c, rest, rfl, hA, ho', hc, hWS, hWy, hrest, _⟩ := form_inv h hr ho hk ht
  obtain rfl := shapes_seq_nil_inv hrest
  exact ⟨A, o, S, c, rfl, hA, ho', hc, hWS, hWy⟩

theorem w_loop {kids : List Tree} (h : Shapes (.seq (loopPre ++ blockTail [])) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .stmt (.node "loop_stmt" kids) := by
  obtain ⟨A, o, S, c, rfl, hA, ho, hc, hWS, hWy⟩ := block1_inv h (by decide +kernel) (by decide +kernel) hk ht
  exact W.loopS hA ho hc hWS hWy

theorem w_for {kids : List Tree} (h : Shapes (.seq (forPre ++ blockTail [])) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .stmt (.node "for_stmt" kids) := by
  obtain ⟨A, o, S, c, rfl, hA, ho, hc, hWS, hWy⟩ := block1_inv h (by decide +kernel) (by decide +kernel) hk ht
  exact W.forS hA ho hc hWS hWy

theorem w_atomic {kids : List Tree} (h : Shapes (.seq (atomicPre ++ blockTail [])) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .stmt (.node "atomic_stmt" kids) := by
  obtain ⟨A, o, S, c, rfl, hA, ho, hc, hWS, hWy⟩ := block1_inv h (by decide +kernel) (by decide +kernel) hk ht
  exact W.atomicS hA ho hc hWS hWy

theorem w_arm {kids : List Tree} (h : Shapes (.seq (armPre ++ blockTail [])) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .arm (.node "arm" kids) := by
  obtain ⟨A, o, S, c, rfl, hA, ho, hc, hWS, hWy⟩ := block1_inv h (by decide +kernel) (by decide +kernel) hk ht
  exact W.arm hA ho hc hWS hWy

theorem w_match {kids : List Tree} (h : Shapes (.seq (matchPre ++ armsTail)) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .stmt (.node "match_stmt" kids) := by
  obtain ⟨A, o, arms, c, rfl, hA, ho, hc, harms⟩ := arms_inv h hk ht
  exact W.matchS hA ho hc harms

theorem w_vmatch {kids : List Tree} (h : Shapes (.seq (matchPre ++ armsTail)) kids) (hk : ∀ c ∈ kids, OK c)
    (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) : W .value (.node "value_match" kids) := by
  obtain ⟨A, o, arms, c, rfl, hA, ho, hc, harms⟩ := arms_inv h hk ht
  exact W.vmatch hA ho hc harms

theorem w_stmtKid {kids : List Tree} (h : Shapes (.alt (stmtNames.map r)) kids) (hk : ∀ c ∈ kids, OK c) :
    ∃ y, kids = [y] ∧ W .stmt y := by
  obtain ⟨x, hx, hs⟩ := inv_alt h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hs
  exact ⟨_, rfl, (ok_node (hk _ (List.mem_singleton.mpr rfl))).1 hq⟩

theorem leaves_quiet {A : List Tree} (h : ∀ x ∈ A, ∃ t, x = .leaf t) : Quiet A := by
  intro x hx
  obtain ⟨t, rfl⟩ := h x hx
  rfl

/-- A binding's children: inert, or one value form between inert ones. -/
theorem let_shape {kids : List Tree} (h : Shapes (.seq [k "let", .alt (letBind :: letOthers)]) kids)
    (hk : ∀ c ∈ kids, OK c) :
    Quiet kids ∨ ∃ A v B, kids = A ++ v :: B ∧ Quiet A ∧ Quiet B ∧ W .value v := by
  obtain ⟨a0, b0, rfl, h0, hb0⟩ := shapes_seq_cons_inv h
  obtain ⟨t0, rfl, _⟩ := inv_term h0
  obtain ⟨a1, b1, rfl, h1, hb1⟩ := shapes_seq_cons_inv hb0
  obtain rfl := shapes_seq_nil_inv hb1
  obtain ⟨y, hy, hys⟩ := inv_alt h1
  rcases List.mem_cons.mp hy with rfl | hy
  · unfold letBind at hys
    obtain ⟨i1, i2, rfl, hi1, hi2⟩ := shapes_seq_cons_inv hys
    obtain ⟨tid, rfl, _⟩ := inv_term hi1
    obtain ⟨i3, i4, rfl, hi3, hi4⟩ := shapes_seq_cons_inv hi2
    obtain ⟨teq, rfl, _⟩ := inv_term hi3
    obtain ⟨i5, i6, rfl, hi5, hi6⟩ := shapes_seq_cons_inv hi4
    obtain rfl := shapes_seq_nil_inv hi6
    obtain ⟨z, hz, hzs⟩ := inv_alt hi5
    have hkz : ∀ q ks, i5 = [Tree.node q ks] → OK (.node q ks) := fun q ks he => hk _ (by simp [he])
    have hq : ∀ q ks, i5 = [Tree.node q ks] → q ∉ holdNames → Quiet ([Tree.leaf t0] ++ (([Tree.leaf tid] ++
        ([Tree.leaf teq] ++ (i5 ++ []))) ++ [])) := by
      intro q ks he hb x hx
      rw [he] at hx
      simp only [List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact (ok_node (hkz q ks he)).2.2.2.2.2 hb
    have hv : ∀ q ks, i5 = [Tree.node q ks] → (q = "value_if" ∨ q = "value_match") →
        ∃ A v B, [Tree.leaf t0] ++ (([Tree.leaf tid] ++ ([Tree.leaf teq] ++ (i5 ++ []))) ++ []) = A ++ v :: B ∧
          Quiet A ∧ Quiet B ∧ W .value v := by
      intro q ks he hqv
      refine ⟨[.leaf t0, .leaf tid, .leaf teq], .node q ks, [], by simp [he], ?_, (fun x hx => by cases hx),
        (ok_node (hkz q ks he)).2.2.1 hqv⟩
      refine leaves_quiet (fun x hx => ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hzs
      exact Or.inl (hq _ ks rfl (by decide))
    · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hzs
      exact Or.inl (hq _ ks rfl (by decide))
    · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hzs
      exact Or.inr (hv _ ks rfl (Or.inr rfl))
    · obtain ⟨_, ks, rfl, _, _⟩ := inv_ref hzs
      exact Or.inr (hv _ ks rfl (Or.inl rfl))
  · left
    have hry : (refsE y).all (fun q => decide (q ∉ holdNames)) = true := by
      have hall : ∀ x ∈ letOthers, (refsE x).all (fun q => decide (q ∉ holdNames)) = true := by decide +kernel
      exact hall y hy
    have hq1 := quiet_of hys hry (fun x hx => hk x (by simp [hx]))
    intro x hx
    simp only [List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | hx
    · rfl
    · exact hq1 x hx

theorem let_unique {kids : List Tree}
    (h : Quiet kids ∨ ∃ A v B, kids = A ++ v :: B ∧ Quiet A ∧ Quiet B ∧ W .value v) :
    ∀ v ∈ kids, (v.prod == "value_match" || v.prod == "value_if") = true →
      valueForm? (.node "let_stmt" kids) = some v := by
  have hni : ∀ z, inert z = true → (z.prod == "value_match" || z.prod == "value_if") = false := by
    intro z hz
    obtain ⟨_, h1, h2, _⟩ := inert_prod hz
    rw [h1, h2]
    rfl
  intro v' hv' hvp
  rcases h with hq | ⟨A, v, B, rfl, hA, hB, hv⟩
  · rw [hni v' (hq v' hv')] at hvp
    cases hvp
  · rcases List.mem_append.mp hv' with h1 | h1
    · rw [hni v' (hA v' h1)] at hvp
      cases hvp
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact valueForm_letVal hA hv
    · rw [hni v' (hB v' h1)] at hvp
      cases hvp

theorem simple_w {p : String} {q : Production} {kids : List Tree} (hs : p ∈ simpleNames)
    (hp : production? p = some q) (hc : refsOK p = true) (hsh : Shapes q.rhs kids) (hk : ∀ c ∈ kids, OK c) :
    W .stmt (.node p kids) :=
  W.simple hs (quiet_of hsh (refs_of hc hp) hk)

/-- A node of a derivation whose children are `OK` is `OK`. -/
theorem node_ok {name : String} {p : Production} {kids : List Tree} (hp : production? name = some p)
    (hs : Shapes p.rhs kids) (hk : ∀ c ∈ kids, OK c) (ht : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true) :
    OK (.node name kids) := by
  have hm := production?_mem hp
  show NodeOK name kids
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · simp only [stmtNames, List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rhs_of chk_let hp] at hs
      rcases let_shape hs hk with hq | ⟨A, v, B, rfl, hA, hB, hv⟩
      · exact W.letNone hq
      · exact W.letVal hA hB hv
    · exact simple_w (by decide) hp chk_set hs hk
    · exact simple_w (by decide) hp chk_expr hs hk
    · exact simple_w (by decide) hp chk_return hs hk
    · rw [rhs_of chk_loop hp] at hs
      exact w_loop hs hk ht
    · rw [rhs_of chk_for hp] at hs
      exact w_for hs hk ht
    · exact simple_w (by decide) hp chk_invariant hs hk
    · exact W.brk (quiet_of hs (refs_of chk_break hp) hk)
    · exact simple_w (by decide) hp chk_continue hs hk
    · rw [rhs_of chk_if hp] at hs
      exact w_if hs hk ht
    · rw [rhs_of chk_match hp] at hs
      exact w_match hs hk ht
    · exact W.give (quiet_of hs (refs_of chk_give hp) hk)
    · rw [rhs_of chk_atomic hp] at hs
      exact w_atomic hs hk ht
  · subst hn
    rw [rhs_of chk_stmt hp] at hs
    exact w_stmtKid hs hk
  · rcases hn with rfl | rfl
    · rw [rhs_of chk_vif hp] at hs
      exact w_vif hs hk ht
    · rw [rhs_of chk_vmatch hp] at hs
      exact w_vmatch hs hk ht
  · subst hn
    rw [rhs_of chk_arm hp] at hs
    exact w_arm hs hk ht
  · subst hn
    rw [rhs_of chk_let hp] at hs
    exact let_unique (let_shape hs hk)
  · rw [inert_node]
    refine ⟨?_, fun c hc => ?_⟩
    · cases hcn : holdNames.contains name
      · rfl
      · exact absurd (List.contains_iff_mem.mp hcn) hn
    · cases c with
      | leaf t => rfl
      | node q ks =>
        have hq : q ∈ refsE p.rhs := kid_ref hs hc
        have hqb : q ∉ holdNames := grammar_hold_closed p hm.1 (by rw [hm.2]; exact hn) q hq
        exact (ok_node (hk _ hc)).2.2.2.2.2 hqb

/-- Every node of a derivation over shaped tokens is `OK`. -/
theorem shapes_ok {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    (∀ tok ∈ Tree.tokensList ns, tok.shaped = true) → ∀ n ∈ ns, ∀ m, Desc m n → OK m := by
  induction h with
  | term _ =>
    intro _ n hn m hm
    rw [List.mem_singleton.mp hn] at hm
    rw [Desc.leaf_inv hm]
    trivial
  | @ref name p kids hp hs ih =>
    intro ht n hn m hm
    rw [List.mem_singleton.mp hn] at hm
    have htk : ∀ tok ∈ Tree.tokensList kids, tok.shaped = true := fun tok h1 =>
      ht tok (by rw [show Tree.tokensList [Tree.node name kids] = Tree.tokensList kids ++ [] from rfl]; simp [h1])
    have hk := ih htk
    rcases Desc.node_inv hm with rfl | ⟨c, hc, hmc⟩
    · exact node_ok hp hs (fun c hc => hk c hc c (Desc.refl c)) htk
    · exact hk c hc m hmc
  | seqNil => intro _ n hn; cases hn
  | seqCons _ _ iha ihb =>
    intro ht n hn
    rw [Tree.tokensList_append] at ht
    rcases List.mem_append.mp hn with hn | hn
    · exact iha (fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1))) n hn
    · exact ihb (fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1))) n hn
  | alt _ _ ih => exact ih
  | optNone => intro _ n hn; cases hn
  | optSome _ ih => exact ih
  | starNil => intro _ n hn; cases hn
  | starCons _ _ iha ihb =>
    intro ht n hn
    rw [Tree.tokensList_append] at ht
    rcases List.mem_append.mp hn with hn | hn
    · exact iha (fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1))) n hn
    · exact ihb (fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1))) n hn
  | plus _ _ iha ihb =>
    intro ht n hn
    rw [Tree.tokensList_append] at ht
    rcases List.mem_append.mp hn with hn | hn
    · exact iha (fun tok h1 => ht tok (List.mem_append.mpr (Or.inl h1))) n hn
    · exact ihb (fun tok h1 => ht tok (List.mem_append.mpr (Or.inr h1))) n hn

/-- A value form of a derivation has the children `W` states. -/
theorem value_w {v : Tree} (h : OK v) (hp : (v.prod == "value_match" || v.prod == "value_if") = true) :
    W .value v := by
  cases v with
  | leaf t => cases hp
  | node q ks =>
    have hq : q = "value_if" ∨ q = "value_match" := by
      have : (q == "value_match" || q == "value_if") = true := hp
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      exact this.symm
    exact (ok_node h).2.2.1 hq

/-! ## The size of a derivation -/

theorem nullTAny_mem {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → nullT x = true → nullTAny xs = true
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [show nullTAny (y :: ys) = (nullT y || nullTAny ys) from rfl]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h]; rfl
    · rw [nullTAny_mem hx h]; simp

theorem nul0Any_mem {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → nul0 x = true → nul0Any xs = true
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [show nul0Any (y :: ys) = (nul0 y || nul0Any ys) from rfl]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h]; rfl
    · rw [nul0Any_mem hx h]; simp

theorem unitAlt_mem {q : String} {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → q ∈ unitE x → q ∈ unitAlt xs
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [show unitAlt (y :: ys) = unitE y ++ unitAlt ys from rfl, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl h
    · exact Or.inr (unitAlt_mem hx h)

/-- A derivation of no token is of a right-hand side `nullT` admits. -/
theorem null_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : Tree.tokensList ns = [] → nullT x = true := by
  induction h with
  | term _ => intro h0; simp [Tree.tokensList, Tree.tokens] at h0
  | @ref name p kids hp _ ih =>
    intro h0
    have h1 : Tree.tokensList kids = [] := by
      have : Tree.tokensList [Tree.node name kids] = Tree.tokensList kids ++ [] := rfl
      rw [this] at h0
      simpa using h0
    have hm := production?_mem hp
    have hn := grammar_nullT p hm.1 (ih h1)
    rw [hm.2] at hn
    show nullNames.contains name = true
    exact List.contains_iff_mem.mpr hn
  | seqNil => intro _; rfl
  | @seqCons y ys a b _ _ iha ihb =>
    intro h0
    rw [Tree.tokensList_append, app_nil] at h0
    show (nullT y && nullTAll ys) = true
    have hb : nullT (.seq ys) = true := ihb h0.2
    rw [iha h0.1]
    exact hb
  | alt hx _ ih => intro h0; exact nullTAny_mem hx (ih h0)
  | optNone => intro _; rfl
  | optSome _ _ => intro _; rfl
  | starNil => intro _; rfl
  | starCons _ _ _ _ => intro _; rfl
  | plus _ _ iha _ =>
    intro h0
    rw [Tree.tokensList_append, app_nil] at h0
    exact iha h0.1

/-- A derivation of no tree is of a right-hand side `nul0` admits. -/
theorem nul0_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : ns = [] → nul0 x = true := by
  induction h with
  | term _ => intro h0; cases h0
  | ref _ _ _ => intro h0; cases h0
  | seqNil => intro _; rfl
  | @seqCons y ys a b _ _ iha ihb =>
    intro h0
    rw [app_nil] at h0
    show (nul0 y && nul0All ys) = true
    have hb : nul0 (.seq ys) = true := ihb h0.2
    rw [iha h0.1]
    exact hb
  | alt hx _ ih => intro h0; exact nul0Any_mem hx (ih h0)
  | optNone => intro _; rfl
  | optSome _ _ => intro _; rfl
  | starNil => intro _; rfl
  | starCons _ _ _ _ => intro _; rfl
  | plus _ _ iha _ =>
    intro h0
    rw [app_nil] at h0
    exact iha h0.1

theorem app_single {a b : List Tree} {n : Tree} (h : a ++ b = [n]) : (a = [] ∧ b = [n]) ∨ (a = [n] ∧ b = []) := by
  cases a with
  | nil => exact Or.inl ⟨rfl, h⟩
  | cons x xs =>
    rw [List.cons_append] at h
    injection h with h1 h2
    rw [app_nil] at h2
    rw [h2.1, h2.2, h1]
    exact Or.inr ⟨rfl, rfl⟩

/-- A derivation of one node alone is of a production `unitE` lists. -/
theorem unit_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : ∀ {q ks}, ns = [Tree.node q ks] → q ∈ unitE x := by
  induction h with
  | term _ => intro q ks h0; cases h0
  | ref _ _ _ =>
    intro q ks h0
    injection h0 with h1
    injection h1 with h2
    rw [h2]
    exact List.mem_singleton.mpr rfl
  | seqNil => intro q ks h0; cases h0
  | @seqCons y ys a b ha hb iha ihb =>
    intro q ks h0
    show q ∈ unitSeq (y :: ys)
    rw [show unitSeq (y :: ys) = (if nul0All ys then unitE y else []) ++ (if nul0 y then unitSeq ys else [])
      from rfl, List.mem_append]
    rcases app_single h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      rw [nul0_of ha h1, ite_eq_left (rfl : true = true)]
      exact ihb h2
    · left
      have hn : nul0 (.seq ys) = true := nul0_of hb h2
      rw [show nul0 (.seq ys) = nul0All ys from rfl] at hn
      rw [hn, ite_eq_left (rfl : true = true)]
      exact iha h1
  | alt hx _ ih => intro q ks h0; exact unitAlt_mem hx (ih h0)
  | optNone => intro q ks h0; cases h0
  | optSome _ ih => intro q ks h0; exact ih h0
  | starNil => intro q ks h0; cases h0
  | starCons _ hb iha ihb =>
    intro q ks h0
    rcases app_single h0 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ihb h2
    · exact iha h1
  | plus _ hb iha ihb =>
    intro q ks h0
    rcases app_single h0 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ihb h2
    · exact iha h1

/-- The rank of a node's production, nothing for a leaf. -/
def rk : Tree → Nat
  | .leaf _ => 0
  | .node q _ => rankOf q

theorem rk_le (n : Tree) : rk n ≤ 7 := by
  cases n with
  | leaf t => exact Nat.zero_le _
  | node q ks => exact (rankOf_bounds q).2

/-- A node's size against its tokens. -/
def Bnd (n : Tree) : Prop := size n + 14 ≤ 15 * n.tokens.length + rk n

theorem bnd_sum : ∀ (ks : List Tree), (∀ c ∈ ks, Bnd c) →
    sizeL ks + 7 * ks.length ≤ 15 * (Tree.tokensList ks).length
  | [], _ => by simp [sizeL_nil, Tree.tokensList]
  | c :: ks, h => by
    have h1 : Bnd c := h c (List.mem_cons.mpr (Or.inl rfl))
    have h2 := bnd_sum ks (fun d hd => h d (List.mem_cons.mpr (Or.inr hd)))
    have hr := rk_le c
    rw [sizeL_cons, show Tree.tokensList (c :: ks) = c.tokens ++ Tree.tokensList ks from rfl, List.length_append,
      List.length_cons]
    unfold Bnd at h1
    omega

theorem rk_lt {name : String} {p : Production} {c : Tree} (hp : production? name = some p)
    (hs : Shapes p.rhs [c]) : rk c < rankOf name := by
  have hm := production?_mem hp
  cases c with
  | leaf t =>
    have := (rankOf_bounds name).1
    show 0 < rankOf name
    omega
  | node q ks =>
    have := grammar_unit_rank p hm.1 q (unit_of hs rfl)
    rw [hm.2] at this
    exact this

/-- Every node of a derivation from a right-hand side that refers to no
production deriving no token is within its bound. -/
theorem shapes_bnd {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    (∀ q ∈ refsE x, q ∉ nullNames) → ∀ n ∈ ns, Bnd n := by
  induction h with
  | term _ =>
    intro _ n hn
    rw [List.mem_singleton.mp hn]
    show size (Tree.leaf _) + 14 ≤ 15 * [_].length + 0
    rw [size_leaf]
    simp
  | @ref name p kids hp hs ih =>
    intro hr n hn
    rw [List.mem_singleton.mp hn]
    have hm := production?_mem hp
    have hname : name ∉ nullNames := hr name (List.mem_singleton.mpr rfl)
    have hk := ih (fun q hq => grammar_refs_nonnull p hm.1 q hq)
    have hsum := bnd_sum kids hk
    have hrank := rankOf_bounds name
    have htok : (Tree.node name kids).tokens = Tree.tokensList kids := rfl
    unfold Bnd
    rw [size_node, htok]
    show sizeL kids + 1 + 14 ≤ 15 * (Tree.tokensList kids).length + rankOf name
    rcases kids with _ | ⟨c, _ | ⟨d, rest⟩⟩
    · exfalso
      have hn0 := grammar_nullT p hm.1 (null_of hs rfl)
      rw [hm.2] at hn0
      exact hname hn0
    · have hc : Bnd c := hk c (List.mem_singleton.mpr rfl)
      have hlt := rk_lt hp hs
      unfold Bnd at hc
      rw [sizeL_cons, sizeL_nil, show Tree.tokensList [c] = c.tokens ++ [] from rfl, List.append_nil]
      omega
    · simp only [List.length_cons] at hsum
      omega
  | seqNil => intro _ n hn; cases hn
  | @seqCons y ys a b _ _ iha ihb =>
    intro hr n hn
    have hr' : ∀ q ∈ refsE y ++ refsL ys, q ∉ nullNames := hr
    rcases List.mem_append.mp hn with hn | hn
    · exact iha (fun q hq => hr' q (List.mem_append.mpr (Or.inl hq))) n hn
    · exact ihb (fun q hq => hr' q (List.mem_append.mpr (Or.inr hq))) n hn
  | alt hx _ ih => intro hr; exact ih (fun q hq => hr q (refsL_mem hx hq))
  | optNone => intro _ n hn; cases hn
  | optSome _ ih => exact ih
  | starNil => intro _ n hn; cases hn
  | starCons _ _ iha ihb =>
    intro hr n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact iha hr n hn
    · exact ihb hr n hn
  | plus _ _ iha ihb =>
    intro hr n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact iha hr n hn
    · exact ihb hr n hn

/-- A derivation from a production is at most fifteen times its tokens and
one. -/
theorem size_bound {start : String} {t : Tree} (h : Shapes (.ref start) [t]) : size t ≤ 15 * t.tokens.length + 1 := by
  obtain ⟨p, kids, he, hp, hs⟩ := inv_ref h
  injection he with he
  subst he
  have hm := production?_mem hp
  have hsum := bnd_sum kids (shapes_bnd hs (fun q hq => grammar_refs_nonnull p hm.1 q hq))
  rw [size_node, show (Tree.node start kids).tokens = Tree.tokensList kids from rfl]
  omega

end DeliveryProof

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.DeliveryProof.inv_plus : type_of% @Kernel.shapes_plus_inv := @Kernel.shapes_plus_inv

theorem Kernel.DeliveryProof.inv_seqNil :
    type_of% @Kernel.shapes_seq_nil_inv := @Kernel.shapes_seq_nil_inv

theorem Kernel.DeliveryProof.production_mem :
    type_of% @Kernel.production?_mem := @Kernel.production?_mem

theorem Kernel.DeliveryProof.inv_seqCons :
    type_of% @Kernel.shapes_seq_cons_inv := @Kernel.shapes_seq_cons_inv
