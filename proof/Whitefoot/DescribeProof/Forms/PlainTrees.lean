module

public import Whitefoot.DescribeProof.Forms.Grown
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.RootTypes.Referents
public import Whitefoot.SyntaxProof.DeliveryTrees

/-!
# The trees of the plain forms (part L8, #2025)

What the grammar says of the children of a statement that evaluates one
expression: which they are (`set_kids`, `give_kids`, `call_kids`, `let_kids`,
`tested_kids`), and that none is the word `when`, so that the statement has no
guard (`unguarded`). So its expression and its place are typed at its position
(`kid_typed`, `place_walked`), and the condition of a conditional has the truth
type there (`condition_typed`). The source gives a delivered value a type, that of
the binding it goes to (`delivered_given`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DeliveryProof DescribeProof

/-! ## No word `when` -/

/-- Whether a terminal matches no token spelled `when`, as far as this file
needs it. -/
def wordless : Terminal → Bool
  | .fixed s => s != "when"
  | .ident => true
  | _ => false

mutual
/-- Whether no leaf that a right-hand side derives as a child is `when`. -/
def unguardedE : Ebnf → Bool
  | .term x => wordless x
  | .ref _ => true
  | .seq xs => unguardedL xs
  | .alt xs => unguardedL xs
  | .opt x => unguardedE x
  | .star x => unguardedE x
  | .plus x => unguardedE x

/-- The same of each right-hand side of a list. -/
def unguardedL : List Ebnf → Bool
  | [] => true
  | x :: xs => unguardedE x && unguardedL xs
end

theorem unguardedL_mem {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → unguardedL xs = true → unguardedE x = true
  | [], mem, _ => by cases mem
  | y :: ys, mem, all => by
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 (show (unguardedE y && unguardedL ys) = true from all)
    rcases List.mem_cons.1 mem with rfl | mem
    · exact one
    · exact unguardedL_mem mem rest

theorem when_reserved : reservedWords.contains "when" = true := by decide +kernel

theorem wordless_text {x : Terminal} {t : Tok} (free : wordless x = true) (sat : satisfies t x = true) :
    t.text ≠ "when" := by
  intro word
  cases x with
  | fixed s =>
    have same : t.text = s := text_of_fixed sat
    subst same
    have free : (t.text != "when") = true := free
    rw [word] at free
    exact absurd free (by decide)
  | ident =>
    have sat : (t.shape == .lower && !reservedWords.contains t.text) = true := sat
    rw [word, when_reserved, Bool.not_true, Bool.and_false] at sat
    cases sat
  | _ => exact absurd free (by decide)

theorem unguarded_kids {x : Ebnf} {ks : List Tree} (h : Shapes x ks) :
    unguardedE x = true → ∀ k ∈ ks, k.isLeafOf "when" = false := by
  induction h with
  | term sat =>
    intro free k mem
    obtain rfl := List.mem_singleton.1 mem
    show (Tok.text _ == "when") = false
    exact beq_eq_false_iff_ne.2 (wordless_text free sat)
  | ref _ _ _ =>
    intro _ k mem
    obtain rfl := List.mem_singleton.1 mem
    rfl
  | seqNil =>
    intro _ _ mem
    cases mem
  | seqCons _ _ iha ihb =>
    intro free k mem
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 free
    exact (List.mem_append.1 mem).elim (iha one k) (ihb rest k)
  | alt there _ ih => exact fun free => ih (unguardedL_mem there free)
  | optNone =>
    intro _ _ mem
    cases mem
  | optSome _ ih => exact ih
  | starNil =>
    intro _ _ mem
    cases mem
  | starCons _ _ iha ihb => exact fun free k mem => (List.mem_append.1 mem).elim (iha free k) (ihb free k)
  | plus _ _ iha ihb => exact fun free k mem => (List.mem_append.1 mem).elim (iha free k) (ihb free k)

/-- A node of a production without the word has no such child. -/
theorem node_unguarded {p : String} {ks : List Tree} (h : Shapes (.ref p) [.node p ks])
    (free : ((production? p).all fun q => unguardedE q.rhs) = true) : ∀ k ∈ ks, k.isLeafOf "when" = false := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [hq] at free
  exact unguarded_kids hk free

/-! ## The children of each form -/

section Kids

open Ebnf

theorem chk_set_kids : rhsIs "set_stmt" (.seq [k "set", r "place", k "=", r "expr", k ";"]) = true := by decide +kernel
theorem chk_give_kids : rhsIs "give_stmt" (.seq [k "give", r "expr", k ";"]) = true := by decide +kernel
theorem chk_expr_kids : rhsIs "expr_stmt" (.seq [r "call", k ";"]) = true := by decide +kernel
theorem chk_right_kids : rhsIs "ordinary_let_rhs" (.seq [r "expr", k ";"]) = true := by decide +kernel
theorem chk_propagated_kids : rhsIs "propagate_let_rhs" (.seq [k "propagate", r "expr", k ";"]) = true := by
  decide +kernel

variable {ks : List Tree}

theorem set_kids (h : Shapes (.ref "set_stmt") [.node "set_stmt" ks]) :
    ∃ a p b e c, ks = [.leaf a, .node "place" p, .leaf b, .node "expr" e, .leaf c] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_set_kids hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, _⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain ⟨_, p, rfl, _, _⟩ := inv_ref h2
  obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons rest2
  obtain ⟨b, rfl, _⟩ := inv_term h3
  obtain ⟨_, _, rfl, h4, rest4⟩ := inv_seqCons rest3
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h4
  obtain ⟨_, _, rfl, h5, rest5⟩ := inv_seqCons rest4
  obtain ⟨c, rfl, _⟩ := inv_term h5
  obtain rfl := inv_seqNil rest5
  exact ⟨a, p, b, e, c, rfl⟩

theorem give_kids (h : Shapes (.ref "give_stmt") [.node "give_stmt" ks]) :
    ∃ a e c, ks = [.leaf a, .node "expr" e, .leaf c] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_give_kids hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, _⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h2
  obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons rest2
  obtain ⟨c, rfl, _⟩ := inv_term h3
  obtain rfl := inv_seqNil rest3
  exact ⟨a, e, c, rfl⟩

theorem call_kids (h : Shapes (.ref "expr_stmt") [.node "expr_stmt" ks]) : ∃ c b, ks = [.node "call" c, .leaf b] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_expr_kids hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨_, c, rfl, _, _⟩ := inv_ref h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain ⟨b, rfl, _⟩ := inv_term h2
  obtain rfl := inv_seqNil rest2
  exact ⟨c, b, rfl⟩

theorem right_kids (h : Shapes (.ref "ordinary_let_rhs") [.node "ordinary_let_rhs" ks]) :
    ∃ e b, ks = [.node "expr" e, .leaf b] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_right_kids hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain ⟨b, rfl, _⟩ := inv_term h2
  obtain rfl := inv_seqNil rest2
  exact ⟨e, b, rfl⟩

theorem propagated_kids (h : Shapes (.ref "propagate_let_rhs") [.node "propagate_let_rhs" ks]) :
    ∃ a e b, ks = [.leaf a, .node "expr" e, .leaf b] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_propagated_kids hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, _⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h2
  obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons rest2
  obtain ⟨b, rfl, _⟩ := inv_term h3
  obtain rfl := inv_seqNil rest3
  exact ⟨a, e, b, rfl⟩

theorem tested_kids {p : String} (test : p = "if_stmt" ∨ p = "value_if") (h : Shapes (.ref p) [.node p ks]) :
    ∃ a e rest, ks = .leaf a :: .node "expr" e :: rest := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  have begins : ∃ post, Shapes (.seq (condPre ++ blockTail post)) ks := by
    rcases test with rfl | rfl
    · rw [rhs_of chk_if hq] at hk
      exact ⟨_, hk⟩
    · rw [rhs_of chk_vif hq] at hk
      exact ⟨_, hk⟩
  obtain ⟨post, hk⟩ := begins
  obtain ⟨front, rest, rfl, h1, _⟩ := inv_seqApp hk
  unfold condPre at h1
  obtain ⟨_, _, rfl, h2, rest1⟩ := inv_seqCons h1
  obtain ⟨a, rfl, _⟩ := inv_term h2
  obtain ⟨_, _, rfl, h3, rest2⟩ := inv_seqCons rest1
  obtain ⟨_, e, rfl, _, _⟩ := inv_ref h3
  obtain rfl := inv_seqNil rest2
  exact ⟨a, e, rest, rfl⟩

/-- A binding of one name has the word, the name, the sign and its right side. -/
theorem let_kids (h : Shapes (.ref "let_stmt") [.node "let_stmt" ks]) (one : formOf (.node "let_stmt" ks) = none) :
    ∃ a x b v cs, ks = [.leaf a, .leaf x, .leaf b, .node v cs] ∧ a.text ≠ "when" ∧ x.text ≠ "when" ∧
      b.text ≠ "when" ∧ v ∈ letRights := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_let hq] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, sa⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain rfl := inv_seqNil rest2
  obtain ⟨y, there, h2⟩ := inv_alt h2
  simp only [letOthers, List.mem_cons, List.not_mem_nil, or_false] at there
  rcases there with rfl | rfl | rfl
  · unfold letBind at h2
    obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons h2
    obtain ⟨x, rfl, sx⟩ := inv_term h3
    obtain ⟨_, _, rfl, h4, rest4⟩ := inv_seqCons rest3
    obtain ⟨b, rfl, sb⟩ := inv_term h4
    obtain ⟨_, _, rfl, h5, rest5⟩ := inv_seqCons rest4
    obtain rfl := inv_seqNil rest5
    obtain ⟨z, there, h5⟩ := inv_alt h5
    have named : ∃ v ∈ letRights, z = r v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at there
      rcases there with rfl | rfl | rfl | rfl
      · exact ⟨"ordinary_let_rhs", by decide, rfl⟩
      · exact ⟨"propagate_let_rhs", by decide, rfl⟩
      · exact ⟨"value_match", by decide, rfl⟩
      · exact ⟨"value_if", by decide, rfl⟩
    obtain ⟨v, right, rfl⟩ := named
    obtain ⟨_, cs, rfl, _, _⟩ := inv_ref h5
    exact ⟨a, x, b, v, cs, rfl, wordless_text (x := .fixed "let") (by decide) sa,
      wordless_text (x := .ident) rfl sx, wordless_text (x := .fixed "=") (by decide) sb, right⟩
  · obtain ⟨_, _, rfl, h3, _⟩ := inv_seqCons h2
    obtain ⟨t, rfl, st⟩ := inv_term h3
    exact absurd one (by simp [formOf, text_of_fixed st])
  · obtain ⟨_, _, rfl, h3, _⟩ := inv_seqCons h2
    obtain ⟨z, there, h3⟩ := inv_alt h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl
    · obtain ⟨t, rfl, st⟩ := inv_term h3
      have upper : t.shape = .upper := eq_of_beq st
      exfalso
      revert one
      by_cases bracket : t.text = "("
      · simp [formOf, bracket]
      · simp [formOf, bracket, upper]
    · obtain ⟨_, cs, rfl, _, _⟩ := inv_ref h3
      exact absurd one (by simp [formOf])

end Kids

/-! ## What the reading types -/

section Typed

variable {f : SourceFn} {pos : SPos} {s0 : Tree}

/-- A plain statement of one expression has no guard. -/
theorem unguarded (grown : Grown s0.stmt)
    (kind : s0.stmt.prod ∈ ["expr_stmt", "set_stmt", "give_stmt", "if_stmt"] ∨
      s0.stmt.prod = "let_stmt" ∧ formOf s0.stmt = none) : beforeGuard s0 = s0.stmt := by
  have named : s0.stmt.prod ≠ "" := by
    intro none_
    rcases kind with kind | ⟨kind, _⟩ <;> rw [none_] at kind <;> exact absurd kind (by decide)
  refine Listed.no_guard named ?_
  obtain ⟨ks, eq⟩ := node_of_prod named rfl
  generalize s0.stmt.prod = p at eq kind named
  rw [eq] at kind ⊢
  have shapes := grown _ _ eq
  rcases kind with kind | ⟨rfl, one⟩
  · have free : ∀ p ∈ ["expr_stmt", "set_stmt", "give_stmt", "if_stmt"],
        ((production? p).all fun q => unguardedE q.rhs) = true := by decide +kernel
    exact node_unguarded shapes (free p kind)
  · obtain ⟨a, x, b, v, cs, rfl, ha, hx, hb, _⟩ := let_kids shapes one
    intro k mem
    have mem : k ∈ [Tree.leaf a, .leaf x, .leaf b, .node v cs] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · show (a.text == "when") = false
      exact beq_eq_false_iff_ne.2 ha
    · show (x.text == "when") = false
      exact beq_eq_false_iff_ne.2 hx
    · show (b.text == "when") = false
      exact beq_eq_false_iff_ne.2 hb
    · rfl

variable (here : pos ∈ fnPositions f) (stands : stmtAt f.body pos = some s0) (whole : beforeGuard s0 = s0.stmt)
include here stands whole

/-- An expression that is a child of the statement is typed at its position. -/
theorem kid_typed {e : Tree} (mem : e ∈ s0.stmt.kids) (live : Listed.erased true s0.stmt.prod = false)
    (is : e.prod = "expr") : (pos, e) ∈ typedExprs f := by
  refine Listed.typed_at here stands ?_
  rw [whole]
  exact Listed.trees_expr (Listed.own_near (Listed.own_kid (n := 1) mem live (by simp [Listed.nestedIn, is])
    (Listed.own_self (by simp [Listed.erased, is]))) (by omega)) is

/-- So is one that is a child of a child. -/
theorem inner_typed {k e : Tree} (mem : k ∈ s0.stmt.kids) (live : Listed.erased true s0.stmt.prod = false)
    (nested : Listed.nestedIn s0.stmt.prod k = false) (inner : e ∈ k.kids) (live' : Listed.erased true k.prod = false)
    (is : e.prod = "expr") : (pos, e) ∈ typedExprs f := by
  refine Listed.typed_at here stands ?_
  rw [whole]
  exact Listed.trees_expr (Listed.own_near (Listed.own_kid (n := 2) mem live nested
    (Listed.own_kid (n := 1) inner live' (by simp [Listed.nestedIn, is])
      (Listed.own_self (by simp [Listed.erased, is])))) (by omega)) is

/-- A call that is a child of the statement is typed as an expression of its
own. -/
theorem call_typed {c : Tree} (mem : c ∈ s0.stmt.kids) (live : Listed.erased true s0.stmt.prod = false)
    (is : c.prod = "call") : (pos, .node "expr" [c]) ∈ typedExprs f := by
  refine Listed.typed_at here stands ?_
  rw [whole]
  exact Listed.trees_atom (Listed.own_near (Listed.own_kid (n := 1) mem live (by simp [Listed.nestedIn, is])
    (Listed.own_self (by simp [Listed.erased, is]))) (by omega)) (.inr is)

/-- A place that is a child of the statement is one the reading types. -/
theorem kid_place {p : Tree} (mem : p ∈ s0.stmt.kids) (live : Listed.erased true s0.stmt.prod = false)
    (is : p.prod = "place") : (pos, placeExpr p) ∈ typedExprs f := by
  refine Listed.typed_at here stands ?_
  rw [whole]
  exact Listed.trees_place (Listed.own_near (Listed.own_kid (n := 1) mem live (by simp [Listed.nestedIn, is])
    (Listed.own_self (by simp [Listed.erased, is]))) (by omega)) is

/-- So it is one the reading speaks of. -/
theorem place_walked {p : Tree} (mem : p ∈ s0.stmt.kids) (live : Listed.erased true s0.stmt.prod = false)
    (is : p.prod = "place") : Walked f pos id p :=
  .inl (kid_place here stands whole mem live is)

omit whole in
/-- An assigned value has the type of its target [TYPE-5]. -/
theorem target_passed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) (hf : f ∈ src.fns) (kind : s0.stmt.prod = "set_stmt") {p e : Tree}
    (target : s0.stmt.kids.find? (·.prod == "place") = some p) (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    (ty : σ.Ty) (h : sp.exprTy f pos (placeExpr p) = some ty) : sp.exprTy f pos e = some ty := by
  refine types.passed f hf (sp.exprTy f pos (placeExpr p), sp.exprTy f pos e) ?_ ty h
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  simp [kind, target, expr]

omit whole in
/-- The condition of a conditional has the truth type. -/
theorem condition_typed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) (hf : f ∈ src.fns) (test : testKind? s0.stmt = some "if_stmt") {c : Tree}
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some c) :
    sp.exprTy f pos c = some σ.truth := by
  refine types.passed f hf (some σ.truth, sp.exprTy f pos c) ?_ _ rfl
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  have tested : conditionOf pos s0.stmt = some (pos, c) := by
    unfold conditionOf
    rw [ite_eq_left test, expr]
    rfl
  show (some σ.truth, sp.exprTy f pos c) ∈
    (conditionOf pos s0.stmt).toList.map fun (at_, c) => (some σ.truth, sp.exprTy f at_ c)
  rw [tested]
  exact List.mem_singleton.2 rfl

omit whole in
/-- A delivered value has the type the source gives the binding it goes to. -/
theorem delivered_given {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (kind : s0.stmt.prod = "give_stmt") {q : SPos} {x : String} (init : enclosingInit f.body pos = some (q, x))
    {e : Tree} (expr : s0.stmt.kids.find? (·.prod == "expr") = some e) : (sp.exprTy f pos e).isSome = true := by
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨_, typed, _⟩ := map.toMapGiven.binding here stands (b := binderName x q) (ty := sp.exprTy f pos e) (by
    unfold introduced
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    simp [kind, init, expr])
  rw [typed]
  rfl

end Typed

/-! ## The way from a test to a row of its own -/

/-- A statement that is no counted loop and no delivery goes to a phase of an
edge of its own with every binding in scope. -/
theorem choice_quiet {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (loops : s0.stmt.prod ≠ "for_stmt") (gives : s0.stmt.prod ≠ "give_stmt") (k : Nat) :
    leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] = [] := by
  obtain ⟨pi, info, stmt⟩ : ∃ pi, posInfo fn pos = some pi ∧ pi.stmt = s0.stmt := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl⟩
  have far : ∀ n, n < 20 → ¬ (leavePhase k == n) = true := by
    intro n lt eq
    have eq := eq_of_beq eq
    unfold leavePhase at eq
    omega
  have late : leavePhase 0 ≤ leavePhase k := by
    unfold leavePhase
    omega
  have first : pointScopeBy posInfo fn pos 0 = pi.here := by
    unfold pointScopeBy
    rw [ite_eq_right (show ¬ leavePhase 0 ≤ 0 by decide), info]
    rfl
  have second : ∃ entered, pointScopeBy posInfo fn pos (leavePhase k) = entered ++
      pi.here.drop (if (valueForm? pi.stmt).isSome then (bindsAfter pi.stmt).length else 0) := by
    unfold pointScopeBy
    rw [ite_eq_left late, info]
    dsimp only
    have other : ¬ (pi.stmt.prod == "for_stmt") = true := by
      rw [stmt]
      exact fun is => loops (eq_of_beq is)
    rw [ite_eq_right other]
    exact ⟨_, rfl⟩
  obtain ⟨entered, second⟩ := second
  have subset : ∀ (xs ys : List String), (∀ x ∈ xs, x ∈ ys) → xs.filter (fun b => !ys.contains b) = [] := by
    intro xs ys sub
    refine List.filter_eq_nil_iff.2 fun x mem => ?_
    simp [sub x mem]
  unfold leavingRootsBy
  rw [first, second, info]
  dsimp only
  rw [ite_eq_right (far 0 (by omega)), ite_eq_right (show ¬ leavePhase 0 ≤ 0 by decide)]
  rw [ite_eq_right (show ¬ (pos == pos && (0 == 0 && leavePhase k == 1 || 0 == 12)) = true by
    intro both
    rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 both).2 with one | twelve
    · exact far 1 (by omega) (Bool.and_eq_true_iff.1 one).2
    · exact absurd twelve (by decide))]
  refine subset _ _ fun x mem => List.mem_append_right _ ?_
  rw [List.nil_append] at mem
  cases value : (valueForm? pi.stmt).isSome with
  | true =>
    rw [value, ite_eq_left (Bool.or_true _)] at mem
    rw [ite_eq_left (rfl : true = true)]
    exact mem
  | false =>
    rw [value, ite_eq_right (show ¬ (pos == pos && leavePhase k == 12 || false) = true by
      intro both
      rcases Bool.or_eq_true_iff.1 both with both | none_
      · exact far 12 (by omega) (Bool.and_eq_true_iff.1 both).2
      · cases none_)] at mem
    rw [ite_eq_right Bool.false_ne_true]
    rw [ite_eq_right (show ¬ (pi.stmt.prod == "give_stmt") = true by
      rw [stmt]
      exact fun is => gives (eq_of_beq is))] at mem
    exact mem

/-- A test goes to a phase of its own with every binding in scope. -/
theorem test_quiet {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (test : s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) (k : Nat) :
    leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] = [] := by
  have apart : ∀ kind, kind ≠ "if_stmt" → kind ≠ "let_stmt" → s0.stmt.prod ≠ kind := by
    intro kind one two is
    rcases test with test | test
    · exact one (is.symm.trans test)
    · unfold valueForm? at test
      split at test
      · next eq => exact two (is.symm.trans (eq_of_beq eq))
      · cases test
  exact choice_quiet stands (apart _ (by decide) (by decide)) (apart _ (by decide) (by decide)) k

end FormsProof

end Kernel
