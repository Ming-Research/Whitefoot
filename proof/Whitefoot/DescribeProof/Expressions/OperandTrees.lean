module

import all Init.Data.String.Defs
public import Whitefoot.DescribeProof.RootTypes.Backed

/-!
# The operands of an expression the reading types (part L8, #2182)

An expression that applies a row of the operation table, constructs a value or
exchanges two places has atoms for operands (`operandsOf`). Where the reading
types the expression it types each of them, at the same position
(`operands_typed`). At the second row of a statement that moves a part the
expression is one over the held values, and the tree the source wrote for it
(`PartMove.written`) applies the same row at the trees of the same operands
(`applied_back`), so the types the reading gives are those by which the row's
value is one of the expression's type (`row_result`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open DeliveryProof (Desc kid_ref production_mem inv_seqCons)
open RootTypes

/-! ## The trees that hold no atom -/

/-- The nodes that name a type, a function or an operator. They hold no atom. -/
def nameNodes : List String :=
  ["callee", "callee_path", "compare_op", "const", "function_arg", "infix_op", "pack_use", "targ", "targs", "truth_row",
    "type", "type_path"]

theorem nameNodes_closed : ∀ p ∈ grammar, p.name ∈ nameNodes → ∀ r ∈ DeliveryProof.refsE p.rhs, r ∈ nameNodes := by
  decide +kernel

theorem no_atom_below {u t : Tree} (h : Desc u t) :
    Each RootTypes.Derived t → (t.prod ∈ nameNodes ∨ ∃ w, t = .leaf w) → u.prod ≠ "atom" := by
  induction h with
  | refl =>
    intro _ is e
    rcases is with is | ⟨w, rfl⟩
    · rw [e] at is
      exact absurd is (by decide)
    · exact absurd e (by simp [Tree.prod])
  | kid hk _ ih =>
    rename_i k p ks _
    intro derived is
    rcases is with is | ⟨w, e⟩
    · refine ih (Each.kid (t := .node p ks) derived hk) ?_
      cases k with
      | leaf w => exact .inr ⟨w, rfl⟩
      | node q l =>
        obtain ⟨pr, hp, shape⟩ := derived.self
        have hm := production_mem hp
        exact .inl (nameNodes_closed pr hm.1 (by rw [hm.2]; exact is) q (kid_ref shape hk))
    · cases e

section Back

variable {m : PartMove} (atoms : HeldAtoms m.held)
include atoms

/-- A tree whose written tree has no atom is written as it is. -/
theorem written_atomless : ∀ t : Tree, (∀ u, Desc u (m.written t) → u.prod ≠ "atom") → m.written t = t
  | .leaf t, _ => written_leaf t
  | .node p ks, no => by
    cases whole : movedWhole? p ks with
    | some x => exact absurd ((written_prod atoms (.node p ks)).trans (moved_whole whole).1) (no _ (.refl _))
    | none =>
      by_cases callee : p = "callee"
      · rw [callee]
        exact written_callee ks
      · have kept := written_kept (m := m) whole callee
        rw [kept] at no ⊢
        have same : ks.map m.written = ks.map id := List.map_congr_left fun k hk =>
          written_atomless k fun u hu => no u (.kid (List.mem_map.2 ⟨k, hk, rfl⟩) hu)
        rw [same, List.map_id]
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ ks›
  simp only [Tree.node.sizeOf_spec]
  omega

theorem written_name {t : Tree} (derived : Each RootTypes.Derived (m.written t))
    (is : t.prod ∈ nameNodes) : m.written t = t :=
  written_atomless atoms t fun _ below => no_atom_below below derived (.inl (by rw [written_prod atoms]; exact is))

/-! ## The operands a call writes -/

/-- The argument an initializer of a field or a parameter writes. -/
def initArg (f : Tree) : Option (Option String × Tree) :=
  match f.kids with
  | [.leaf n, _, a] => some (some n.text, a)
  | _ => none

omit atoms in
theorem args_atoms {ck as : List Tree}
    (h : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = some (.node "atom_list" as)) :
    callArgs ck = (as.filter (·.prod == "atom")).map fun a => (none, a) := by
  unfold callArgs
  rw [h] <;> rfl

omit atoms in
theorem args_inits {ck fs : List Tree}
    (h : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = some (.node "fieldinit_list" fs)) :
    callArgs ck = (fs.filter (·.prod == "fieldinit")).filterMap initArg := by
  unfold callArgs
  rw [h] <;> rfl

omit atoms in
theorem args_none {ck : List Tree}
    (h : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = none) : callArgs ck = [] := by
  unfold callArgs
  rw [h] <;> rfl

theorem init_back {f : Tree} (is : f.prod = "fieldinit") :
    initArg (m.written f) = (initArg f).map fun p => (p.1, m.written p.2) := by
  unfold initArg
  rw [kids_back (m := m) (k := f) (by rw [is]; decide) (by rw [is]; decide)]
  generalize f.kids = ks
  cases ks with
  | nil => rfl
  | cons x rest =>
    cases x with
    | leaf n =>
      rw [List.map_cons, written_leaf]
      rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> rfl
    | node p l =>
      obtain ⟨q, l', e⟩ := node_back atoms p l
      rw [List.map_cons, e]
      rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> rfl

theorem inits_back : ∀ fs : List Tree, (∀ f ∈ fs, f.prod = "fieldinit") →
    (fs.map m.written).filterMap initArg = (fs.filterMap initArg).map fun p => (p.1, m.written p.2)
  | [], _ => rfl
  | f :: fs, is => by
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, init_back atoms (is f List.mem_cons_self),
      inits_back fs fun x hx => is x (List.mem_cons_of_mem _ hx)]
    cases initArg f <;> rfl

theorem args_back (ck : List Tree) :
    callArgs (ck.map m.written) = (callArgs ck).map fun p => (p.1, m.written p.2) := by
  have found : ∀ ks : List Tree,
      (ks.map m.written).find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") =
        (ks.find? fun k => k.prod == "atom_list" || k.prod == "fieldinit_list").map m.written := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons, written_prod atoms, ih]
      cases k.prod == "atom_list" || k.prod == "fieldinit_list" <;> rfl
  have found := found ck
  cases h : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") with
  | none =>
    rw [h] at found
    rw [args_none h, args_none found]
    rfl
  | some k =>
    rw [h] at found
    have is : (k.prod == "atom_list" || k.prod == "fieldinit_list") = true := by
      have is := List.find?_some h
      exact is
    rcases Bool.or_eq_true_iff.1 is with is | is
    · obtain ⟨as, rfl⟩ := node_of (eq_of_beq is) (by decide)
      rw [Option.map_some, written_node (p := "atom_list") (by decide) (by decide)] at found
      rw [args_atoms h, args_atoms found, filter_back atoms, List.map_map, List.map_map]
      rfl
    · obtain ⟨fs, rfl⟩ := node_of (eq_of_beq is) (by decide)
      rw [Option.map_some, written_node (p := "fieldinit_list") (by decide) (by decide)] at found
      rw [args_inits h, args_inits found, filter_back atoms]
      exact inits_back atoms _ fun f hf => eq_of_beq (List.mem_filter.1 hf).2

theorem targs_back {ck : List Tree} (derived : ∀ k ∈ ck.map m.written, Each RootTypes.Derived k) :
    callTargs (ck.map m.written) = callTargs ck := by
  unfold callTargs
  rw [find_back atoms]
  cases h : ck.find? (·.prod == "targs") with
  | none => rfl
  | some ta =>
    have same : m.written ta = ta :=
      written_name atoms (derived _ (List.mem_map.2 ⟨ta, List.mem_of_find?_eq_some h, rfl⟩))
        (by rw [found_prod h]; decide)
    rw [Option.map_some, same]

/-! ## The row an expression applies -/

omit atoms in
theorem infix_operator {o b : Tree} (h : RootTypes.Derived (.node "infix_tail" [o, b])) :
    ∃ q ks, (q = "infix_op" ∨ q = "compare_op") ∧ o = .node q ks := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.alt [.r "infix_op", .r "compare_op"], .r "atom"] :=
    DeliveryProof.rhs_of (n := "infix_tail") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, h1, _⟩ := inv_seqCons shape
  cases h1 with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨ks, rfl⟩ := ref_one shape
      exact ⟨_, ks, .inl rfl, (List.cons.inj e).1⟩
    · obtain ⟨ks, rfl⟩ := ref_one shape
      exact ⟨_, ks, .inr rfl, (List.cons.inj e).1⟩

omit atoms in
theorem truth_operator {o : Tree} {rest : List Tree} (h : RootTypes.Derived (.node "truth_apply" (o :: rest))) :
    ∃ ks, o = .node "truth_row" ks := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.r "truth_row", .k "(", .r "atom", .opt (.seq [.k ",", .r "atom"]), .k ")"] :=
    DeliveryProof.rhs_of (n := "truth_apply") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, h1, _⟩ := inv_seqCons shape
  obtain ⟨ks, rfl⟩ := ref_one h1
  exact ⟨ks, (List.cons.inj e).1⟩

/-- The spellings of the rows an expression applies without a call. -/
def rowSpellings : List (List String) :=
  [["+", "+wrap", "+defined", "+checked", "+sat", "-", "-wrap", "-defined", "-checked", "-sat", "*", "*wrap", "*defined",
      "*checked", "*sat", "/", "/defined", "/checked", "%", "%defined", "%checked"],
    ["==", "!=", "<", "<=", ">", ">="], ["band", "bor", "bxor", "bnot"]]

omit atoms in
theorem spellings_read : ∀ ws ∈ rowSpellings, ∀ w ∈ ws, rowKeyParts w = (w, []) := by decide +kernel

omit atoms in
/-- The key of a row an operator or a truth row names reads back as the name. -/
theorem spelled_key {n : String} {ws : List String} (listed : ws ∈ rowSpellings)
    (is : DeliveryProof.rhsIs n (.alt (ws.map Ebnf.k)) = true) {l : List Tree} (h : RootTypes.Derived (.node n l)) :
    rowKeyParts (rowKeyOf (String.join ((Tree.node n l).tokens.map (·.text))) []) =
      (rowKeyOf (String.join ((Tree.node n l).tokens.map (·.text))) [], []) := by
  obtain ⟨pr, hp, shape⟩ := h
  rw [DeliveryProof.rhs_of is hp] at shape
  cases shape with
  | alt mem shape =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
    have shape : Shapes (.term (.fixed w)) l := shape
    cases shape with
    | @term _ t sat =>
      have text : t.text = w := eq_of_beq (show (t.text == w) = true from sat)
      have key : rowKeyOf (String.join ((Tree.node n [.leaf t]).tokens.map (·.text))) [] = w := by
        rw [← text]
        show String.join [t.text] = t.text
        simp [String.join]
      rw [key]
      exact spellings_read ws listed w hw

omit atoms in
/-- The key of a row an expression applies without a call reads back. -/
theorem applied_key {prm : RowParams} {src : Source} {ks : List Tree}
    (derived : ∀ k ∈ ks, k.prod ∈ exprNames → Each RootTypes.Derived k) {r : String} {args : List Tree}
    (h : rowApplied prm src (.node "expr" ks) = some (r, args)) :
    (∃ ck, ks = [.node "call" ck]) ∨ rowKeyParts r = (r, []) := by
  unfold rowApplied at h
  dsimp only at h
  split at h
  · next a op b hk =>
    have hk : ks = [a, .node "infix_tail" [op, b]] := hk
    subst hk
    cases h
    have tail := derived (.node "infix_tail" [op, b]) (List.mem_cons_of_mem _ List.mem_cons_self)
      (show "infix_tail" ∈ exprNames by decide)
    have here : RootTypes.Derived op := (tail.kid List.mem_cons_self).self
    obtain ⟨q, l, named, rfl⟩ := infix_operator tail.self
    rcases named with rfl | rfl
    · exact .inr (spelled_key (ws := rowSpellings[0]) List.mem_cons_self (by decide +kernel) here)
    · exact .inr (spelled_key (ws := rowSpellings[1]) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide +kernel)
        here)
  · next row rest hk =>
    have hk : ks = [.node "truth_apply" (row :: rest)] := hk
    subst hk
    cases h
    have node := derived (.node "truth_apply" (row :: rest)) List.mem_cons_self
      (show "truth_apply" ∈ exprNames by decide)
    have here : RootTypes.Derived row := (node.kid List.mem_cons_self).self
    obtain ⟨l, rfl⟩ := truth_operator node.self
    exact .inr (spelled_key (ws := rowSpellings[2])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide +kernel) here)
  · next ck hk => exact .inl ⟨ck, hk⟩
  · cases h

/-- The tree the source wrote for an expression applies the row the expression
applies, at the trees it wrote for the operands. -/
theorem applied_back {prm : RowParams} {src : Source} {e : Tree} (is : e.prod = "expr")
    (derived : ∀ k ∈ (m.written e).kids, k.prod ∈ exprNames → Each RootTypes.Derived k) {r : String} {args : List Tree}
    (h : rowApplied prm src e = some (r, args)) : rowApplied prm src (m.written e) = some (r, args.map m.written) := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have whole : m.written (.node "expr" ks) = .node "expr" (ks.map m.written) := written_node (by decide) (by decide)
  rw [whole] at derived ⊢
  unfold rowApplied at h
  dsimp only at h
  split at h
  · next a op b hk =>
    have hk : ks = [a, .node "infix_tail" [op, b]] := hk
    subst hk
    cases h
    have tail : m.written (.node "infix_tail" [op, b]) = .node "infix_tail" [m.written op, m.written b] :=
      written_node (by decide) (by decide)
    have below := derived (.node "infix_tail" [m.written op, m.written b])
      (by rw [← tail]; exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      (show "infix_tail" ∈ exprNames by decide)
    have same : m.written op = op := by
      refine written_name atoms (below.kid List.mem_cons_self) ?_
      obtain ⟨q, l, named, shape⟩ := infix_operator below.self
      rw [← written_prod atoms, shape]
      rcases named with rfl | rfl
      · show "infix_op" ∈ nameNodes
        decide
      · show "compare_op" ∈ nameNodes
        decide
    show rowApplied prm src (.node "expr" [m.written a, m.written (.node "infix_tail" [op, b])]) =
      some (_, [m.written a, m.written b])
    rw [tail, same]
    rfl
  · next row rest hk =>
    have hk : ks = [.node "truth_apply" (row :: rest)] := hk
    subst hk
    cases h
    have node : m.written (.node "truth_apply" (row :: rest)) =
        .node "truth_apply" (m.written row :: rest.map m.written) := written_node (by decide) (by decide)
    have below := derived (.node "truth_apply" (m.written row :: rest.map m.written))
      (by rw [← node]; exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩) (show "truth_apply" ∈ exprNames by decide)
    have same : m.written row = row := by
      refine written_name atoms (below.kid List.mem_cons_self) ?_
      obtain ⟨l, shape⟩ := truth_operator below.self
      rw [← written_prod atoms, shape]
      show "truth_row" ∈ nameNodes
      decide
    show rowApplied prm src (.node "expr" [m.written (.node "truth_apply" (row :: rest))]) =
      some (_, (rest.filter (·.prod == "atom")).map m.written)
    rw [node, same, ← filter_back atoms]
    rfl
  · next ck hk =>
    have hk : ks = [.node "call" ck] := hk
    subst hk
    split at h
    · next row target =>
      cases h
      have node : m.written (.node "call" ck) = .node "call" (ck.map m.written) :=
        written_node (by decide) (by decide)
      have below := derived (.node "call" (ck.map m.written))
        (by rw [← node]; exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩) (show "call" ∈ exprNames by decide)
      have resolves := (resolve_written (prm := prm) (src := src) atoms ck).trans target
      show rowApplied prm src (.node "expr" [m.written (.node "call" ck)]) =
        some (_, ((callArgs ck).map (·.2)).map m.written)
      rw [node]
      show (match resolveCall prm src (.node "call" (ck.map m.written)) with
        | .operation row =>
          some (rowKeyOf row (callTargs (ck.map m.written)), (callArgs (ck.map m.written)).map Prod.snd)
        | _ => none) = _
      rw [resolves]
      show some (rowKeyOf row (callTargs (ck.map m.written)), (callArgs (ck.map m.written)).map (·.2)) = _
      rw [targs_back atoms fun k hk => below.kid hk, args_back atoms, List.map_map, List.map_map]
      rfl
    · cases h
  · cases h

end Back

/-! ## What the reading types -/

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {f : SourceFn} {q : SPos}

/-- The trees typed at one position are those of one tree, whose own nodes of
an expression a record derives. -/
theorem typed_within (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {e : Tree}
    (mem : (q, e) ∈ typedExprs f) :
    ∃ s, Within s ∧ e ∈ typedTrees s ∧ ∀ e' ∈ typedTrees s, (q, e') ∈ typedExprs f := by
  unfold typedExprs statementsOf at mem
  obtain ⟨⟨pos, s⟩, hs, mem⟩ := List.mem_flatMap.1 mem
  have all : ∀ y ∈ (typedTrees (beforeGuard s)).map (pos, ·) ++
      (atomicGuard? s).toList.flatMap fun g => (typedTrees g).map (pos ++ [0, 0], ·), y ∈ typedExprs f := fun y hy => by
    unfold typedExprs statementsOf
    exact List.mem_flatMap.2 ⟨_, hs, hy⟩
  obtain ⟨_, _, at_⟩ := List.mem_filterMap.1 hs
  obtain ⟨_, at_, eq⟩ := Option.map_eq_some_iff.1 at_
  cases eq
  have here := stmt_derived reads hf at_
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨e', he, eq⟩ := List.mem_map.1 mem
    cases eq
    refine ⟨beforeGuard s, ⟨before_small here, fun x own named => ?_⟩, he,
      fun e he => all _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩))⟩
    by_cases expr : s.stmt.prod ∈ exprNames
    · have apart : ∀ n ∈ exprNames, n ≠ "" ∧ n ∉ guardNames := by decide
      rw [Listed.no_guard (apart _ expr).1 (no_when here (apart _ expr).2)] at own
      exact here.below (own_desc own)
    · have below := own_desc own
      unfold beforeGuard at below
      cases below with
      | refl => exact absurd named expr
      | kid hk below =>
        have hk := (List.takeWhile_sublist _).subset hk
        exact (here.kid hk).below below
  · obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e', he, eq⟩ := List.mem_map.1 mem
    cases eq
    exact ⟨g, (root_of (here.kid (guard_kid (Option.mem_toList.1 hg)))).within, he, fun e he => all _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨e, he, rfl⟩⟩))⟩

/-- An expression the reading types that is no atom is one of the tree's own. -/
theorem typed_sourced (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {ks : List Tree}
    (mem : (q, .node "expr" ks) ∈ typedExprs f) (other : ∀ ak, ks ≠ [.node "atom" ak]) :
    ∃ s, Within s ∧ Sourced s (.node "expr" ks) ∧ ∀ e' ∈ typedTrees s, (q, e') ∈ typedExprs f := by
  obtain ⟨s, W, he, all⟩ := typed_within reads hf mem
  refine ⟨s, W, ?_, all⟩
  unfold typedTrees at he
  dsimp only at he
  simp only [List.mem_append] at he
  rcases he with ((((he | he) | he) | he) | he) | he
  · have own := (List.mem_filter.1 he).1
    exact sourced_within W own (W.derived _ own (show "expr" ∈ exprNames by decide)).self
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" [n] = .node "expr" ks := e
    cases e
    exact sourced_call (List.mem_filter.1 hn).1
  · obtain ⟨p, _, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" _ = .node "expr" ks := e
    cases e
    exact (other _ rfl).elim
  · obtain ⟨p, _, e⟩ := List.mem_map.1 he
    have e : Tree.node "expr" _ = .node "expr" ks := e
    cases e
    exact (other _ rfl).elim
  · obtain ⟨_, _, h⟩ := List.mem_filterMap.1 he
    obtain ⟨run, _, e⟩ := Option.map_eq_some_iff.1 h
    have e : Tree.node "expr" _ = .node "expr" ks := e
    cases e
    exact (other _ rfl).elim
  · obtain ⟨_, _, one⟩ := List.mem_flatMap.1 he
    rcases List.mem_cons.1 one with e | one
    · have e : Tree.node "expr" ks = .node "expr" [_] := e
      cases e
      exact (other _ rfl).elim
    · have e : Tree.node "expr" ks = .node "expr" [_] := List.mem_singleton.1 one
      cases e
      exact (other _ rfl).elim

/-- The operands of an expression the reading types are atoms, and it types each
of them. -/
theorem operands_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {e : Tree}
    (mem : (q, e) ∈ typedExprs f) : ∀ a ∈ operandsOf e, a.prod = "atom" ∧ (q, atomExpr a) ∈ typedExprs f := by
  have is : e.prod = "expr" := typed_prod _ mem
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  intro a ha
  by_cases single : ∃ ak, ks = [.node "atom" ak]
  · obtain ⟨ak, rfl⟩ := single
    have ha : a ∈ [Tree.node "atom" ak] := ha
    cases List.mem_singleton.1 ha
    exact ⟨rfl, mem⟩
  · obtain ⟨s, W, S, all⟩ := typed_sourced reads hf mem fun ak is => single ⟨ak, is⟩
    obtain ⟨own, is⟩ := operands_within W S a ha
    exact ⟨is, all _ (Listed.trees_atom own (.inl is))⟩

/-- What a statement's walks read by is the source's: the types at the position
of the tree the source wrote for theirs, and the types of literals. -/
theorem reading_written (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp src f pt) :
    ∃ m : PartMove, HeldAtoms m.held ∧ (∀ e, written e = m.written e) ∧
      (∀ e, rd.exprTy e = sp.exprTy f q (m.written e)) ∧ rd.litTy = sp.litTy := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s0 hs =>
    have own : ∀ e, (PartMove.mk [] [] s0).written e = e := written_none rfl
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact ⟨⟨[], [], s0⟩, .nil, fun e => (own e).symm, fun e => (congrArg (sp.exprTy f _) (own e)).symm, rfl⟩
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, hm, is⟩ := List.mem_map.1 listed
        cases is
        have all := held_reads (body_derived reads hf) hs hm
        exact ⟨mv, fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, fun _ => rfl, fun _ => rfl, rfl⟩
      · split at listed
        · cases List.mem_singleton.1 listed
          exact ⟨⟨[], [], s0⟩, .nil, fun e => (own e).symm, fun e => (congrArg (sp.exprTy f _) (own e)).symm, rfl⟩
        · cases listed

/-- The operands of an expression over held values are atoms, and the reading
types the tree the source wrote for each; the row's value at operands of the
types it gives them is of the type it gives the expression; and the row's key
reads back, as the row alone where no call names it, and as the row and the type
arguments the call writes where one does. No operand borrows a place. -/
theorem applied_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {rd : ActReads σ} {written : Tree → Tree}
    (reading : ∃ m : PartMove, HeldAtoms m.held ∧ (∀ e, written e = m.written e) ∧
      (∀ e, rd.exprTy e = sp.exprTy f q (m.written e)) ∧ rd.litTy = sp.litTy) {e : Tree}
    (mem : (q, written e) ∈ typedExprs f) {r : String} {args : List Tree}
    (applied : rowApplied prm src e = some (r, args)) :
    (∀ a ∈ args, a.prod = "atom" ∧ (q, written (atomExpr a)) ∈ typedExprs f) ∧
      (∀ (ty : σ.Ty) (ts : List σ.Ty) (ws : List Owned) (w : Owned), rd.exprTy e = some ty →
        args.map (fun a => rd.exprTy (atomExpr a)) = ts.map some → TypedAs σ ts ws → σ.apply r ws = some w →
          σ.typed w ty = true) ∧
      ((∃ ck, e.kids = [.node "call" ck]) ∨ rowKeyParts r = (r, [])) ∧
      (∀ ck row, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .operation row →
        rowKeyParts (rowKeyOf row (callTargs ck)) = (row, callTargs ck)) ∧
      ∀ a ∈ args, borrowedOutright (written (atomExpr a)) = none := by
  obtain ⟨m, atoms, back, types, _⟩ := reading
  rw [back] at mem
  have is' : (m.written e).prod = "expr" := typed_prod _ mem
  obtain ⟨ks, shape⟩ := node_of is' (by decide)
  have is : e.prod = "expr" := (written_prod atoms e).symm.trans is'
  have other : ∀ ak, ks ≠ [.node "atom" ak] := by
    rintro ak rfl
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    rw [written_node (by decide) (by decide)] at shape
    have shape : l.map m.written = [.node "atom" ak] := (Tree.node.inj shape).2
    obtain ⟨k, rfl, one⟩ := List.map_eq_singleton_iff.1 shape
    have is : k.prod = "atom" := by rw [← written_prod atoms, one] <;> rfl
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    have applied : (none : Option (String × List Tree)) = some (r, args) := applied
    cases applied
  rw [shape] at mem
  obtain ⟨s, W, S, _⟩ := typed_sourced reads hf mem other
  have applied' := applied_back atoms is (fun k hk named => by
    rw [shape] at hk
    exact W.derived _ (S.own k hk named) named) applied
  have key : (∃ ck, e.kids = [.node "call" ck]) ∨ rowKeyParts r = (r, []) := by
    rw [shape] at applied'
    refine (applied_key (fun k hk named => W.derived _ (S.own k hk named) named) applied').imp_left ?_
    rintro ⟨ck, rfl⟩
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    rw [written_node (by decide) (by decide)] at shape
    have shape : l.map m.written = [.node "call" ck] := (Tree.node.inj shape).2
    obtain ⟨k, rfl, one⟩ := List.map_eq_singleton_iff.1 shape
    have is : k.prod = "call" := by rw [← written_prod atoms, one] <;> rfl
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    exact ⟨l, rfl⟩
  have called : ∀ ck row, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .operation row →
      rowKeyParts (rowKeyOf row (callTargs ck)) = (row, callTargs ck) := by
    intro ck row kids target
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    have kids : l = [.node "call" ck] := kids
    subst kids
    rw [written_node (by decide) (by decide)] at shape
    have shape : [m.written (.node "call" ck)] = ks := (Tree.node.inj shape).2
    rw [written_node (by decide) (by decide)] at shape
    subst shape
    have named : "call" ∈ exprNames := by decide
    have below := W.derived _ (S.own (.node "call" (ck.map m.written)) List.mem_cons_self named) named
    have read := reads.rowKeys f hf _ mem _ row rfl ((resolve_written (prm := prm) (src := src) atoms ck).trans target)
    rw [targs_back atoms fun k hk => below.kid hk] at read
    exact read
  rw [← shape] at mem
  refine ⟨?_, ?_, key, called, fun a ha => ?_⟩
  rotate_right
  · rw [back, written_expr]
    refine reads.borrows f hf _ mem (m.written a) ?_
    have listed : ∀ {e : Tree} {args : List Tree}, rowApplied prm src e = some (r, args) →
        valueOperands prm src e = args := by
      intro e args h
      unfold rowApplied at h
      dsimp only at h
      unfold valueOperands
      split at h
      · next hk =>
        cases h
        simp only
      · next hk =>
        cases h
        simp only
      · next hk =>
        split at h
        · next target =>
          cases h
          simp only [target]
        · cases h
      · cases h
    show m.written a ∈ valueOperands prm src (m.written e)
    rw [listed applied']
    exact List.mem_map.2 ⟨a, ha, rfl⟩
  · intro a ha
    have operands : ∀ {e : Tree} {args : List Tree}, rowApplied prm src e = some (r, args) → operandsOf e = args := by
      intro e args h
      unfold rowApplied at h
      dsimp only at h
      unfold operandsOf
      split at h
      · next hk =>
        cases h
        simp only [hk]
      · next hk =>
        cases h
        simp only [hk]
      · next hk =>
        split at h
        · cases h
          simp only [hk]
        · cases h
      · cases h
    obtain ⟨atom, typed⟩ := operands_typed reads hf mem (m.written a)
      (by rw [operands applied']; exact List.mem_map.2 ⟨a, ha, rfl⟩)
    refine ⟨(written_prod atoms a).symm.trans atom, ?_⟩
    rw [back, written_expr]
    exact typed
  · intro ty ts ws w given operands typed gives
    refine reads.types.rows f hf _ mem r _ ty ts ws w applied' ((types e).symm.trans given) ?_ typed gives
    rw [← operands, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show sp.exprTy f q (atomExpr (m.written a)) = rd.exprTy (atomExpr a)
    rw [types, written_expr]

end Reading

end DescribeProof
end Kernel
