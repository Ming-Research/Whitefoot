module

public import Whitefoot.DescribeProof.RootTypes.Rowed
public import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# What a row's statement binds (part L8, #2124)

The second row of a statement that moves a part carries out the statement with
the values it moves in the place of their expressions (`rowStmt`). It binds what
the statement in the source does, after it and in its blocks, and has the same
arms and as many blocks (`row_binds`). A value conditional has two blocks or
more (`value_if_blocks`), so each of its tests goes on into a block.
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open RootTypes
open _root_.Kernel.DescribeProof.Formed (partMove_prod)

/-! ## Expressions put in the place of others -/

theorem refill_none (is : Tree → Bool) : ∀ ks : List Tree, refill is ks [] = ks
  | [] => by simp only [refill]
  | _ :: _ => by simp only [refill]

theorem refill_nil (is : Tree → Bool) : ∀ es : List Tree, refill is [] es = []
  | [] => by simp only [refill]
  | _ :: _ => by simp only [refill]

/-- The first of the trees stays, or is one of those put in its place. -/
theorem refill_cons (is : Tree → Bool) (k : Tree) (ks es : List Tree) :
    ∃ k' es', refill is (k :: ks) es = k' :: refill is ks es' ∧
    (∀ e ∈ es', e ∈ es) ∧ (k' = k ∨ is k = true ∧ k' ∈ es) := by
  cases es with
  | nil => exact ⟨k, [], by rw [refill_none, refill_none], fun _ h => h, .inl rfl⟩
  | cons e es =>
    cases here : is k with
    | true =>
      refine ⟨e, es, ?_, fun _ h => List.mem_cons_of_mem _ h, .inr ⟨rfl, List.mem_cons_self⟩⟩
      simp only [refill, here, ↓reduceIte]
    | false =>
      refine ⟨k, e :: es, ?_, fun _ h => h, .inl rfl⟩
      simp only [refill, here, Bool.false_eq_true, ↓reduceIte]

theorem refill_find {is q : Tree → Bool} (off : ∀ k, is k = true → q k = false) : ∀ (ks es : List Tree),
    (∀ e ∈ es, q e = false) → (refill is ks es).find? q = ks.find? q
  | [], es, _ => by rw [refill_nil]
  | k :: ks, es, none_ => by
    obtain ⟨k', es', eq, sub, what⟩ := refill_cons is k ks es
    rw [eq, List.find?_cons, List.find?_cons, refill_find off ks es' fun e mem => none_ e (sub e mem)]
    rcases what with rfl | ⟨here, mem⟩
    · rfl
    · rw [none_ k' mem, off k here]

theorem refill_filter {is q : Tree → Bool} (off : ∀ k, is k = true → q k = false) : ∀ (ks es : List Tree),
    (∀ e ∈ es, q e = false) → (refill is ks es).filter q = ks.filter q
  | [], es, _ => by rw [refill_nil]
  | k :: ks, es, none_ => by
    obtain ⟨k', es', eq, sub, what⟩ := refill_cons is k ks es
    rw [eq, List.filter_cons, List.filter_cons, refill_filter off ks es' fun e mem => none_ e (sub e mem)]
    rcases what with rfl | ⟨here, mem⟩
    · rfl
    · rw [none_ k' mem, off k here, ite_eq_right (by decide), ite_eq_right (by decide)]

def isExpr (t : Tree) : Bool := t.prod == "expr"

theorem refill_braced : ∀ (ks es : List Tree) (st st' : Option (List Tree)), (∀ e ∈ es, e.prod = "expr") →
    st.isSome = st'.isSome →
    (DeliveryProof.bbFrom st (refill isExpr ks es)).length = (DeliveryProof.bbFrom st' ks).length
  | [], es, st, st', _, _ => by
    rw [refill_nil]
    cases st <;> cases st' <;> simp [DeliveryProof.bbFrom]
  | k :: ks, es, st, st', all, same => by
    obtain ⟨k', es', eq, sub, what⟩ := refill_cons isExpr k ks es
    have all' : ∀ e ∈ es', e.prod = "expr" := fun e mem => all e (sub e mem)
    rw [eq]
    cases k with
    | leaf t =>
      obtain rfl : k' = .leaf t := what.elim id fun h => absurd h.1 (by show ¬ (("" : String) == "expr") = true; decide)
      cases st <;> cases st'
      · simp only [DeliveryProof.bbFrom]
        split
        · exact refill_braced ks es' _ _ all' rfl
        · exact refill_braced ks es' _ _ all' rfl
      · simp at same
      · simp at same
      · simp only [DeliveryProof.bbFrom]
        split
        · rw [List.length_cons, List.length_cons, refill_braced ks es' none none all' rfl]
        · exact refill_braced ks es' _ _ all' rfl
    | node p l =>
      obtain ⟨p', l', rfl⟩ : ∃ p' l', k' = .node p' l' := by
        rcases what with rfl | ⟨_, mem⟩
        · exact ⟨_, _, rfl⟩
        · obtain ⟨l', eq⟩ := node_of (all _ mem) (by decide)
          exact ⟨_, l', eq⟩
      cases st <;> cases st'
      · simp only [DeliveryProof.bbFrom]
        exact refill_braced ks es' _ _ all' rfl
      · simp at same
      · simp at same
      · simp only [DeliveryProof.bbFrom]
        exact refill_braced ks es' _ _ all' rfl

private theorem expr_apart {q : String} (ne : q ≠ "expr") (k : Tree) (h : isExpr k = true) : (k.prod == q) = false := by
  rw [eq_of_beq (show (k.prod == "expr") = true from h)]
  exact beq_eq_false_iff_ne.2 fun e => ne e.symm

private theorem expr_other {q : String} (ne : q ≠ "expr") {es : List Tree} (all : ∀ e ∈ es, e.prod = "expr") :
    ∀ e ∈ es, (e.prod == q) = false := fun e mem => by
  rw [all e mem]
  exact beq_eq_false_iff_ne.2 fun e => ne e.symm

theorem refill_arms {ks es : List Tree} (all : ∀ e ∈ es, e.prod = "expr") :
    (refill isExpr ks es).filter (·.prod == "arm") = ks.filter (·.prod == "arm") :=
  refill_filter (expr_apart (by decide)) ks es (expr_other (by decide) all)

theorem refill_blocks (p : String) {ks es : List Tree} (all : ∀ e ∈ es, e.prod = "expr") :
    (formBlocks (.node p (refill isExpr ks es))).length = (formBlocks (.node p ks)).length := by
  have found : (refill isExpr ks es).find? (fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if") =
      ks.find? fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if" := by
    refine refill_find (fun k h => ?_) ks es fun e mem => ?_
    · rw [expr_apart (by decide) k h, expr_apart (by decide) k h]
      rfl
    · rw [expr_other (q := "if_stmt") (by decide) all e mem, expr_other (q := "value_if") (by decide) all e mem]
      rfl
  have braced : (bracedBlocks (refill isExpr ks es)).length = (bracedBlocks ks).length := by
    rw [DeliveryProof.bracedBlocks_eq, DeliveryProof.bracedBlocks_eq]
    exact refill_braced ks es none none all rfl
  have cond : (match (refill isExpr ks es).find? (fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if") with
        | some c => bracedBlocks (refill isExpr ks es) ++ [[c]]
        | none => bracedBlocks (refill isExpr ks es)).length =
      (match ks.find? (fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if") with
        | some c => bracedBlocks ks ++ [[c]]
        | none => bracedBlocks ks).length := by
    rw [found]
    cases ks.find? fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if" with
    | none => exact braced
    | some c => rw [List.length_append, List.length_append, braced]
  have arms : ((refill isExpr ks es).filter (·.prod == "arm")).map (fun a => (bracedBlocks a.kids).headD []) =
      (ks.filter (·.prod == "arm")).map fun a => (bracedBlocks a.kids).headD [] := by rw [refill_arms all]
  by_cases test : p = "if_stmt" ∨ p = "value_if"
  · rcases test with rfl | rfl
    · exact cond
    · exact cond
  by_cases arm : p = "match_stmt" ∨ p = "value_match"
  · rcases arm with rfl | rfl
    · exact congrArg List.length arms
    · exact congrArg List.length arms
  by_cases one : p = "loop_stmt" ∨ p = "for_stmt" ∨ p = "atomic_stmt"
  · rcases one with rfl | rfl | rfl <;> rfl
  have none_ : ∀ l, formBlocks (.node p l) = [] := fun l => by
    unfold formBlocks
    split
    · next eq => exact absurd (.inl eq) test
    · next eq => exact absurd (.inr eq) test
    · next eq => exact absurd (.inl eq) arm
    · next eq => exact absurd (.inr eq) arm
    · next eq => exact absurd (.inl eq) one
    · next eq => exact absurd (.inr (.inl eq)) one
    · next eq => exact absurd (.inr (.inr eq)) one
    · rfl
  rw [none_, none_]

/-! ## A `let` whose parts are put in their places -/

/-- What `withRowExprs` puts for each part of a `let`. -/
def placed (es : List Tree) (k : Tree) : Tree :=
  if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
  else if letRights.contains k.prod then .node k.prod (refill isExpr k.kids es)
  else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
  else k

private theorem found_or {o : Option Tree} {k : Tree} {q : String} (is : ∀ x, o = some x → x.prod = q) (h : k.prod = q) :
    (o.getD k).prod = q := by
  cases o with
  | none => exact h
  | some x => exact is x rfl

private theorem placed_prod (es : List Tree) (k : Tree) : (placed es k).prod = k.prod := by
  unfold placed
  split
  · next is =>
    rw [eq_of_beq is]
    exact found_or (fun x h => found_prod h) (eq_of_beq is)
  · split
    · rfl
    · split
      · next is =>
        rw [eq_of_beq is]
        exact found_or (fun x h => found_prod h) (eq_of_beq is)
      · rfl

private theorem placed_leaf (es : List Tree) (t : Tok) : placed es (.leaf t) = .leaf t := by
  with_unfolding_all rfl

private theorem placed_bare (es l : List Tree) : placed es (.node "" l) = .node "" l := by
  with_unfolding_all rfl

private theorem placed_node {es : List Tree} {k : Tree} (node : k.prod ≠ "") : ∃ l, placed es k = .node k.prod l := by
  obtain ⟨l, eq⟩ := node_of (placed_prod es k) node
  exact ⟨l, eq⟩

private theorem placed_list {es : List Tree} {k : Tree} (is : k.prod = "fieldbind_list") : placed es k = k := by
  unfold placed
  rw [is, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem placed_find {es : List Tree} {q : Tree → Bool} (by_prod : ∀ a b : Tree, a.prod = b.prod → q a = q b) :
    ∀ ks : List Tree, (ks.map (placed es)).find? q = (ks.find? q).map (placed es)
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, by_prod _ k (placed_prod es k), placed_find by_prod ks]
    cases q k <;> rfl

def lowName (k : Tree) : Option String :=
  match k with
  | .leaf t => if t.shape == .lower then some t.text else none
  | .node _ _ => none

private theorem placed_name (es : List Tree) (k : Tree) : lowName (placed es k) = lowName k ∧
    (placed es k).isLeafOf ")" = k.isLeafOf ")" := by
  cases k with
  | leaf t => rw [placed_leaf]; exact ⟨rfl, rfl⟩
  | node p l =>
    cases h : placed es (.node p l) with
    | leaf t =>
      have is := placed_prod es (.node p l)
      rw [h] at is
      have empty : p = "" := is.symm
      subst empty
      rw [placed_bare] at h
      cases h
    | node p' l' => exact ⟨rfl, rfl⟩

private theorem placed_names (es : List Tree) : ∀ ks : List Tree,
    ((ks.map (placed es)).takeWhile fun k => !k.isLeafOf ")").filterMap lowName =
      (ks.takeWhile fun k => !k.isLeafOf ")").filterMap lowName
  | [] => rfl
  | k :: ks => by
    obtain ⟨name, ends⟩ := placed_name es k
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons, ends]
    cases k.isLeafOf ")" with
    | true => rfl
    | false =>
      show ((placed es k :: _).filterMap lowName) = (k :: _).filterMap lowName
      rw [List.filterMap_cons, List.filterMap_cons, name, placed_names es ks]

private theorem placed_form (es ks : List Tree) :
    formOf (.node "let_stmt" (ks.map (placed es))) = formOf (.node "let_stmt" ks) := by
  match ks with
  | [] => rfl
  | [_] => rfl
  | k :: .leaf t :: rest =>
    rw [List.map_cons, List.map_cons, placed_leaf] <;> rfl
  | k :: .node p l :: rest =>
    rw [List.map_cons, List.map_cons]
    by_cases empty : p = ""
    · subst empty
      rw [placed_bare] <;> rfl
    · obtain ⟨l', eq⟩ := placed_node (es := es) (k := .node p l) empty
      rw [eq]
      by_cases path : p = "type_path"
      · subst path
        rfl
      · simp [formOf, Tree.prod, path]

/-- The names a `let` binds after it, by its form. -/
private theorem let_after (ks : List Tree) : bindsAfter (.node "let_stmt" ks) =
    if (formOf (.node "let_stmt" ks)).any (·.2 == "tuple") = true then
      ((ks.drop 2).takeWhile fun k => !k.isLeafOf ")").filterMap lowName
    else if (formOf (.node "let_stmt" ks)).any (·.2 == "destructure") = true then
      match ks.find? (·.prod == "fieldbind_list") with
      | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
          match fb.kids with
          | [_, _, .leaf b] => some b.text
          | _ => none
      | none => []
    else match ks with
      | _ :: .leaf x :: _ => [x.text]
      | _ => [] := by
  have self : (Tree.node "let_stmt" ks).stmt = .node "let_stmt" ks :=
    stmt_same (show ("let_stmt" : String) ≠ "stmt" by decide)
  unfold bindsAfter
  rw [self]
  dsimp only
  rw [ite_eq_right (by show ¬ (("let_stmt" : String) != "let_stmt") = true; decide)]
  cases form : formOf (.node "let_stmt" ks) with
  | none => rfl
  | some o =>
    obtain ⟨k, kind⟩ := o
    by_cases tuple : kind = "tuple"
    · subst tuple
      rfl
    · by_cases apart : kind = "destructure"
      · subst apart
        rfl
      · have no : (kind == "tuple") = false := beq_eq_false_iff_ne.2 tuple
        have no' : (kind == "destructure") = false := beq_eq_false_iff_ne.2 apart
        simp only [Option.any_some, no, no', Bool.false_eq_true, ↓reduceIte]
        split
        · next eq =>
          cases eq
          exact absurd rfl tuple
        · next eq =>
          cases eq
          exact absurd rfl apart
        · rfl

private theorem placed_after (es ks : List Tree) :
    bindsAfter (.node "let_stmt" (ks.map (placed es))) = bindsAfter (.node "let_stmt" ks) := by
  rw [let_after, let_after, placed_form]
  split
  · rw [← List.map_drop, placed_names]
  · split
    · rw [placed_find (fun a b eq => by rw [eq]) ks]
      cases found : ks.find? (·.prod == "fieldbind_list") with
      | none => rfl
      | some fl =>
        rw [Option.map_some, placed_list (found_prod found)]
    · match ks with
      | [] => rfl
      | [_] => rfl
      | k :: .leaf t :: rest =>
        rw [List.map_cons, List.map_cons, placed_leaf]
      | k :: .node p l :: rest =>
        rw [List.map_cons, List.map_cons]
        cases h : placed es (.node p l) with
        | node p' l' => rfl
        | leaf t =>
          by_cases empty : p = ""
          · subst empty
            rw [placed_bare] at h
            cases h
          · obtain ⟨l', eq⟩ := placed_node (es := es) (k := .node p l) empty
            rw [h] at eq
            cases eq

private theorem placed_value (es ks : List Tree) :
    valueForm? (.node "let_stmt" (ks.map (placed es))) = (valueForm? (.node "let_stmt" ks)).map (placed es) := by
  unfold valueForm?
  rw [ite_eq_left (by show (("let_stmt" : String) == "let_stmt") = true; decide),
    ite_eq_left (by show (("let_stmt" : String) == "let_stmt") = true; decide)]
  exact placed_find (fun a b eq => by rw [eq]) ks

private theorem placed_arms (es : List Tree) : ∀ ks : List Tree,
    (ks.map (placed es)).filter (·.prod == "arm") = ks.filter (·.prod == "arm")
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, placed_prod, placed_arms es ks]
    cases here : k.prod == "arm" with
    | false => rfl
    | true =>
      have same : placed es k = k := by
        unfold placed
        rw [eq_of_beq here, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      rw [same]

/-! ## The statement a row carries out -/

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {s0 : Tree}

/-- What a row's statement `s` binds is what the statement `s0` binds. A call
alone has no arm. -/
structure SameBinds (s0 s : Tree) : Prop where
  self : s.stmt = s
  prod : s.prod = s0.stmt.prod
  after : bindsAfter s = bindsAfter s0
  arms : s.prod ≠ "expr_stmt" → armsOf s = armsOf s0
  blocks : (blocksOf s).length = (blocksOf s0).length
  inside : s.prod ≠ "expr_stmt" → ∀ k, bindsIn s k = bindsIn s0 k

private theorem after_stmt {s : Tree} (self : s.stmt.stmt = s.stmt) : bindsAfter s.stmt = bindsAfter s ∧
    armsOf s.stmt = armsOf s ∧ blocksOf s.stmt = blocksOf s ∧ ∀ k, bindsIn s.stmt k = bindsIn s k := by
  have arms : armsOf s.stmt = armsOf s := by
    unfold armsOf
    rw [self]
  refine ⟨?_, arms, ?_, fun k => ?_⟩
  · unfold bindsAfter
    rw [self]
  · unfold blocksOf
    rw [self]
  · unfold bindsIn
    rw [self]

theorem SameBinds.original {s0 : Tree} (self : s0.stmt.stmt = s0.stmt) : SameBinds s0 s0.stmt := by
  obtain ⟨after, arms, blocks, inside⟩ := after_stmt self
  exact ⟨self, rfl, after, fun _ => arms, congrArg List.length blocks, fun _ => inside⟩

/-- A row binds what its statement in the source does. -/
theorem row_binds (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (hs : stmtAt f.body pos = some s0) :
    SameBinds s0 (RootTypes.rowStmt f pos s0) := by
  have bare := stmt_bare_at reads hf hs
  have self : s0.stmt.stmt = s0.stmt := stmt_same bare
  obtain ⟨after, arms, blocks, inside⟩ := after_stmt self
  cases moves : partMove? (scopeAt f pos) s0.stmt with
  | none =>
    rw [rowStmt_none moves]
    exact ⟨self, rfl, after, fun _ => arms, congrArg List.length blocks, fun _ => inside⟩
  | some m =>
    rw [rowStmt_some moves]
    have prod := partMove_prod moves
    have own : m.stmt.stmt = m.stmt := stmt_same (by rw [prod]; exact bare)
    have R := root_of (stmt_derived reads hf hs)
    obtain ⟨_, es, stmt, _, all⟩ := partMove_restored moves fun e he => row_written R he
    obtain ⟨e, he, _⟩ := partMove_moves moves
    have other : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
      constructor <;> intro is <;>
      · unfold rowExprs at he
        rw [is] at he
        have he : e ∈ ([] : List Tree) := he
        cases he
    have arms' : armsOf m.stmt = armsOf s0.stmt → ∀ k, bindsIn m.stmt k = bindsIn s0.stmt k := fun same k => by
      unfold bindsIn
      dsimp only
      rw [own, self, prod, ite_eq_right (by simpa using other.1), ite_eq_right (by simpa using other.2),
        ite_eq_right (by simpa using other.1), ite_eq_right (by simpa using other.2), same]
    suffices same : bindsAfter m.stmt = bindsAfter s0.stmt ∧
        (m.stmt.prod ≠ "expr_stmt" → armsOf m.stmt = armsOf s0.stmt) ∧
        (blocksOf m.stmt).length = (blocksOf s0.stmt).length from
      ⟨own, prod, same.1.trans after, fun no => (same.2.1 no).trans arms,
        same.2.2.trans (congrArg List.length blocks), fun no k => (arms' (same.2.1 no) k).trans (inside k)⟩
    by_cases is : s0.stmt.prod = "let_stmt"
    · obtain ⟨ks, shape⟩ := node_of is (by decide)
      have mine : m.stmt = .node "let_stmt" (ks.map (placed es)) := by
        rw [stmt, shape]
        rfl
      rw [mine, shape]
      have one : ∀ l : List Tree, (Tree.node "let_stmt" l).stmt = .node "let_stmt" l := fun l =>
        stmt_same (show ("let_stmt" : String) ≠ "stmt" by decide)
      have kind : ∀ v, valueForm? (.node "let_stmt" ks) = some v →
          v.prod ∈ letRights ∧ placed es v = .node v.prod (refill isExpr v.kids es) := fun v found => by
        obtain ⟨_, _, right⟩ := value_right found
        refine ⟨right, ?_⟩
        unfold placed
        rw [ite_eq_right (fun is => by
          rw [eq_of_beq is] at right
          exact absurd right (by decide)), ite_eq_left (List.contains_iff_mem.2 right)]
      refine ⟨placed_after es ks, fun _ => ?_, ?_⟩
      · unfold armsOf
        dsimp only
        rw [one, one, placed_value]
        cases found : valueForm? (.node "let_stmt" ks) with
        | none => exact placed_arms es ks
        | some v =>
          rw [Option.map_some, (kind v found).2]
          exact refill_arms all
      unfold blocksOf
      dsimp only
      rw [one, one, placed_value]
      cases found : valueForm? (.node "let_stmt" ks) with
      | none => rfl
      | some v =>
        obtain ⟨right, eq⟩ := kind v found
        rw [Option.map_some, eq]
        have shape : formBlocks v = formBlocks (.node v.prod v.kids) := by
          cases v with
          | leaf t => rw [show (Tree.leaf t).prod = "" from rfl] at right; exact absurd right (by decide)
          | node p l => rfl
        show (formBlocks _).length = (formBlocks v).length
        rw [shape]
        exact refill_blocks v.prod all
    · have noLet : ∀ t : Tree, t.prod = s0.stmt.prod → bindsAfter t = [] ∨ t.stmt ≠ t := fun t same => by
        by_cases bare : t.stmt = t
        · refine .inl ?_
          unfold bindsAfter
          dsimp only
          rw [bare, same, ite_eq_left (by simpa using is)]
        · exact .inr bare
      have value : ∀ t : Tree, t.prod = s0.stmt.prod → valueForm? t = none := fun t same => by
        unfold valueForm?
        rw [same, ite_eq_right (by simpa using is)]
      have kids : m.stmt = .node s0.stmt.prod (refill isExpr s0.stmt.kids es) ∨ s0.stmt.prod = "expr_stmt" := by
        by_cases call : s0.stmt.prod = "expr_stmt"
        · exact .inr call
        · refine .inl ?_
          rw [stmt]
          unfold withRowExprs
          show Tree.node _ _ = _
          congr 1
          split
          · next eq => exact absurd eq call
          · next eq => exact absurd eq is
          · rfl
      refine ⟨((noLet _ prod).resolve_right fun no => no own).trans
        ((noLet _ rfl).resolve_right fun no => no self).symm, fun no => ?_, ?_⟩
      · unfold armsOf
        dsimp only
        rw [own, self, value _ prod, value _ rfl]
        rcases kids with eq | call
        · rw [eq]
          exact refill_arms all
        · exact absurd (prod.trans call) no
      · unfold blocksOf
        dsimp only
        rw [own, self, value _ prod, value _ rfl]
        rcases kids with eq | call
        · have shape : formBlocks s0.stmt = formBlocks (.node s0.stmt.prod s0.stmt.kids) := by
            cases s0.stmt with
            | leaf t => rfl
            | node p l => rfl
          rw [eq]
          show (formBlocks _).length = (formBlocks s0.stmt).length
          rw [shape]
          exact refill_blocks _ all
        · have none_ : ∀ t : Tree, t.prod = "expr_stmt" → formBlocks t = [] := fun t is => by
            unfold formBlocks
            rw [is] <;> rfl
          show (formBlocks _).length = (formBlocks _).length
          rw [none_ _ (prod.trans call), none_ _ call]

/-- A row's `let` has the parts of its statement in the source in their places:
its words and its binder lists as they are, and each other part with its
production. -/
theorem row_let (is : s0.stmt.prod = "let_stmt") : ∃ g : Tree → Tree,
    (RootTypes.rowStmt f pos s0).kids = s0.stmt.kids.map g ∧ (∀ t, g (.leaf t) = .leaf t) ∧
      (∀ k, (g k).prod = k.prod) ∧ ∀ k, k.prod = "fieldbind_list" → g k = k := by
  cases moves : partMove? (scopeAt f pos) s0.stmt with
  | none => exact ⟨id, by rw [rowStmt_none moves, List.map_id], fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | some m =>
    obtain ⟨es, eq⟩ : ∃ es, m.stmt = .node s0.stmt.prod (withRowExprs s0.stmt es).kids := by
      unfold partMove? at moves
      split at moves
      · cases moves
      · cases moves
        exact ⟨_, rfl⟩
    refine ⟨placed es, ?_, placed_leaf es, placed_prod es, fun k is => placed_list is⟩
    rw [rowStmt_some moves, eq]
    show (withRowExprs s0.stmt es).kids = _
    unfold withRowExprs
    rw [is] <;> rfl

/-! ## A value conditional -/

theorem value_if_rhs {ks : List Tree} (h : RootTypes.Derived (.node "value_if" ks)) :
    Shapes (.seq (DeliveryProof.condPre ++ DeliveryProof.blockTail DeliveryProof.vifPost)) ks := by
  obtain ⟨pr, hp, shape⟩ := h
  rw [DeliveryProof.rhs_of DeliveryProof.chk_vif hp] at shape
  exact shape

/-- A value conditional has a block for each way its test goes. -/
theorem value_if_blocks {ks : List Tree} (h : RootTypes.Derived (.node "value_if" ks)) :
    2 ≤ (formBlocks (.node "value_if" ks)).length := by
  obtain ⟨a, b, rfl, ha, hb⟩ := DeliveryProof.inv_seqApp (value_if_rhs h)
  obtain ⟨o, S, c, rest, rfl, ho, hc, hS, hrest⟩ := DeliveryProof.inv_block hb
  have open_ : DeliveryProof.NoOpen a := by
    obtain ⟨a1, a2, rfl, h1, h2⟩ := DeliveryProof.inv_seqCons ha
    obtain ⟨t, rfl, ht⟩ := DeliveryProof.inv_term h1
    obtain ⟨a3, a4, rfl, h3, h4⟩ := DeliveryProof.inv_seqCons h2
    obtain ⟨p, l, rfl, _⟩ := DeliveryProof.inv_ref h3
    obtain rfl := DeliveryProof.inv_seqNil h4
    intro k mem t' eq
    subst eq
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Tree.leaf.injEq,
      reduceCtorEq] at mem
    rw [mem, DeliveryProof.text_of_fixed ht]
    decide
  have nodes : DeliveryProof.Nodes S := fun k mem => by
    obtain ⟨l, rfl⟩ := DeliveryProof.star_nodes hS k mem
    exact ⟨_, _, rfl⟩
  have first : bracedBlocks (a ++ .leaf o :: (S ++ .leaf c :: rest)) = S :: DeliveryProof.bbFrom none rest := by
    rw [DeliveryProof.bracedBlocks_eq, DeliveryProof.bbFrom_skip _ _ open_,
      DeliveryProof.bbFrom_block o c S rest ho hc nodes]
  obtain ⟨b1, b2, rfl, h1, h2⟩ := DeliveryProof.inv_seqCons hrest
  obtain ⟨t, rfl, ht⟩ := DeliveryProof.inv_term h1
  obtain ⟨b3, b4, rfl, h3, h4⟩ := DeliveryProof.inv_seqCons h2
  obtain rfl := DeliveryProof.inv_seqNil h4
  have word : t.text ≠ "{" := by
    rw [DeliveryProof.text_of_fixed ht]
    decide
  have skip : DeliveryProof.bbFrom none ([.leaf t] ++ (b3 ++ [])) = DeliveryProof.bbFrom none b3 := by
    simp [DeliveryProof.bbFrom, word]
  show 2 ≤ (match (a ++ Tree.leaf o :: (S ++ Tree.leaf c :: ([Tree.leaf t] ++ (b3 ++ [])))).find?
      (fun k : Tree => k.prod == "if_stmt" || k.prod == "value_if") with
    | some d => bracedBlocks (a ++ Tree.leaf o :: (S ++ Tree.leaf c :: ([Tree.leaf t] ++ (b3 ++ [])))) ++ [[d]]
    | none => bracedBlocks (a ++ Tree.leaf o :: (S ++ Tree.leaf c :: ([Tree.leaf t] ++ (b3 ++ []))))).length
  rw [first, skip]
  obtain ⟨x, mem, h⟩ := DeliveryProof.inv_alt h3
  rcases List.mem_cons.1 mem with rfl | mem
  · obtain ⟨p, l, rfl, _⟩ := DeliveryProof.inv_ref h
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · next none_ =>
      exact absurd (show (("value_if" : String) == "if_stmt" || ("value_if" : String) == "value_if") = true by decide)
        (List.find?_eq_none.1 none_ (.node "value_if" l) (by simp))
  · obtain rfl := List.mem_singleton.1 mem
    obtain ⟨o', S', c', rest', rfl, ho', hc', hS', hrest'⟩ := DeliveryProof.inv_block h
    have nodes' : DeliveryProof.Nodes S' := fun k mem => by
      obtain ⟨l, rfl⟩ := DeliveryProof.star_nodes hS' k mem
      exact ⟨_, _, rfl⟩
    rw [DeliveryProof.bbFrom_block o' c' S' rest' ho' hc' nodes']
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons]
      omega

end Kernel.DescribeProof.Scope
