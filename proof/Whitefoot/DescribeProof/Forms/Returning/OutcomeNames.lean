module

public import Whitefoot.DescribeProof.Forms.Returning.OutcomeType
public import Whitefoot.DescribeProof.Forms.Returning.After

/-!
# The names of a propagation (#2124)

The outcome is a temporary of the symbolic code. Even for a position past
the end of a block, no source binding in the scope has a machine name.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

def SourceNames (env : List (String × String)) : Prop :=
  ∀ x ∈ env, ¬ RootTypes.Machine x.2

private theorem source_append {xs ys : List (String × String)} (left : SourceNames xs)
    (right : SourceNames ys) : SourceNames (xs ++ ys) := by
  intro x mem
  exact (List.mem_append.1 mem).elim (left x) (right x)

private theorem word_source {x : String} (word : Word x) (q : SPos) : ¬ RootTypes.Machine (binderName x q) := by
  rintro ⟨y, hy, _, eq⟩
  rw [binder_name eq] at word
  exact word.2 hy

private theorem lets_source : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    (∀ s ∈ ss, Each RootTypes.Derived s) → SourceNames env → SourceNames (letsBefore ss b j i env)
  | [], _, _, _, _, _, names => by rw [letsBefore]; exact names
  | s :: rest, b, j, i, env, trees, names => by
    rw [letsBefore]
    split
    · refine lets_source rest b (j + 1) i _ (fun t mem => trees t (List.mem_cons_of_mem _ mem))
        (source_append ?_ names)
      intro x mem
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
      exact word_source ((after_wrote y (List.mem_reverse.1 hy)).free
        (down_stmt (each_down RootTypes.Derived) (trees s List.mem_cons_self))) _
    · exact names

private theorem scope_source {keeps : Tree → SPos → List (String × String)} (extras : ∀ s q, SourceNames (keeps s q)) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
      (∀ s ∈ ss, Each RootTypes.Derived s) → SourceNames env → SourceNames (scopeIn keeps ss b pos env)
  | [], _, _, _, _, names => by rw [scopeIn]; exact names
  | [i], ss, b, env, trees, names => by rw [scopeIn]; exact lets_source ss b 0 i env trees names
  | i :: k :: rest, ss, b, env, trees, names => by
    have before := lets_source ss b 0 i env trees names
    simp only [scopeIn]
    split
    · next s found =>
      have tree := trees s (List.mem_of_getElem? found)
      have bound : SourceNames (boundIn s k (b ++ [i, k])) := by
        intro x mem
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
        exact word_source ((in_wrote y (List.mem_reverse.1 hy)).free (down_stmt (each_down RootTypes.Derived) tree)) _
      have inside := source_append bound (source_append (extras s (b ++ [i])) before)
      split
      · next block at_ =>
        exact scope_source extras rest block _ _
          (down_blocks (each_down RootTypes.Derived) tree block (List.mem_of_getElem? at_)) inside
      · exact inside
    · exact before

theorem machine_before {R : Reader} {src : SourceProgram} {fn : SourceFn} (reads : R.Reads src)
    (mem : fn ∈ (R.source src).fns) {x : String} (machine : RootTypes.Machine x) (pos : SPos) :
    x ∉ rootsBefore fn pos := by
  intro inside
  unfold rootsBefore at inside
  dsimp only at inside
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 inside
  refine scope_source ?_ pos fn.body [] _ (body_derived reads mem) ?_ p hp machine
  · intro s q y hy
    split at hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rintro ⟨w, hw, u, eq⟩
      change z = binderName w u at eq
      rcases List.mem_cons.1 hz with rfl | hz
      · rw [← binder_name eq] at hw
        exact absurd hw (by decide +kernel)
      · obtain rfl := List.mem_singleton.1 hz
        rw [← binder_name eq] at hw
        exact absurd hw (by decide +kernel)
    · cases hy
  · intro y hy
    obtain ⟨name, hn, rfl⟩ := List.mem_map.1 hy
    rintro ⟨w, _, q, eq⟩
    exact param_binder reads mem (List.mem_reverse.1 hn) w q eq

/-- The rewritten statement keeps the three tokens before the initializer.
Only the operand inside the initializer may have changed. -/
theorem propagation_shape {R : Reader} {src : SourceProgram} {fn : SourceFn} {pos : SPos} {s0 t e : Tree}
    (reads : R.Reads src) (mem : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (statement : RootTypes.rowStmt fn pos s0 = t) (passed : propagated? t = some e) :
    ∃ (k x o : Tok) (rhs : Tree), t = .node "let_stmt" [.leaf k, .leaf x, .leaf o, rhs] ∧
      rhs.prod = "propagate_let_rhs" ∧ rhs.kids.find? (·.prod == "expr") = some e ∧
      formOf t = none ∧ valueForm? t = none ∧ bindsAfter t = [x.text] ∧ rowExprs t = [e] ∧
      ∀ y ∈ takenNames (R.params src) (R.source src) fn.name t pos,
        y ≠ binderName x.text pos ∧ y ≠ outcomeName pos := by
  subst t
  obtain ⟨kind, has⟩ := row_propagation reads mem stands (Option.isSome_iff_exists.2 ⟨e, passed⟩)
  obtain ⟨r, hr, prod⟩ := List.any_eq_true.1 has
  have prod := beq_iff_eq.1 prod
  obtain ⟨k, x, o, source, low, shaped, binds⟩ :=
    name_after (root_of (stmt_derived reads mem stands)) kind hr (by rw [prod]; decide)
  obtain ⟨g, kids, leaf, same, _⟩ := Scope.row_let (f := fn) (pos := pos) kind
  have is := (rowStmt_prod fn pos s0).trans kind
  have tree : RootTypes.rowStmt fn pos s0 = .node "let_stmt" [.leaf k, .leaf x, .leaf o, g r] := by
    obtain ⟨ks, eq⟩ := node_of is (by decide)
    rw [eq, source] at kids
    rw [eq]
    exact congrArg (Tree.node "let_stmt") (by simpa only [Tree.kids, List.map_cons, List.map_nil, leaf] using kids)
  have right := (same r).trans prod
  have after := (Scope.row_binds reads mem stands).after.trans binds
  have paren : x.text ≠ "(" := fun eq => by
    have p := readable_text paren_formed (by decide +kernel) shaped eq
    rw [low] at p
    cases p
  obtain ⟨ks, rhs⟩ := node_of right (by decide)
  rw [rhs] at tree
  have expr : ks.find? (·.prod == "expr") = some e := by
    simpa [propagated?, tree, Tree.kids, Tree.prod] using passed
  refine ⟨k, x, o, .node "propagate_let_rhs" ks, tree, rfl, expr, ?_, ?_, after, ?_, ?_⟩
  · simp [tree, formOf, low, paren]
  · simp [tree, valueForm?, Tree.kids, Tree.prod]
  · simpa [tree, rowExprs, Tree.kids, Tree.prod, letRights] using expr
  · intro y hy
    have result : y = hiddenName "result" pos := taken_slot hy
    subst y
    constructor
    · intro eq
      have word := after_word reads mem stands x.text (by rw [binds]; exact List.mem_cons_self)
      exact word.1 (by rw [← binder_name eq]; decide +kernel)
    · intro eq
      exact absurd (binder_name eq) (by decide +kernel)

end Kernel.FormsProof
