module

public import Whitefoot.DescribeProof.Forms.Returning.SecondEdges
public import Whitefoot.DescribeProof.Forms.Returning.SpentForms

/-!
# Classifying the rewritten opening at phase 11 (#2124)

Appending the leaves of the held bindings preserves every call. Thus the
absence of a continuation rules out a call in the rewritten expression,
even before knowing whether evaluation completes.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

theorem Here.second_not_all_calls (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (uncalled : ¬ PassesCall (R.symbolic src) (SPt.of f.point)) :
    ¬ ∀ ed ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩
        move.stmt (secondReads R src fn f.point move) (s0.stmt.tokens.length * 4 + 8), ed.call ≠ none := by
  intro all
  apply uncalled
  apply h.continues accepts reads
  rw [h.second_edges accepts reads none_ moves second]
  intro ed mem
  obtain ⟨ed0, mem0, rfl⟩ := List.mem_map.1 mem
  unfold letLeave
  split
  · exact Option.some_ne_none _
  · next none_ => exact absurd none_ (all ed0 mem0)

theorem Here.second_expression (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (uncalled : ¬ PassesCall (R.symbolic src) (SPt.of f.point))
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .plain ∨
      openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .taking)
    (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none) :
    ∃ e, RowKids e move.stmt ∧ RunsHere (R.params src) (R.source src) fn.name e ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none := by
  obtain ⟨e, he, _⟩ := partMove_moves moves
  have kids : RowKids e s0.stmt :=
    row_kids (statement_grown reads h.mem h.stands) form he fun is => (ret ((partMove_prod moves).trans is)).elim
  have written := row_written (root_of (stmt_derived reads h.mem h.stands)) he
  obtain ⟨ops, shape, _⟩ := second_uses_slots moves kids.rows written
  have moved : RowKids (withOperands e ops) move.stmt := by
    rw [shape]
    refine kids.moved written.prod fun c eq => ?_
    rw [eq]
    exact withOperands_one c ops
  have mem : withOperands e ops ∈ rowExprs move.stmt := by rw [moved.rows]; exact .head _
  refine ⟨_, moved, ?_⟩
  rcases opening with plain | taking
  · obtain ⟨call, declared, spawn, object, library, starting⟩ := (plain_opening plain).1 _ mem
    exact ⟨⟨call, library, spawn, starting, object⟩, declared⟩
  obtain ⟨object, started⟩ := (taking_opening taking).1 _ mem
  have no : ¬ CallsAny (R.params src) (R.stateParams src) (R.source src) fn.name (withOperands e ops) :=
    fun calls => h.second_not_all_calls accepts reads none_ moves second uncalled
      (calls_first rfl (moved.first ret passed) passed object started calls)
  simp only [CallsAny, not_or, ne_eq] at no
  unfold startedCall? at started
  cases spawn : spawnOf (R.params src) (R.source src) (withOperands e ops) with
  | some pair => simp [spawn] at started
  | none =>
    simp [spawn] at started
    exact ⟨⟨Classical.byContradiction no.1, Classical.byContradiction no.2.1, spawn, started, object⟩,
      Classical.byContradiction no.2.2⟩

/-- A multiple-result call keeps its tuple form through rewriting. Hence a
non-calling second row with a named let form must take a place apart. -/
theorem Here.second_forms (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (uncalled : ¬ PassesCall (R.symbolic src) (SPt.of f.point)) :
    (s0.stmt.prod = "let_stmt" → formOf s0.stmt = none) ∨
    (s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place") := by
  by_cases named : s0.stmt.prod = "let_stmt" ∧ formOf s0.stmt ≠ none
  case neg => exact .inl fun kind => Classical.byContradiction fun some_ => named ⟨kind, some_⟩
  obtain ⟨kind, some_⟩ := named
  obtain ⟨o, form⟩ := Option.ne_none_iff_exists'.1 some_
  have derived := stmt_derived reads h.mem h.stands
  rcases let_forms derived kind form with ⟨rfl, c, mem, call⟩ | place
  case inr => exact .inr ⟨kind, place⟩
  obtain ⟨g, shape, prods, same⟩ := let_moved (root_of derived) moves kind
  have whole : s0.stmt = .node "let_stmt" s0.stmt.kids := by
    obtain ⟨ks, eq⟩ := node_of kind (by decide)
    rw [eq] <;> rfl
  have tuple : formOf move.stmt = some ("let_stmt", "tuple") := by
    rw [shape, form_moved prods same, ← whole]
    exact form
  have noValue : valueForm? move.stmt = none := by
    rw [shape]
    cases found : valueForm? (.node "let_stmt" (s0.stmt.kids.map g)) with
    | none => rfl
    | some v =>
      have found : (s0.stmt.kids.map g).find? (fun k => k.prod == "value_if" || k.prod == "value_match") = some v := found
      obtain ⟨k, inside, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
      have is : k.prod = "value_if" ∨ k.prod = "value_match" := by simpa [prods] using List.find?_some found
      have absent := let_alone derived.self kind mem (by rw [call]; decide) (q := k.prod)
        (by rcases is with e | e <;> rw [e] <;> decide) (by rw [call]; rcases is with e | e <;> rw [e] <;> decide)
      exact (List.find?_eq_none.1 absent k inside (beq_iff_eq.2 rfl)).elim
  have lets := (partMove_prod moves).trans kind
  have test : testKind? move.stmt = none := by simp [testKind?, noValue, lets]
  exact (h.second_not_all_calls accepts reads none_ moves second uncalled (tuple_first rfl lets test tuple)).elim

end Kernel.FormsProof
