module

public import Whitefoot.DescribeProof.Forms.Returning.SecondEdges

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

/-- The expression enters no function and makes no object. -/
structure RunsHere (prm : RowParams) (src : Source) (caller : String) (e : Tree) : Prop where
  call : callOf prm src e = none
  library : instanceOf? prm src caller none e = none
  spawn : spawnOf prm src e = none
  starting : instanceOf? prm src caller (some "spawn") e = none
  object : objectOf prm src e = none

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
  obtain ⟨ops, shape, _⟩ := moved_written moves kids.rows written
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

/-! ## A destructuring -/

section Apart

variable {s p e : Tree}

/-- A destructuring evaluates its place alone. -/
theorem apart_rows (kind : s.prod = "let_stmt") (he : e ∈ rowExprs s) : rowExprs s = [e] := by
  have shape : rowExprs s = (s.kids.findSome? fun k =>
      if k.prod == "call" then some (.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf s.kids "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none).toList := by
    unfold rowExprs
    rw [kind] <;> rfl
  rw [shape] at he ⊢
  have found : _ = some e := Option.mem_toList.1 he
  rw [found] <;> rfl

/-- The second row of a destructuring takes the held binding, in the place's
stead. -/
theorem apart_operand (derived : RootTypes.Derived s) (kind : s.prod = "let_stmt") (mem : p ∈ s.kids)
    (place : p.prod = "place") (x : String) :
    (withRowExprs s [.node "expr" [moveOf x]]).kids.find? (·.prod == "place") =
        some (.node "place" [.node "pbase" [wordLeaf x]]) := by
  have alone : ∀ q, letParts.contains q = true → q ≠ "place" → ∀ k ∈ s.kids, k.prod ≠ q := by
    intro q part ne k inside is
    have none_ := let_alone derived kind mem (by rw [place]; decide) part (by rw [place]; exact ne)
    exact List.find?_eq_none.1 none_ k inside (beq_iff_eq.2 is)
  have shape : (withRowExprs s [.node "expr" [moveOf x]]).kids =
      s.kids.map fun k => if (k.prod == "place") = true then .node "place" [.node "pbase" [wordLeaf x]] else k := by
    have whole : (withRowExprs s [.node "expr" [moveOf x]]).kids = s.kids.map fun k =>
        if k.prod == "call" then
          ((([.node "expr" [moveOf x]] : List Tree).flatMap Tree.kids).find? (·.prod == "call")).getD k
        else if letRights.contains k.prod then
          .node k.prod (refill (·.prod == "expr") k.kids [.node "expr" [moveOf x]])
        else if k.prod == "place" then
          (((([.node "expr" [moveOf x]] : List Tree).flatMap Tree.kids).flatMap Tree.kids).find?
            (·.prod == "place")).getD k
        else k := by
      unfold withRowExprs
      rw [kind] <;> rfl
    rw [whole]
    refine List.map_congr_left fun k inside => ?_
    have call : ¬ (k.prod == "call") = true := fun is =>
      alone _ (by decide) (by decide) k inside (eq_of_beq is)
    have right : ¬ letRights.contains k.prod = true := by
      intro is
      have is := List.contains_iff_mem.1 is
      refine (alone k.prod (right_part _ is) (fun eq => ?_) k inside rfl).elim
      rw [eq] at is
      exact absurd is (by decide)
    rw [ite_eq_right call, ite_eq_right right]
    by_cases at_ : (k.prod == "place") = true <;> simp only [at_, ↓reduceIte] <;> rfl
  rw [shape]
  cases found : (s.kids.map fun k =>
      if (k.prod == "place") = true then Tree.node "place" [.node "pbase" [wordLeaf x]] else k).find?
        (·.prod == "place") with
  | none =>
    have away := List.find?_eq_none.1 found _ (List.mem_map_of_mem mem)
    exact absurd (by rw [ite_eq_left (beq_iff_eq.2 place)] <;> rfl) away
  | some q =>
    obtain ⟨k0, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    have is := List.find?_some found
    by_cases at_ : (k0.prod == "place") = true
    · rw [ite_eq_left at_]
    · rw [ite_eq_right at_] at is
      exact absurd is at_

end Apart

end Kernel.FormsProof
