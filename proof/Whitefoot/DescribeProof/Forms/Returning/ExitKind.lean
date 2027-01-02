module

public import Whitefoot.DescribeProof.SiteWays
public import Whitefoot.DescribeProof.Forms.Returning.Nine
public import Whitefoot.DescribeProof.Forms.Routes

/-!
# A reachable join leads to a return (#2124)

Even a statement that never returns has a row at phase 14. Follow its
edge to phase 9 and, if releases remain, on to 4. Acceptance gives an edge
at the last point, which is possible only for a return or propagation.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pos : SPos} {s0 : Tree}
  {st : State (R.setting src)} {p : Nat}

private theorem late_edge (accepts : R.Accepts src) (reads : R.Reads src)
    (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (other : s0.stmt.prod ≠ "return_stmt") (late : p = 4 ∨ p = 9 ∨ p = 14)
    (state : R.stateAt src (SPt.of { fn := fn.name, pos, phase := p }) = some st) :
    ∃ rd fuel e, e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn
      ⟨fn.name, pos, p, none⟩ (RootTypes.rowStmt fn pos s0) rd fuel ∧
      e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, p, none⟩ := by
  obtain ⟨g, hg, named, _, _, e, he, at_⟩ := Formed.point_edge accepts reads (p := ⟨fn.name, pos, p, none⟩) rfl state
  have same : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn hf named.symm
  subst g
  have mem := (Formed.edge_from (R := R) (src := src) he).1
  rw [at_] at mem
  suffices ∃ rd fuel, symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, p, none⟩ =
      stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, p, none⟩
        (RootTypes.rowStmt fn pos s0) rd fuel by
    obtain ⟨rd, fuel, eq⟩ := this
    exact ⟨rd, fuel, e, eq ▸ mem, mem⟩
  have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt p = none := by
    rcases late with rfl | rfl | rfl <;> simp [listStage?]
  have first : (p == 0) = false := by rcases late with rfl | rfl | rfl <;> rfl
  have second : (p == afterPartMove) = false := by rcases late with rfl | rfl | rfl <;> rfl
  have ordinary : statementMove? (R.params src) (R.source src) fn.name (scopeAt fn pos) s0.stmt =
      partMove? (scopeAt fn pos) s0.stmt := by simp [statementMove?, stagedList?, other]
  unfold symEdgesOf
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    simp only [stands, listed, ordinary, move, RootTypes.rowStmt_none move]
    exact ⟨_, _, rfl⟩
  | some m =>
    simp only [stands, listed, ordinary, move, RootTypes.rowStmt_some move, first, second, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl⟩

private theorem late_next (accepts : R.Accepts src) (reads : R.Reads src)
    (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (state : R.stateAt src (SPt.of { fn := fn.name, pos, phase := p }) = some st)
    {e : SymEdge (R.setting src)} {acts : List (Act (R.setting src))} {q : Nat}
    (mem : e ∈ mkEdge fn ⟨fn.name, pos, p, none⟩ [] 0 (some ((pos, q), [])) acts none [])
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, p, none⟩) :
    ∃ next, R.stateAt src (SPt.of { fn := fn.name, pos, phase := q }) = some next := by
  simp only [mkEdge, Option.map_some, Formed.stays_here stands, Option.toList_some, List.map_cons,
    List.map_nil, List.mem_singleton] at mem
  subst e
  obtain ⟨_, _, live⟩ := Formed.edge_live accepts reads (p := ⟨fn.name, pos, p, none⟩) rfl state (Formed.found_fn reads hf) edge rfl
  obtain ⟨i, into⟩ := Formed.live_into accepts reads hf _ live
  refine Formed.table_stated accepts reads (SPt.of { fn := fn.name, pos, phase := q }, i) ?_
  rw [Formed.symbolic_table]
  exact List.mem_flatMap.2 ⟨fn, hf, into⟩

theorem late_return (accepts : R.Accepts src) (reads : R.Reads src)
    (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (late : p = 4 ∨ p = 9 ∨ p = 14)
    (state : R.stateAt src (SPt.of { fn := fn.name, pos, phase := p }) = some st) :
    s0.stmt.prod = "return_stmt" ∨ (propagated? (RootTypes.rowStmt fn pos s0)).isSome = true := by
  by_cases ret : s0.stmt.prod = "return_stmt"
  · exact .inl ret
  right
  cases prop : propagated? (RootTypes.rowStmt fn pos s0) with
  | some => rfl
  | none =>
    exfalso
    have ends : ∀ {q : Nat} {rd fuel e},
        GivesBack (R.params src) (R.source src) fn ⟨fn.name, pos, q, none⟩ (RootTypes.rowStmt fn pos s0) →
        e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn
          ⟨fn.name, pos, q, none⟩ (RootTypes.rowStmt fn pos s0) rd fuel → False := by
      intro q rd fuel e last mem
      obtain ⟨x, exit, _⟩ := back_edges last mem
      have no := stmtEdges_continue (R.params src) (R.stateParams src) (R.source src) rd fuel (by rw [RootTypes.rowStmt_prod]; exact ret) prop e mem
      rw [exit] at no
      cases no
    have four : ∀ t, R.stateAt src (SPt.of { fn := fn.name, pos, phase := 4 }) = some t → False := by
      intro t h
      obtain ⟨_, _, _, mem, _⟩ := late_edge accepts reads hf stands ret (.inl rfl) h
      exact ends (.inl rfl) mem
    have nine : ∀ t, R.stateAt src (SPt.of { fn := fn.name, pos, phase := 9 }) = some t → False := by
      intro t h
      obtain ⟨_, _, _, mem, edge⟩ := late_edge accepts reads hf stands ret (.inr (.inl rfl)) h
      by_cases last : GivesBack (R.params src) (R.source src) fn ⟨fn.name, pos, 9, none⟩ (RootTypes.rowStmt fn pos s0)
      · exact ends last mem
      rw [releasing_edges (Bool.eq_false_iff.2 fun empty => last (.inr ⟨rfl, empty⟩))] at mem
      obtain ⟨u, next⟩ := late_next accepts reads hf stands h mem edge
      exact four u next
    rcases late with rfl | rfl | rfl
    · exact four _ state
    · exact nine _ state
    · obtain ⟨_, _, _, mem, edge⟩ := late_edge accepts reads hf stands ret (.inr (.inr rfl)) state
      rw [exit_joining_edges] at mem
      obtain ⟨u, next⟩ := late_next accepts reads hf stands state mem edge
      exact nine u next

end Kernel.FormsProof
