import Whitefoot.DescribeProof.InPlaceExit
import Whitefoot.DescribeProof.InPlaceBinding

/-!
# The edge selected by a returned operation (#2192)

An operation that supplies the sole result either ends the activation
or passes the result to the row for cleanup, a join or atomic completion.
Only a release adds consumption acts before the scope ends.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt expr : Tree}
  {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

def returnRest (σ : StateSetting) (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (stmt : Tree)
    (phase : Nat) : List (Act σ) :=
  if phase == 4 then
    (releasedRoots prm pt (returnScope posInfo fn stmt pt.pos pt.phase [])).map fun r =>
      .write r [] .consumed s!"{pt.pos}.{pt.phase} {s!"{r} released"}"
  else []

theorem single_edge (phase : pt.phase = 0) (kind : stmt.prod = "return_stmt")
    (one : stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? prm sp src fn.name expr = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ []) :
    match leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) with
    | none => ∃ e ∈ stmtEdges prm sp src fn pt stmt rd fuel, ∃ x c,
        e.exit = some x ∧ e.call = some c ∧ c.after = [] ∧ x.value = c.info.result
    | some p => ∃ acts info, stmtEdges prm sp src fn pt stmt rd fuel =
        mkEdge fn pt [] 0 (some ((pt.pos, p), [])) acts
          (some { info, after := returnRest σ prm fn pt stmt p, applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  dsimp only
  cases via : leavesVia prm fn stmt ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body stmt pos 0) with
  | none =>
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    refine ⟨e, mem, ?_⟩
    cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
    | none =>
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.isEmpty_nil, built] at mem
      cases mem
    | some pair =>
      obtain ⟨acts, info⟩ := pair
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.isEmpty_nil, built] at mem
      have result : info.result = s!"{pos}.0 {"result"}" := by
        unfold callInfoOf callInfoBy at built
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 built
        cases eq
        rfl
      have same := List.mem_singleton.1 mem
      subst e
      exact ⟨_, _, rfl, rfl, rfl, result.symm⟩
  | some p =>
    cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
    | none =>
      apply False.elim
      apply nonempty
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, built, List.append_nil]
    | some pair =>
      obtain ⟨acts, info⟩ := pair
      refine ⟨acts, info, ?_⟩
      simp only [stmtEdges, early0, test, Option.getD_none, kind, one, decl, inside, via,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, built, List.append_nil, List.nil_append]
      <;> rfl

/-- When no further row is needed, the source return supplies both
the last call and the exit bearing its result name. -/
theorem single_return {R : Reader} {source : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {s0 : Tree} {st : State (R.setting source)} {inputs : SValuation → Prop}
    (pr : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (ex : Execution (R.started source start received) env (m :: prior))
    (described : R.Described source env start (m :: prior)) (walks : ExpressionsTake R source env start m prior)
    (h : Here R source m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (phase : f.point.phase = 0) (kind : s0.stmt.prod = "return_stmt")
    (one : s0.stmt.kids.filter (·.prod == "expr") = [expr])
    {call : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name expr = some call)
    (inside : call.endsRow = false)
    (direct : leavesVia (R.params source) fn s0.stmt f.point
      (takenAt (R.params source) (R.source source) fn.name fn.body s0.stmt f.point.pos f.point.phase) = none)
    {reader : ActReads (R.setting source)} {scope : List (String × String)} {k : Held → Row SourcePt}
    (edges : symEdgesOf (R.params source) (R.stateParams source) (R.source source) fn f.point =
      stmtEdges (R.params source) (R.stateParams source) (R.source source) fn f.point s0.stmt reader fuel)
    (read : statementRead (R.params source) (R.source source) fn f.point = some (s0.stmt, scope, fuel))
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel expr k)
    (returns : ∀ r, k (.owned r) = .finish (.ret [r])) :
    R.EndsAt source m prior s f rs (m.afterRow s store events) := by
  have nonempty := (h.listed pr.accepts pr.reads).1
  rw [edges] at nonempty
  have selected := single_edge phase kind one decl inside nonempty
  rw [direct] at selected
  obtain ⟨e, mem, x, c, leaves, called, empty, name⟩ := selected
  rw [← edges] at mem
  have item : (rowExprs s0.stmt).head? = some expr := by simp [rowExprs, kind, one]
  exact single_ends pr covered formed known ex described walks h row mem leaves called empty name
    (single_walk h.at_ row h.fn_ read item shape returns)

end Kernel.DescribeProof.InPlaceCalls
