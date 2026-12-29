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
      .write r [] .consumed s!"{pt.pos}.{pt.phase} {r} released"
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

end Kernel.DescribeProof.InPlaceCalls
