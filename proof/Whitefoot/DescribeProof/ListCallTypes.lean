import Whitefoot.DescribeProof.Forms.SecondStatement
import Whitefoot.DescribeProof.EntryCalls

/-!
# The declared result of an item in a returned list (#2192)

The source fixes the type on the original expression. A second row
replaces operands by held values but keeps the callee, including the
offset used to look up an external instance.
-/

namespace Kernel.DescribeProof.ListCalls

open FormsProof RootTypes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {caller : String} {e : Tree} {dc : DeclaredCall σ}

/-- The source's type at the return, before any operands were held. -/
theorem item_type {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} (here : pos ∈ fnPositions f)
    {s0 : Tree} (stands : stmtAt f.body pos = some s0)
    {ph i : Nat} {es : List Tree} {second : Bool}
    (stage : listStage? prm src caller s0.stmt ph = some (es, i, second))
    (item : es[i]? = some e) (decl : declaredCall? prm sp src f.name e = some dc) :
    RootTypes.Written e ∧ sp.exprTy f pos e = some dc.decl.resultTy := by
  obtain ⟨ret, rfl, _⟩ := EntryCalls.stage_facts stage
  have inside := List.mem_of_getElem? item
  obtain ⟨kid, is⟩ := List.mem_filter.1 inside
  have prod : e.prod = "expr" := eq_of_beq is
  have root := root_of (stmt_derived reads hf stands)
  refine ⟨row_written root (by simpa only [rowExprs, ret] using inside), ?_⟩
  have own := (Own.self (t := s0.stmt) (by rw [ret]; decide)).kid root kid (by rw [prod]; decide)
  have mem := own_expr reads hf here stands (by rw [ret]; decide) (by rw [ret]; decide) own prod
  obtain ⟨ck, kids, called⟩ := declared_decl decl
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  rw [show ks = [.node "call" ck] from kids] at mem ⊢
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨_, eq, typed⟩ := map.expr mem (fixed_call pos called)
  exact typed.trans eq.symm

private theorem same_decl (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (caller : String) (ck ops : List Tree) :
    (declaredCall? prm sp src caller (.node "expr" [.node "call" (ck.map (withArguments ops))])).map
      (·.decl) = (declaredCall? prm sp src caller (.node "expr" [.node "call" ck])).map (·.decl) := by
  have same : instanceAt prm caller (.node "call" (ck.map (withArguments ops))) =
      instanceAt prm caller (.node "call" ck) := by
    unfold instanceAt
    simp only [Tree.kids, call_callee]
  cases tail : hasLeaf ck "musttail" <;> cases spawn : hasLeaf ck "spawn"
  all_goals
    simp only [declaredCall?, callOf, instanceOf?, Tree.kids, List.any_cons, List.any_nil, call_leaf,
      call_resolved, same]
    simp only [tail, spawn]
    simp
  cases resolveCall prm src (.node "call" ck) with
  | function name => cases found : src.fn? name <;> simp [found, Function.comp_def]
  | external name => cases instanceAt prm caller (.node "call" ck) <;> simp [Function.comp_def]
  | operation row => simp [Function.comp_def]
  | _ => rfl

/-- A part move leaves a singleton return whose sole expression
calls the same declaration as the item written at this position. -/
theorem held_decl {scope : List (String × String)} {move : PartMove}
    (moves : partMove? scope (.node "return_stmt" [e]) = some move)
    (written : RootTypes.Written e) (decl : declaredCall? prm sp src caller e = some dc) :
    ∃ value dc', rowExprs move.stmt = [value] ∧
      declaredCall? prm sp src caller value = some dc' ∧ dc'.decl = dc.decl := by
  have kids : RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [written.prod])
  obtain ⟨ops, stmt, _⟩ := moved_written moves kids.rows written
  obtain ⟨ck, call, _⟩ := declared_decl decl
  obtain ⟨ks, rfl⟩ := node_of written.prod (by decide)
  obtain rfl : ks = [.node "call" ck] := call
  have eq := same_decl prm sp src caller ck ops
  rw [decl] at eq
  obtain ⟨dc', made, same⟩ := Option.map_eq_some_iff.1 eq
  refine ⟨_, dc', ?_, made, same⟩
  rw [stmt]
  exact (kids.moved (n := withOperands (.node "expr" [.node "call" ck]) ops) written.prod
    (fun c h => by cases h; exact withOperands_one _ ops)).rows

open SourceNames MovedRows

/-- At the stage that evaluates the item, the machine and the symbolic
edge read the same expression under the same names. The earlier stage
that only holds operands has no listed expression. -/
theorem read_item {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat}
    {second : Bool} {value : Tree} (pos : posInfo fn pt.pos = some pi) (plain : InfoPlain pi)
    (stage : listStage? prm src pt.fn pi.stmt pt.phase = some (es, i, second))
    (item : es[i]? = some e) (written : RootTypes.Written e)
    (decl : declaredCall? prm sp src fn.name e = some dc)
    (listed : listedExpr pi.scope es i second = some value) :
    ∃ stmt dc', statementRead prm src fn pt =
        some (stmt, stageNames pi.scope pt.pos es i, pi.fuel) ∧
      (rowExprs stmt).head? = some value ∧ ScopePlain (stageNames pi.scope pt.pos es i) ∧
      declaredCall? prm sp src fn.name value = some dc' ∧ dc'.decl = dc.decl := by
  unfold statementRead
  simp only [pos, Option.bind_some, stage, item, Option.map_some, stageNames]
  simp only [listedExpr, item, Option.bind_some] at listed
  cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
  | none =>
    simp only [moves, Option.some.injEq] at listed
    subst value
    simp only [moves]
    refine ⟨_, dc, rfl, ?_, plain.scope, decl, rfl⟩
    simp [rowExprs, Tree.prod, Tree.kids, written.prod]
  | some m =>
    obtain ⟨x, dc', rows, made, same⟩ := held_decl moves written decl
    have inside : e ∈ pi.stmt.kids.filter (·.prod == "expr") := by
      rw [← (EntryCalls.stage_facts stage).2.1]
      exact List.mem_of_getElem? item
    have clean := kid plain.stmt (List.mem_filter.1 inside).1
    have held := (partMove_plain plain.scope (single clean) moves).2.1
    cases second with
    | false => simp [moves] at listed
    | true =>
      simp [moves, rows] at listed
      subst value
      simp only [moves]
      exact ⟨_, dc', rfl, by rw [rows]; rfl, (heldNames held pt.pos).append plain.scope, made, same⟩

end Kernel.DescribeProof.ListCalls
