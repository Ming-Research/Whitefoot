module

public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.RootTypes.Rows

/-!
# The declared result of an item in a returned list (#2192)

The source fixes the type on the original expression. A second row
replaces operands by held values but keeps the callee, including the
offset used to look up an external instance.
-/

@[expose] public section


namespace Kernel.DescribeProof.ListCalls

open FormsProof RootTypes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {caller : String} {e : Tree} {dc : DeclaredCall σ}

/-- A call in a typed source expression has its declaration's result
type, including when resolution chose an external instance. -/
theorem declared_expr_type {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} (mem : (pos, e) ∈ typedExprs f)
    (prod : e.prod = "expr") (decl : declaredCall? prm sp src f.name e = some dc) :
    sp.exprTy f pos e = some dc.decl.resultTy := by
  obtain ⟨ck, kids, called⟩ := declared_decl decl
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  rw [show ks = [.node "call" ck] from kids] at mem ⊢
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨_, eq, typed⟩ := map.expr mem (fixed_call pos called)
  exact typed.trans eq.symm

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
  exact declared_expr_type reads hf mem prod decl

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

/-- Replacing operands by held names preserves the declaration. This
also recovers the source type for the ordinary second row of a move. -/
theorem moved_declaration {scope : List (String × String)} {stmt : Tree} {m : PartMove}
    (moves : partMove? scope stmt = some m) (kids : RowKids e stmt) (written : RootTypes.Written e)
    (decl : declaredCall? prm sp src caller ((rowExprs m.stmt).headD e) = some dc) :
    ∃ d, declaredCall? prm sp src caller e = some d ∧ d.decl = dc.decl := by
  obtain ⟨ops, rewritten, _, _, _, atoms, _⟩ := moved_written moves kids.rows written
  have rows : rowExprs m.stmt = [withOperands e ops] := by
    rw [rewritten]
    refine (kids.moved (n := withOperands e ops) written.prod ?_).rows
    intro c eq
    rw [eq]
    exact withOperands_one c ops
  rw [rows] at decl
  change declaredCall? prm sp src caller (withOperands e ops) = some dc at decl
  obtain ⟨ck', call, _⟩ := declared_decl decl
  obtain ⟨ck, original, rfl⟩ := withOperands_call written.prod atoms call
  obtain ⟨ks, rfl⟩ := node_of written.prod (by decide)
  obtain rfl : ks = [.node "call" ck] := original
  have same := same_decl prm sp src caller ck ops
  have mapped := same.symm.trans (congrArg (Option.map DeclaredCall.decl) decl)
  obtain ⟨d, found, sameDecl⟩ := Option.map_eq_some_iff.1 mapped
  exact ⟨d, found, sameDecl⟩

/-- Recover the declaration needed to name a stage from its actual
symbolic call, including when the machine reads a rewritten expression. -/
theorem original_decl {scope : List (String × String)} {es : List Tree} {i : Nat}
    {second : Bool} {value : Tree} (item : es[i]? = some e) (written : RootTypes.Written e)
    (listed : listedExpr scope es i second = some value)
    (decl : declaredCall? prm sp src caller value = some dc) :
    ∃ d, declaredCall? prm sp src caller e = some d := by
  simp only [listedExpr, item, Option.bind_some] at listed
  cases moves : partMove? scope (.node "return_stmt" [e]) with
  | none =>
    simp only [moves, Option.some.injEq] at listed
    subst value
    exact ⟨_, decl⟩
  | some m =>
    have kids : RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [written.prod])
    cases second with
    | false => simp [moves] at listed
    | true =>
      simp only [moves, ↓reduceIte, Option.some.injEq] at listed
      subst value
      obtain ⟨d, found, _⟩ := moved_declaration moves kids written decl
      exact ⟨d, found⟩

open SourceNames MovedRows

/-- The names used for a list item include its saved operands only
when the original expression has a partial move. -/
theorem stage_scope {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat} {second : Bool}
    (plain : InfoPlain pi) (stage : listStage? prm src pt.fn pi.stmt pt.phase = some (es, i, second))
    (item : es[i]? = some e) : ScopePlain (stageNames pi.scope pt.pos es i) := by
  simp only [stageNames, item, Option.bind_some]
  cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
  | none => exact plain.scope.plain
  | some m =>
    have inside : e ∈ pi.stmt.kids.filter (·.prod == "expr") := by
      rw [← (EntryCalls.stage_facts stage).2.1]
      exact List.mem_of_getElem? item
    have clean := kid plain.stmt (List.mem_filter.1 inside).1
    have held := (partMove_plain plain.scope.plain (single clean) moves).2.1
    exact (SourceNames.heldNames held pt.pos).append plain.scope.plain

/-- The expression a stage evaluates is one of the source, or what a part move
leaves of one. -/
theorem listed_clean {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat} {second : Bool} {value : Tree}
    (plain : InfoPlain pi) (stage : listStage? prm src pt.fn pi.stmt pt.phase = some (es, i, second))
    (listed : listedExpr pi.scope es i second = some value) : value.Clean := by
  unfold listedExpr at listed
  obtain ⟨e, item, listed⟩ := Option.bind_eq_some_iff.1 listed
  have inside : e ∈ pi.stmt.kids.filter (·.prod == "expr") := by
    rw [← (EntryCalls.stage_facts stage).2.1]
    exact List.mem_of_getElem? item
  have clean := kid plain.stmt (List.mem_filter.1 inside).1
  split at listed
  · cases listed
    exact clean
  · rename_i m moves
    split at listed
    · cases listed
      have moved := (partMove_plain plain.scope.plain (single clean) moves).1
      cases rows : rowExprs m.stmt with
      | nil => exact clean
      | cons x xs => exact SourceNames.rowExprs_clean moved x (by rw [rows]; exact List.mem_cons_self)
    · cases listed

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
      (rowExprs stmt).head? = some value ∧ (ScopePlain (stageNames pi.scope pt.pos es i) ∧ value.Clean) ∧
      declaredCall? prm sp src fn.name value = some dc' ∧ dc'.decl = dc.decl := by
  have tidy := listed_clean (pt := pt) plain stage listed
  unfold statementRead
  simp only [pos, Option.bind_eq_bind, Option.bind_some, stage, item, Option.map_some, stageNames]
  simp only [listedExpr, item, Option.bind_some] at listed
  cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
  | none =>
    simp only [moves, Option.some.injEq] at listed
    subst value
    refine ⟨_, dc, rfl, ?_, ⟨plain.scope.plain, tidy⟩, decl, rfl⟩
    simpa [rowExprs, Tree.prod, Tree.kids] using written.prod
  | some m =>
    obtain ⟨x, dc', rows, made, same⟩ := held_decl moves written decl
    have scopePlain := stage_scope (pt := pt) plain stage item
    simp only [stageNames, item, Option.bind_some, moves] at scopePlain
    cases second with
    | false => simp [moves] at listed
    | true =>
      simp [moves, rows] at listed
      subst value
      exact ⟨_, dc', rfl, by rw [rows]; rfl, ⟨scopePlain, tidy⟩, made, same⟩

/-- A row without a listed expression only holds operands. Its successor
is the second row of this item, before the stage for the next item. -/
theorem holding {prm : RowParams} {src : Source} {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat} {second : Bool}
    (item : es[i]? = some e) (none_ : listedExpr pi.scope es i second = none) (act : ActId) :
    ∃ m, listRow (fun q _ => q) prm src pt act pi es i second =
      holdRow (fun q _ => q) prm src pt act pi m (20 + 2 * i + 1) := by
  simp only [listedExpr, item, Option.bind_some] at none_
  cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
  | none => simp [moves] at none_
  | some m =>
    cases second with
    | true => simp [moves] at none_
    | false => exact ⟨m, by simp only [listRow, item, moves, Bool.false_eq_true, ↓reduceIte]⟩

/-- At a declared call the machine either calls a function of the
source, passes arguments to an instance, or writes an operation's value. -/
theorem delivery_row {pt : SourcePt} {pi : PosInfo} {es : List Tree} {i : Nat} {second : Bool}
    {value : Tree} (item : es[i]? = some e) (listed : listedExpr pi.scope es i second = some value)
    (decl : declaredCall? prm sp src pt.fn value = some dc) (act : ActId) :
    let scope := stageNames pi.scope pt.pos es i
    let row := listRow (fun q _ => q) prm src pt act pi es i second
    let next := { pt with phase := afterListed es.length i }
    (∃ g args, row = callRow (fun q _ => q) prm src act scope pi.fuel g args [listSlot act i] (some next)) ∨
    (∃ t args offset, prm.target pt.fn offset = some t ∧ sp.declared t.name = some dc.decl ∧
      row = targetRow (fun q _ => q) prm src act scope pi.fuel t args (listSlot act i) (some next) ∧
      (value.Clean → ∀ a ∈ args, a.Clean)) ∨
    (row = withExpr prm src act scope pi.fuel value fun h => .write (listSlot act i) h (.finish (.goto next))) := by
  simp only [listedExpr, item, Option.bind_some] at listed
  simp only [listRow, stageNames, item, Option.bind_some]
  cases moves : partMove? pi.scope (.node "return_stmt" [e])
  case' none =>
    simp only [moves, Option.some.injEq] at listed
    subst value
    dsimp only
  case' some m =>
    cases second
    · simp [moves] at listed
    simp only [moves, ↓reduceIte, Option.some.injEq] at listed
    subst value
    simp only [↓reduceIte]
  all_goals
    rcases declared_cases decl with ⟨g, args, _, body, _⟩ | ⟨t, args, d, body, inst, known, rfl⟩ |
      ⟨ck, op, _, _, body, inst, kids, plain, resolved, _⟩
    · exact .inl ⟨g, args, by simp only [body]⟩
    · obtain ⟨_, _, _, _, _, at_⟩ := instance_shape inst
      obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 at_
      exact .inr (.inl ⟨t, args, tok.start, target, known, by simp only [body, inst],
        instanceTrees inst⟩)
    · exact .inr (.inr (by simp only [body, inst, objectOf, kids, plain, Bool.false_eq_true, ↓reduceIte, resolved]))

end Kernel.DescribeProof.ListCalls
