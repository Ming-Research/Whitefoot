module

public import Whitefoot.DescribeProof.Expressions.CallPoints
public import Whitefoot.DescribeProof.Expressions.OperationShape
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# The call of a stage of a result list (part L8, #2154)

A stage's edges and its row evaluate one expression of the list, over the
values its first row holds where the expression moves a part. The reading
types the tree the source wrote for it, and no edge opens an object's state.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallPoints

open CallEdges EntryCalls
open RootTypes (scopeReads savedReads)

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
  {rd rd' : ActReads σ} {fuel i : Nat} {es : List Tree} {second : Bool} {e0 e : Tree} {dc : DeclaredCall σ}

/-- What the stage evaluates and the reading it uses. -/
def StageReads (pt : SourcePt) (i : Nat) (rd : ActReads σ) (e0 : Tree) (second : Bool) (rd' : ActReads σ) (e : Tree) : Prop :=
  partMove? rd.names (.node "return_stmt" [e0]) = none ∧ rd' = rd ∧ e = e0 ∨
    ∃ m, partMove? rd.names (.node "return_stmt" [e0]) = some m ∧ second = true ∧
      rd' = savedReads m pt.pos (some i) rd ∧ e = (rowExprs m.stmt).headD e0

/-- Every edge of a stage that evaluates a declared call is of that call, and
evaluates its arguments in order. -/
theorem listEdges_read (there : es[i]? = some e0) (branch : StageReads pt i rd e0 second rd' e)
    (declared : declaredCall? prm sp src f.name e = some dc) :
    ∀ x ∈ listEdges prm sp src f pt rd fuel es i second, SiteEdges.Closed x.acts ∧
      ∀ c, x.call = some c → ∃ nm result site, callInfoOf rd' fuel dc nm result site = some (x.acts, c.info) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ leaves, ∀ x ∈ value rd' e leaves, SiteEdges.Closed x.acts ∧
      ∀ c, x.call = some c → ∃ nm result site, callInfoOf rd' fuel dc nm result site = some (x.acts, c.info) := by
    intro leaves x mem
    simp only [value, declared] at mem
    split at mem
    · rename_i given
      refine ⟨SiteEdges.mkEdge_closed (SiteEdges.closed_rootless (SiteEdges.call_rootless given)) x mem, ?_⟩
      unfold mkEdge at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      intro c is
      cases is
      exact ⟨_, _, _, given⟩
    · cases mem
  clear_value value
  rw [there]
  rcases branch with ⟨whole, rfl, rfl⟩ | ⟨m, moved, rfl, rfl, rfl⟩
  · dsimp only [listedItem]
    rw [whole]
    exact hValue _
  · dsimp only [listedItem]
    rw [moved]
    exact hValue _

/-- The value branch of listEdges uses the expression selected by the same
singleton rewrite as listRow. No evaluation of a following item is needed. -/
theorem listEdges_value (there : es[i]? = some e0) (branch : StageReads pt i rd e0 second rd' e)
    (plain : declaredCall? prm sp src f.name e = none) (object : objectOf prm src e = none)
    {x : SymEdge σ} (mem : x ∈ listEdges prm sp src f pt rd fuel es i second) :
    ∃ nm acts v, exprActs prm sp src rd' σ.truth fuel nm e = some (acts, v) := by
  revert mem
  unfold listEdges
  extract_lets nm value
  intro mem
  have hValue : ∀ leaves, x ∈ value rd' e leaves →
      ∃ tag acts v, exprActs prm sp src rd' σ.truth fuel tag e = some (acts, v) := by
    intro leaves hx
    simp only [value, plain, object] at hx
    split at hx
    · rename_i given
      exact ⟨_, _, _, given⟩
    · cases hx
  clear_value value
  rw [there] at mem
  rcases branch with ⟨whole, rfl, rfl⟩ | ⟨m, moved, rfl, rfl, rfl⟩
  · dsimp only [listedItem] at mem
    rw [whole] at mem
    exact hValue _ mem
  · dsimp only [listedItem] at mem
    rw [moved] at mem
    exact hValue _ mem

end Edges

/-! ## The tree the source wrote -/

section Trees

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {pos : SPos} {s0 e0 : Tree} {m : PartMove}

/-- The reading types each expression of a return. -/
theorem returned_typed (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "return_stmt")
    (mem : e0 ∈ s0.stmt.kids) (is : e0.prod = "expr") : (pos, e0) ∈ typedExprs fn := by
  have derived := RootTypes.stmt_derived reads hf stands
  have own : RootTypes.Own s0.stmt e0 := (RootTypes.Own.self (by rw [kind]; decide)).kid
    (RootTypes.root_of derived) mem (by rw [is]; decide)
  refine Listed.typed_at (mem_bodyPositions stands) stands ?_
  rw [Listed.no_guard (by rw [kind]; decide) (RootTypes.no_when derived (by rw [kind]; decide))]
  exact Listed.trees_expr own is

/-- The second row of a stage evaluates one expression, which the held values'
moves written back make the source's. -/
theorem moved_returned {scope : List (String × String)} (w : RootTypes.Written e0)
    (moved : partMove? scope (.node "return_stmt" [e0]) = some m) :
    rowExprs m.stmt = [(rowExprs m.stmt).headD e0] ∧ m.written ((rowExprs m.stmt).headD e0) = e0 := by
  have rows : rowExprs (.node "return_stmt" [e0]) = [e0] := by
    rw [SourceStarts.return_rows rfl]
    show [e0].filter (·.prod == "expr") = [e0]
    simp [w.prod]
  obtain ⟨_, es', stmt, back, prods⟩ := RootTypes.partMove_restored moved (by
    intro e he
    rw [rows] at he
    rw [List.mem_singleton.1 he]
    exact w)
  rw [rows] at back
  obtain ⟨k, rfl, back⟩ := List.map_eq_singleton_iff.1 back
  have is := prods k List.mem_cons_self
  have again : rowExprs m.stmt = [k] := by
    rw [stmt, SourceStarts.return_rows rfl]
    show ((withRowExprs (.node "return_stmt" [e0]) [k]).kids).filter (·.prod == "expr") = [k]
    rw [SourceStarts.return_refill rfl]
    show (refill (·.prod == "expr") [e0] [k]).filter (·.prod == "expr") = [k]
    simp [refill, w.prod, is]
  rw [again]
  exact ⟨rfl, by simpa using back⟩

end Trees

/-! ## The row -/

/-- The row of a stage once its expression can be evaluated. -/
def stageRow (prm : RowParams) (src : Source) (caller : String) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (e : Tree) (dest : Place) (next : SourcePt) : Row SourcePt :=
  match callOf prm src e with
  | some (g, as) => callRow (fun q _ => q) prm src act scope fuel g as [dest] (some next)
  | none =>
    match instanceOf? prm src caller none e with
    | some (t, as) => targetRow (fun q _ => q) prm src act scope fuel t as dest (some next)
    | none =>
      match objectOf prm src e with
      | some (op, [a]) => withAtom prm src act scope fuel a fun h => op.apply h dest next
      | some _ => .outside "an object's creation or share with other than one argument"
      | none => withExpr prm src act scope fuel e fun h => .write dest h (.finish (.goto next))

section Source

variable {R : Reader} {src : SourceProgram}

/-- Selection on the two sides of an evaluated stage, including items
which are neither declared calls nor object operations. -/
theorem stage_origin {p : SourcePt} {f : SourceFn} {s0 e : Tree} {es : List Tree} {i : Nat}
    {second : Bool} {pi : PosInfo} (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (caller : p.caller = none) (stands : stmtAt f.body p.pos = some s0)
    (sc : pi.scope = scopeAt f p.pos)
    (stage : listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second))
    (listed : listedExpr (scopeAt f p.pos) es i second = some e) :
    ∃ e0 tree rd written, es[i]? = some e0 ∧
      StageReads p i (scopeReads (R.params src) (R.stateParams src) (R.source src) f p.pos) e0 second rd e ∧
      (tree, rd, s0.stmt.tokens.length * 4 + 8, p.pos, written) ∈
        rowReads (R.params src) (R.stateParams src) (R.source src) f p ∧
      HeldOrigin.FromRow (R.params src) (R.source src) f p tree written e ∧
      (p.pos, written e) ∈ typedExprs f ∧
      ∀ act, listRow (fun q _ => q) (R.params src) (R.source src) p act pi es i second =
        stageRow (R.params src) (R.source src) p.fn act rd.names pi.fuel e (listSlot act i)
          { p with phase := afterListed es.length i } := by
  unfold listedExpr at listed
  obtain ⟨e0, there, item⟩ := Option.bind_eq_some_iff.mp listed
  dsimp only [listedItem, ListedItem.evaluated] at item
  have kind := (RootTypes.stage_return stage).1
  have mem := List.mem_of_getElem? there
  have list : es = s0.stmt.kids.filter (·.prod == "expr") := RootTypes.stage_exprs stage
  rw [list] at mem
  obtain ⟨child, prod⟩ := List.mem_filter.mp mem
  have typed := returned_typed reads hf stands kind child (eq_of_beq prod)
  let rd := scopeReads (R.params src) (R.stateParams src) (R.source src) f p.pos
  cases moved : partMove? (scopeAt f p.pos) (.node "return_stmt" [e0]) with
  | none =>
    rw [moved] at item
    obtain rfl := Option.some.inj item
    refine ⟨e0, s0.stmt, rd, id, there, .inl ⟨moved, rfl, rfl⟩, ?_, .inl rfl, typed, ?_⟩
    · unfold rowReads
      rw [stands]
      exact List.mem_append_left _ List.mem_cons_self
    · intro act
      unfold listRow
      rw [there]
      dsimp only [listedItem]
      rw [sc, moved] <;> rfl
  | some m =>
    rw [moved] at item
    dsimp only at item
    split at item
    · rename_i second_
      subst second_
      obtain rfl := Option.some.inj item
      have w : RootTypes.Written e0 := RootTypes.row_written
        (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) (by
          rw [SourceStarts.return_rows kind]
          exact List.mem_filter.mpr ⟨child, prod⟩)
      obtain ⟨one, back⟩ := moved_returned w moved
      refine ⟨e0, m.stmt, savedReads m p.pos (some i) rd, m.written, there, .inr ⟨m, moved, rfl, rfl, rfl⟩,
        ?_, HeldOrigin.staged caller stands stage there moved one, by rw [back]; exact typed, ?_⟩
      · unfold rowReads
        rw [stands, SPt.of_plain caller, RootTypes.save_index stands stage]
        refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩))
        show m ∈ heldMoves (R.params src) (R.source src) f p.pos p.phase
        rw [RootTypes.stage_held stands stage, there, Option.bind_some, moved]
        exact List.mem_cons_self
      · intro act
        unfold listRow
        rw [there]
        dsimp only [listedItem]
        rw [sc, moved] <;> rfl
    · cases item

/-- The call an edge of a stage records, as the edge and the row read it. -/
structure StageCall (R : Reader) (src : SourceProgram) (p : SourcePt) (f : SourceFn)
    (rd : ActReads (R.setting src)) (fuel : Nat) (written : Tree → Tree) (e : Tree) (dc : DeclaredCall (R.setting src))
    (acts : List (Act (R.setting src))) (info : CallInfo (R.setting src)) : Prop where
  name : p.fn = f.name
  found : (R.source src).fn? p.fn = some f
  phase : p.phase = 0 ∨ 20 ≤ p.phase
  reading : ∃ tree, (tree, rd, fuel, p.pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) f p ∧
    HeldOrigin.FromRow (R.params src) (R.source src) f p tree written e
  inside : (p.pos, written e) ∈ typedExprs f
  declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.name e = some dc
  args : ∃ nm result site, callInfoOf rd fuel dc nm result site = some (acts, info)
  row : ∃ (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) (stmt : Tree) (next : SourcePt),
    posInfo f p.pos = some pi ∧
    listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase = some (es, i, second) ∧
    listedExpr pi.scope es i second = some e ∧
    statementRead (R.params src) (R.source src) f p = some (stmt, rd.names, pi.fuel) ∧
    (rowExprs stmt).head? = some e ∧
    ∀ act, sourceRowOf (R.params src) (R.source src) posInfo p act =
        listRow (fun q _ => q) (R.params src) (R.source src) p act pi es i second ∧
      listRow (fun q _ => q) (R.params src) (R.source src) p act pi es i second =
        stageRow (R.params src) (R.source src) p.fn act rd.names pi.fuel e (listSlot act i) next
  opens : (R.symbolic src).opens p = []

theorem stage_call (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {ed : SymEdge (R.setting src)} (stage : Stage R src p f ed)
    {c : SymCall (R.setting src)} (called : ed.call = some c) :
    ∃ rd fuel written e dc, StageCall R src p f rd fuel written e dc ed.acts c.info := by
  obtain ⟨named, he, s0, es, i, second, stands, stage⟩ := stage
  have found : (R.source src).fn? p.fn = some f := by
    rw [named]
    exact _root_.Kernel.DescribeProof.Formed.found_fn reads hf
  have kind := (RootTypes.stage_return stage).1
  have list : es = s0.stmt.kids.filter (·.prod == "expr") := RootTypes.stage_exprs stage
  obtain ⟨e, dc, listed, declared, _⟩ := (symEdges_stage stands stage he).2.1 c called
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧
      pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have stage' : listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase = some (es, i, second) := by
    rw [named, st]
    exact stage
  have edges : ∀ x ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p,
      x ∈ listEdges (R.params src) (R.stateParams src) (R.source src) f p
        (scopeReads (R.params src) (R.stateParams src) (R.source src) f p.pos) (s0.stmt.tokens.length * 4 + 8)
        es i second := by
    intro x hx
    unfold symEdgesOf at hx
    simp only [stands, stage] at hx
    exact hx
  obtain ⟨e0, tree, rd, written, there, branch, tuple, source, typed, row⟩ :=
    stage_origin reads hf caller stands sc stage listed
  have each := listEdges_read (fuel := s0.stmt.tokens.length * 4 + 8) there branch declared
  have whole : ∀ act, sourceRowOf (R.params src) (R.source src) posInfo p act =
      listRow (fun q _ => q) (R.params src) (R.source src) p act pi es i second := by
    intro act
    unfold sourceRowOf sourceRowWith
    simp only [caller, found, info, stage']
  refine ⟨rd, s0.stmt.tokens.length * 4 + 8, written, e, dc,
    ⟨named, found, (RootTypes.stage_return stage).2.1, ⟨tree, tuple, source⟩, typed, declared,
      (each ed (edges ed he)).2 c called, ?_,
      SiteEdges.opens_none reads found fun x hx => (each x (edges x hx)).1⟩⟩
  rcases branch with ⟨moved, rfl, same⟩ | ⟨m, moved, rfl, rfl, rfl⟩
  · subst e
    change partMove? (scopeAt f p.pos) (.node "return_stmt" [e0]) = none at moved
    refine ⟨pi, es, i, second, .node "return_stmt" [e0], { p with phase := afterListed es.length i }, info,
      stage', by rw [sc]; exact listed, ?_, ?_, fun act => ⟨whole act, row act⟩⟩
    · unfold statementRead
      simp only [info, Option.bind_eq_bind, Option.bind_some, stage', there, Option.map_some, Option.pure_def, sc, listedItem,
        moved] <;> rfl
    · have h := List.mem_of_getElem? there
      rw [list] at h
      have is0 := eq_of_beq (List.mem_filter.mp h).2
      rw [SourceStarts.return_rows rfl]
      show ([e0].filter (·.prod == "expr")).head? = some e0
      simp [is0]
  · change partMove? (scopeAt f p.pos) (.node "return_stmt" [e0]) = some m at moved
    refine ⟨pi, es, i, true, m.stmt, { p with phase := afterListed es.length i }, info, stage',
      by rw [sc]; exact listed, ?_, ?_, fun act => ⟨whole act, row act⟩⟩
    · unfold statementRead
      simp only [info, Option.bind_eq_bind, Option.bind_some, stage', there, Option.map_some, Option.pure_def, sc, listedItem,
        moved] <;> rfl
    · have h := List.mem_of_getElem? there
      rw [list] at h
      have w : RootTypes.Written e0 := RootTypes.row_written
        (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) (by
          rw [SourceStarts.return_rows kind]
          exact h)
      exact (congrArg List.head? (moved_returned w moved).1).trans rfl

end Source

end Kernel.DescribeProof.CallPoints
