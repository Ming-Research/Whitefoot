module

public import Whitefoot.DescribeProof.CallPoints
public import Whitefoot.DescribeProof.Forms.ListValues
public import Whitefoot.DescribeProof.Forms.Routes
public import Whitefoot.DescribeProof.RootTypes.Backed

/-!
# The row that evaluates an item of a returned list (part L8, #2122)

A row over held operands calls what the source's expression calls
(`written_declared`), so it calls a declared function exactly where the source
does. A stage that calls one is a point with a call (`stage_passes`), and every
other stage goes on by its edge (`stage_continues`).
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed

section Calls

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {m : PartMove} {t : Tree}

/-- An expression that calls a declared function is one call. -/
theorem declared_call {caller : String} {dc : DeclaredCall σ} (h : declaredCall? prm sp src caller t = some dc) :
    ∃ ck, t.kids = [.node "call" ck] := by
  rcases declared_cases h with ⟨_, _, _, called, _⟩ | ⟨_, _, _, _, inst, _⟩ | ⟨ck, _, _, _, _, _, kids, _⟩
  · unfold callOf at called
    split at called
    · next ck kids => exact ⟨ck, kids⟩
    · cases called
  · obtain ⟨ck, _, kids, _⟩ := instance_shape inst
    exact ⟨ck, kids⟩
  · exact ⟨ck, kids⟩

/-- Whether a call is one of a declared function is told by its markers, what
its callee resolves to and the instance it names. -/
theorem declared_alike {caller : String} {ck ck' : List Tree}
    (tail : hasLeaf ck' "musttail" = hasLeaf ck "musttail") (spawn : hasLeaf ck' "spawn" = hasLeaf ck "spawn")
    (callee : resolveCall prm src (.node "call" ck') = resolveCall prm src (.node "call" ck))
    (inst : instanceAt prm caller (.node "call" ck') = instanceAt prm caller (.node "call" ck))
    (h : (declaredCall? prm sp src caller (.node "expr" [.node "call" ck])).isSome = true) :
    (declaredCall? prm sp src caller (.node "expr" [.node "call" ck'])).isSome = true := by
  have function : ∀ {g as}, callOf prm src (.node "expr" [.node "call" ck]) = some (g, as) →
      ∃ as', callOf prm src (.node "expr" [.node "call" ck']) = some (g, as') := by
    intro g as called
    simp only [callOf, Tree.kids] at called ⊢
    rw [tail, spawn, callee]
    split at called
    · cases called
    · next plain =>
      rw [ite_eq_right plain]
      split at called
      · obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 called
        cases eq
        simp only [found, Option.map_some]
        exact ⟨_, rfl⟩
      · cases called
  have target : ∀ {t as}, instanceOf? prm src caller none (.node "expr" [.node "call" ck]) = some (t, as) →
      ∃ as', instanceOf? prm src caller none (.node "expr" [.node "call" ck']) = some (t, as') := by
    intro t as named
    have marks : (["musttail", "spawn"].any fun m => hasLeaf ck' m != ((none : Option String) == some m)) =
        (["musttail", "spawn"].any fun m => hasLeaf ck m != ((none : Option String) == some m)) := by
      simp only [List.any_cons, List.any_nil, tail, spawn]
    simp only [instanceOf?, Tree.kids] at named ⊢
    rw [marks, callee, inst]
    split at named
    · cases named
    · next plain =>
      rw [ite_eq_right plain]
      split at named
      · obtain ⟨t', found, eq⟩ := Option.map_eq_some_iff.1 named
        cases eq
        simp only [found, Option.map_some]
        exact ⟨_, rfl⟩
      · cases named
  obtain ⟨dc, some_⟩ := Option.isSome_iff_exists.1 h
  rcases declared_cases some_ with ⟨g, as, d, called, found, _⟩ | ⟨t, as, d, _, named, found, _⟩ |
    ⟨ck0, row, d, _, _, _, kids, plain, resolved, found, _⟩
  · obtain ⟨as', called'⟩ := function called
    unfold declaredCall?
    rw [called']
    simp only [found, Option.map_some, Option.isSome_some]
  · obtain ⟨as', named'⟩ := target named
    unfold declaredCall?
    rw [named']
    cases called' : callOf prm src (.node "expr" [.node "call" ck']) with
    | none => simp only [found, Option.map_some, Option.isSome_some]
    | some r => rw [callOf_instance called'] at named'; cases named'
  · have kids : [Tree.node "call" ck] = [.node "call" ck0] := kids
    cases kids
    have plain' : (hasLeaf ck' "musttail" || hasLeaf ck' "spawn") = false := by rw [tail, spawn]; exact plain
    have here := callee.trans resolved
    have none1 : callOf prm src (.node "expr" [.node "call" ck']) = none := by
      simp only [callOf, Tree.kids, here, ite_self]
    have none2 : instanceOf? prm src caller none (.node "expr" [.node "call" ck']) = none := by
      simp only [instanceOf?, Tree.kids, here, ite_self]
    unfold declaredCall?
    rw [none1, none2]
    simp only [Tree.kids, plain', here, found, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.isSome_some]

/-- The expression the source wrote calls a declared function exactly where the
row's does. -/
theorem written_declared (atoms : RootTypes.HeldAtoms m.held) (caller : String) (is : t.prod = "expr") :
    (declaredCall? prm sp src caller (m.written t)).isSome = (declaredCall? prm sp src caller t).isSome := by
  obtain ⟨vs, rfl⟩ := RootTypes.node_of is (by decide)
  rw [RootTypes.written_node (by decide) (by decide)]
  have alike : ∀ ck, vs = [.node "call" ck] →
      (declaredCall? prm sp src caller (.node "expr" (vs.map m.written))).isSome =
        (declaredCall? prm sp src caller (.node "expr" vs)).isSome := by
    rintro ck rfl
    rw [List.map_cons, List.map_nil, RootTypes.written_node (by decide) (by decide)]
    have tail := RootTypes.leaf_back atoms "musttail" ck
    have spawn := RootTypes.leaf_back atoms "spawn" ck
    have callee := RootTypes.resolve_written (prm := prm) (src := src) atoms ck
    have inst := RootTypes.instance_written (prm := prm) atoms caller ck
    exact Bool.eq_iff_iff.2 ⟨declared_alike tail.symm spawn.symm callee.symm inst.symm,
      declared_alike tail spawn callee inst⟩
  cases right : declaredCall? prm sp src caller (.node "expr" vs) with
  | some dc =>
    obtain ⟨ck, kids⟩ := declared_call right
    rw [alike ck kids, right]
  | none =>
    cases left : declaredCall? prm sp src caller (.node "expr" (vs.map m.written)) with
    | none => rfl
    | some dc =>
      obtain ⟨ck, kids⟩ := declared_call left
      have kids : vs.map m.written = [.node "call" ck] := kids
      obtain ⟨v, rfl, same⟩ := List.map_eq_singleton_iff.1 kids
      have prod : v.prod = "call" := by rw [← RootTypes.written_prod atoms v, same] <;> rfl
      obtain ⟨ks, rfl⟩ := RootTypes.node_of prod (by decide)
      have both := alike ks rfl
      rw [left, right] at both
      exact absurd both (by simp)

end Calls

section Rows

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {st0 : State (R.setting program)}
  {inputs : SValuation → Prop} {fn : SourceFn} {s0 e value stmt : Tree} {es : List Tree} {i : Nat} {second : Bool}
  {written : Tree → Tree} {gone : List String} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {rd : ActReads (R.setting program)}

/-- The item's row calls a declared function exactly where the item does. -/
theorem ValueRow.declared (here : Here R program m prior s f strand fn s0 st0 inputs) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone) :
    (declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name e).isSome =
      (declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value).isSome := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) stageAt
  have mem := List.mem_of_getElem? item
  rw [← exprs] at mem
  have inside : e ∈ rowExprs s0.stmt := by simp only [rowExprs, ret]; exact mem
  have W := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads here.mem here.stands)) inside
  cases form with
  | direct => rfl
  | held move moves later =>
    have moves' : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move := moves
    have kids : RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [W.prod])
    obtain ⟨ops, shape, _, back, _⟩ := moved_written moves' kids.rows W
    have moved : RowKids (withOperands e ops) move.stmt := by
      rw [shape]
      refine kids.moved W.prod fun c eq => ?_
      rw [eq]
      exact withOperands_one c ops
    rw [here.named] at stageAt
    have held := RootTypes.stage_held here.stands stageAt
    rw [item, Option.bind_some, moves'] at held
    have atoms : RootTypes.HeldAtoms move.held := by
      intro x hx
      have all := RootTypes.held_reads (RootTypes.body_derived reads here.mem) here.stands
        (by rw [held]; exact List.mem_cons_self) x hx
      exact ⟨all.1, all.2.1⟩
    rw [moved.rows]
    have same := written_declared (prm := R.params program) (sp := R.stateParams program) (src := R.source program)
      atoms fn.name moved.prod
    rw [back] at same
    exact same

/-- The edges of a stage's point are those of its item. -/
theorem stage_edges (here : Here R program m prior s f strand fn s0 st0 inputs)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second)) :
    symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point =
      listEdges (R.params program) (R.stateParams program) (R.source program) fn f.point
        (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
        (s0.stmt.tokens.length * 4 + 8) es i second := by
  unfold symEdgesOf
  simp only [here.stands, ← here.named, stageAt]
  rfl

/-- A stage evaluates an item of its list. -/
theorem stage_item (here : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second)) :
    ∃ e, es[i]? = some e := by
  cases item : es[i]? with
  | some e => exact ⟨e, rfl⟩
  | none =>
    have nonempty := (here.listed accepts reads).1
    rw [stage_edges here stageAt] at nonempty
    exact (nonempty (by simp only [listEdges, item])).elim

/-- A stage whose item calls a declared function is a point with a call. -/
theorem stage_passes (here : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone) {dc : DeclaredCall (R.setting program)}
    (decl : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value = some dc) :
    PassesCall (R.symbolic program) (SPt.of f.point) := by
  obtain ⟨edge, mem⟩ := List.exists_mem_of_ne_nil _ (here.listed accepts reads).1
  obtain ⟨pi, info, stmtEq, _⟩ := position_info here.stands
  have ret := (stage (pt := f.point) (s0 := s0) stageAt).1
  have at_ := mem
  rw [stage_edges here stageAt] at at_
  obtain ⟨_, _, _, _, _, _, _, call, goes⟩ := form.call_edge here.stands here.caller info (by rw [stmtEq]; exact ret)
    (by rw [stmtEq]; exact statement_grown reads here.mem here.stands) stageAt item decl at_
  obtain ⟨hf, source, live⟩ := edge_live accepts reads here.caller here.state here.fn_ mem goes
  rw [← source]
  exact EntryCalls.edge_continues accepts reads hf (.inl live) (by rw [call]; exact Option.some_ne_none _)

/-- A stage that evaluates its item and calls no declared function goes on by
its edge. -/
theorem noncall_row (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value = none) :
    Continues R program env m prior s f strand := by
  cases object : objectOf (R.params program) (R.source program) value with
  | some pair =>
    obtain ⟨op, args⟩ := pair
    obtain ⟨a, rfl⟩ := object_arity here premises.accepts premises.reads stageAt item form object
    exact (object_row premises free reach within others here expressions writes jumps stageAt item form object).1
  | none =>
    have plain : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name e = none := by
      have same := form.declared here premises.reads stageAt item
      rw [undeclared] at same
      exact Option.not_isSome_iff_eq_none.1 fun some_ => by
        rw [some_] at same
        exact absurd same (by simp)
    obtain ⟨_, inside, name⟩ := ordinary_source here premises.accepts premises.reads premises.laws stageAt item form
      plain object
    exact (ordinary_row premises free reach others here expressions writes jumps stageAt item form undeclared object
      inside name).1

/-- A stage either holds the operands of its item's part move or evaluates the
item. One that evaluates it at a point with no call goes on by its edge. -/
theorem stage_continues (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R program env m prior) (here : Here R program m prior s f strand fn s0 st0 inputs)
    (expressions : ExpressionsTake R program env start m prior) (writes : WritesTake R program env start m prior)
    (jumps : PlainJump R program m f strand)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (uncalled : ¬ PassesCall (R.symbolic program) (SPt.of f.point)) :
    (second = false ∧ ∃ e move, es[i]? = some e ∧
        partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move) ∨
      Continues R program env m prior s f strand := by
  obtain ⟨e, item⟩ := stage_item here premises.accepts premises.reads stageAt
  let base := actReads (R.params program) (R.stateParams program) (R.source program) fn f.point
  have done : ∀ {stmt value : Tree} {rd : ActReads (R.setting program)} {written : Tree → Tree} {gone : List String},
      ValueRow base f.point.pos s0.stmt e i second stmt rd written value gone →
        Continues R program env m prior s f strand := by
    intro stmt value rd written gone form
    cases decl : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value with
    | some dc => exact (uncalled (stage_passes here premises.accepts premises.reads stageAt item form decl)).elim
    | none =>
      exact noncall_row premises free reach within others here expressions writes jumps stageAt item form decl
  cases moves : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) with
  | none => exact .inr (done (.direct moves))
  | some move =>
    cases turn : second with
    | true => exact .inr (done (.held move moves turn))
    | false => exact .inl ⟨rfl, e, move, item, moves⟩

end Rows

end Kernel.FormsProof.ListStage
