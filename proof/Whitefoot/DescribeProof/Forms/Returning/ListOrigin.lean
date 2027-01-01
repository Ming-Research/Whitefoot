module

public import Whitefoot.ListedOperands
public import Whitefoot.DescribeProof.Formed.Keys
public import Whitefoot.DescribeProof.Forms.ListTypes
public import Whitefoot.DescribeProof.Forms.Returning.Resuming
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.RootTypes.BindingKeys
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# Incoming edges of a staged return (#2124)

Phase 17 comes only from the final element. At a return statement the
higher phases also come only from the list, even though other statements
use those numbers for tests.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.Formed (prodAt edge_at live_edge)

theorem list_origin {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {fn : SourceFn} {pt : SourcePt} {e : SymEdge σ}
    (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (later : e.dst.phase = 17 ∨ 20 ≤ e.dst.phase ∧ prodAt fn.body e.dst.pos = some "return_stmt") :
    ∃ s0 es i second, stmtAt fn.body pt.pos = some s0 ∧
      listStage? prm src fn.name s0.stmt pt.phase = some (es, i, second) ∧
      ListTarget pt es.length i e.dst.pos e.dst.phase ∧
      e ∈ listEdges prm sp src fn pt (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) es i second := by
  have excluded : ∀ {q}, RootTypes.Lands fn.body q e.dst.pos e.dst.phase → False := by
    intro q lands
    exact later.elim lands.2.1 fun h => lands.2.2.2.1 h.1 h.2
  unfold symEdgesOf at he
  split at he
  · cases he
  · next s0 hs =>
    dsimp only at he
    have prod : prodAt fn.body pt.pos = some s0.stmt.prod := by simp [prodAt, hs]
    split at he
    · next es i second stage =>
      exact ⟨s0, es, i, second, hs, stage, list_target hs e he live, he⟩
    · split at he
      · exact (excluded (RootTypes.stmtEdges_land (pt := pt) prm sp src s0.stmt _ _ prod e he live)).elim
      · next m moves =>
        have prod' : prodAt fn.body pt.pos = some m.stmt.prod :=
          prod.trans (congrArg some (Formed.partMove_prod (statementMove_some moves)).symm)
        split at he
        · split at he
          · cases List.mem_singleton.1 he
            have bad : (11 : Nat) = 17 ∨ 20 ≤ 11 := later.imp_right And.left
            omega
          · cases he
        · split at he
          · obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have alive : e0.exit = none := by split at live <;> exact live
            have lands := RootTypes.stmtEdges_land (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ prod'
              e0 mem alive
            apply False.elim
            apply excluded (q := { pt with phase := 0 })
            split <;> exact lands
          · exact (excluded (RootTypes.stmtEdges_land (pt := pt) prm sp src m.stmt _ _ prod' e he live)).elim

namespace ListStage

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {edge : SymEdge σ} {s0 e : Tree} {es : List Tree} {i : Nat}

/-- Packing can have many syntactically possible predecessors because
every out-of-range index also decodes to phase 17. An actual edge must
have found its item, so the completed count fixes its index. -/
theorem completed_origin (live : edge ∈ Formed.liveEdges prm sp src fn)
    (stands : stmtAt fn.body edge.dst.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : edge.dst.phase = afterListed es.length i) :
    edge.src.pos = edge.dst.pos ∧ ∃ second,
      listStage? prm src edge.src.fn s0.stmt edge.src.phase = some (es, i, second) ∧
      edge ∈ listEdges prm sp src fn edge.src (actReads prm sp src fn edge.src)
        (s0.stmt.tokens.length * 4 + 8) es i second := by
  obtain ⟨mem, alive⟩ := live_edge live
  obtain ⟨at_, named, _⟩ := edge_at _ _ _ fn mem
  have later : edge.dst.phase = 17 ∨ 20 ≤ edge.dst.phase ∧ prodAt fn.body edge.dst.pos = some "return_stmt" := by
    rw [phase]
    unfold afterListed
    split
    · exact .inr ⟨by omega, by simp [prodAt, stands, ret]⟩
    · exact .inl rfl
  obtain ⟨t, xs, j, second, hs, stageAt, ⟨pos, target⟩, member⟩ := list_origin at_ alive later
  rw [← pos, stands] at hs
  obtain rfl := Option.some.inj hs
  have eq := (EntryCalls.stage_facts stageAt).2.1.trans exprs
  subst xs
  have bound : j < es.length := by
    cases found : es[j]? with
    | none => simp [listEdges, found] at member
    | some value => exact (List.getElem?_eq_some_iff.mp found).1
  have same : i = j := by
    rcases target with done | hold
    · have counts := congrArg (count es.length) (phase.symm.trans done)
      rw [finished_count (List.getElem?_eq_some_iff.mp item).1, finished_count bound] at counts
      exact Nat.succ.inj counts
    · unfold afterListed at phase
      split at phase <;> omega
  subst j
  rw [← named] at stageAt
  exact ⟨pos.symm, second, stageAt, member⟩

/-- A holding edge has an odd destination, whereas a completed item
resumes at packing or the next even phase. -/
private theorem no_hold {pt : SourcePt} {fuel : Nat} {rd : ActReads σ}
    (stands : stmtAt fn.body pt.pos = some s0) (item : es[i]? = some e)
    (phase : edge.dst.phase = afterListed es.length i)
    (member : edge ∈ listEdges prm sp src fn pt rd fuel es i false)
    {move : PartMove} (moved : partMove? rd.names (.node "return_stmt" [e]) = some move) : False := by
  simp only [listEdges, item, listedItem, moved, Bool.false_eq_true, ↓reduceIte] at member
  split at member
  · simp only [mkEdge, Option.map_some, Formed.stays_here stands, Option.toList_some,
      List.map_cons, List.map_nil, List.mem_singleton] at member
    rw [member] at phase
    change 20 + 2 * i + 1 = afterListed es.length i at phase
    unfold afterListed at phase
    split at phase <;> omega
  · cases member

theorem producing_phase (live : edge ∈ Formed.liveEdges prm sp src fn)
    (stands : stmtAt fn.body edge.dst.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : edge.dst.phase = afterListed es.length i) :
    edge.src.pos = edge.dst.pos ∧ edge.src.phase =
      (listedItem (scopeAt fn edge.dst.pos) i e).produces := by
  obtain ⟨pos, second, stageAt, member⟩ := completed_origin live stands ret exprs item phase
  have source : stmtAt fn.body edge.src.pos = some s0 := by rw [pos, stands]
  refine ⟨pos, ?_⟩
  rw [← pos]
  dsimp only [ListedItem.produces, ListedItem.resume, listedItem]
  have shape := (stage (pt := edge.src) (s0 := s0) stageAt).2.2.2
  cases moved : partMove? (scopeAt fn edge.src.pos) (.node "return_stmt" [e]) with
  | some move =>
    cases second
    · exact (no_hold source item phase member moved).elim
    · rcases shape with ⟨_, _, bad⟩ | late
      · cases bad
      · exact late
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases shape with ⟨zero, rfl, _⟩ | late
    · exact zero
    obtain ⟨skip, odd⟩ := live_stage_source live source ret (by omega)
    cases second
    · simp only [Bool.false_eq_true, ↓reduceIte] at late
      split <;> omega
    · simp only [↓reduceIte] at late
      obtain ⟨a, found, moves⟩ := odd (by omega)
      rw [exprs, show (edge.src.phase - 20) / 2 = i by omega, item] at found
      cases found
      rw [moved] at moves
      cases moves

/-- The original move behind a binding in the statement's scope. The
binding can outlive the value it held. A query uses just its own item,
including at packing, where every successful save has taken place. -/
def Retained (scope : List (String × String)) (xs : List Tree) (phase j : Nat) (m : PartMove) : Prop :=
  (phase = 17 ∨ 20 + 2 * j + 1 ≤ phase) ∧
    ∃ x, xs[j]? = some x ∧ (listedItem scope j x).move? = some m

theorem retained_save {scope : List (String × String)} {phase j : Nat} {m move : PartMove}
    (start : phase = 0 ∧ i = 0 ∨ phase = 20 + 2 * i)
    (item : es[i]? = some e) (saved : (listedItem scope i e).move? = some move) :
    Retained scope es (listedItem scope i e).resume j m ↔
      Retained scope es phase j m ∨ (j = i ∧ m = move) := by
  have resume : (listedItem scope i e).resume = 20 + 2 * i + 1 := rfl
  rw [resume]
  constructor
  · rintro ⟨time, x, atX, made⟩
    by_cases same : j = i
    · subst j
      have eq := Option.some.inj (atX.symm.trans item)
      subst x
      exact .inr ⟨rfl, Option.some.inj (made.symm.trans saved)⟩
    · exact .inl ⟨by omega, x, atX, made⟩
  · rintro (⟨time, found⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, found⟩
    · exact ⟨.inr (by omega), e, item, saved⟩

/-- Finishing an item, including a call returning to its continuation,
changes the result count but adds or removes no operand binding. -/
theorem retained_completed (live : edge ∈ Formed.liveEdges prm sp src fn)
    (stands : stmtAt fn.body edge.dst.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : edge.dst.phase = afterListed es.length i)
    (j : Nat) (m : PartMove) :
    Retained (scopeAt fn edge.dst.pos) es edge.dst.phase j m ↔
      Retained (scopeAt fn edge.src.pos) es edge.src.phase j m := by
  obtain ⟨pos, produced⟩ := producing_phase live stands ret exprs item phase
  rw [pos, produced, phase]
  unfold Retained
  have bounds : 20 + 2 * i + 1 ≥ (listedItem (scopeAt fn edge.dst.pos) i e).produces ∧
      (listedItem (scopeAt fn edge.dst.pos) i e).produces ≠ 17 := by
    dsimp only [ListedItem.produces, ListedItem.resume, listedItem]
    split <;> first | omega | (split <;> omega)
  constructor
  · rintro ⟨time, x, atX, made⟩
    have valid := (List.getElem?_eq_some_iff.mp atX).1
    have le : j ≤ i := by
      unfold afterListed at time
      split at time <;> omega
    refine ⟨.inr ?_, x, atX, made⟩
    by_cases same : j = i
    · subst j
      have eq := Option.some.inj (atX.symm.trans item)
      subst x
      simp only [ListedItem.produces, made, Option.isSome_some, ↓reduceIte]
      exact Nat.le_refl _
    · dsimp only [ListedItem.produces, ListedItem.resume, listedItem]
      split <;> first | omega | (split <;> omega)
  · rintro ⟨time, found⟩
    refine ⟨?_, found⟩
    unfold afterListed
    split <;> omega

section SavedTypes

open DescribeProof.RootTypes

/-- The typing evidence of one saved operand follows its source item,
even when a different rewrite is active. This describes a binding and
does not assert that the machine still owns the value. -/
structure RetainedOperand (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (fn : SourceFn) (pos : SPos) (xs : List Tree) (phase j k : Nat) (m : PartMove)
    (x : String × Tree) (root : String) (ty : σ.Ty) : Prop where
  retained : Retained (scopeAt fn pos) xs phase j m
  numbered : Numbered m.held
  operand : m.held[k]? = some x
  binding : root = binderName (listedKey j x.1) pos
  typed : (pos, atomExpr (heldAtom x.2)) ∈ typedExprs fn → operandTy sp fn pos (heldAtom x.2) = some ty
  parts : MovesParts σ prm src fn pos m

variable {j k : Nat} {m : PartMove} {x : String × Tree} {root : String} {ty : σ.Ty}

/-- Specialize the saving row's type invariant to the operand selected by
the local rewrite. The saving action and subsequent lookup agree on its key. -/
theorem retained_operand_save {bound : List (String × Owned)} {pt : SourcePt}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pt.pos = some s0)
    (stage : listStage? prm src fn.name s0.stmt pt.phase = some (es, i, false))
    (start : pt.phase = 0 ∧ i = 0 ∨ pt.phase = 20 + 2 * i)
    (item : es[i]? = some e) (saved : (listedItem (scopeAt fn pt.pos) i e).move? = some m)
    (operand : m.held[k]? = some x)
    (want : Want prm sp src fn pt.pos pt.phase (binderName (listedKey i x.1) pt.pos) ty) :
    let it := listedItem (scopeAt fn pt.pos) i e
    (it.saving m).held[k]? = some (listedKey i x.1, x.2) ∧
    (it.names pt.pos m).lookup x.1 = some (binderName (listedKey i x.1) pt.pos) ∧
    RetainedOperand prm sp src fn pt.pos es it.resume i k m x (binderName (listedKey i x.1) pt.pos) ty := by
  have active : m ∈ heldMoves prm src fn pt.pos pt.phase := by
    rw [stage_held stands stage]
    exact Option.mem_toList.2 (Option.bind_eq_some_iff.2 ⟨e, item, saved⟩)
  have number := held_numbered reads hf active
  have hx := List.mem_of_getElem? operand
  obtain ⟨other, slot, y, hy, key, typed, parts⟩ := Want.current reads hf number hx (index := some i) (.inr (by rw [save_index stands stage]; rfl)) want
  have sameMove := held_one active (slots_held slot)
  subst other
  rw [save_index stands stage, Option.map_some] at key
  have localEq : x.1 = y.1 := binder_name (binder_name key)
  have sameOperand := number.one hx hy localEq
  subst y
  have pair := listed_binding_lookup (listedItem (scopeAt fn pt.pos) i e) pt.pos m number operand
  exact ⟨pair.1, pair.2, ⟨(retained_save (j := i) (m := m) start item saved).2 (.inr ⟨rfl, rfl⟩),
    number, operand, rfl, typed, parts⟩⟩

/-- A later save adds its own bindings without replacing earlier evidence. -/
theorem RetainedOperand.save {pos : SPos} {phase : Nat} {move : PartMove}
    (old : RetainedOperand prm sp src fn pos es phase j k m x root ty)
    (start : phase = 0 ∧ i = 0 ∨ phase = 20 + 2 * i)
    (item : es[i]? = some e) (saved : (listedItem (scopeAt fn pos) i e).move? = some move) :
    RetainedOperand prm sp src fn pos es (listedItem (scopeAt fn pos) i e).resume j k m x root ty :=
  { old with retained := (retained_save start item saved).2 (.inl old.retained) }

/-- The actual result edge, including the return from a call, preserves
the same operand number, original atom, binding and type. -/
theorem RetainedOperand.completed
    (old : RetainedOperand prm sp src fn edge.src.pos es edge.src.phase j k m x root ty)
    (live : edge ∈ Formed.liveEdges prm sp src fn)
    (stands : stmtAt fn.body edge.dst.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : edge.dst.phase = afterListed es.length i) :
    RetainedOperand prm sp src fn edge.dst.pos es edge.dst.phase j k m x root ty := by
  have kept := (retained_completed live stands ret exprs item phase j m).2 old.retained
  have pos := (producing_phase live stands ret exprs item phase).1
  rw [pos] at old
  exact { old with retained := kept }

/-- A retained name selects the same source operand even when the two
lookups are made at different continuations of the return. -/
theorem RetainedOperand.unique {pos pos' : SPos} {phase phase' j' k' : Nat}
    {m' : PartMove} {y : String × Tree} {ty' : σ.Ty}
    (a : RetainedOperand prm sp src fn pos es phase j k m x root ty)
    (b : RetainedOperand prm sp src fn pos' es phase' j' k' m' y root ty') :
    pos = pos' ∧ j = j' ∧ k = k' ∧ m = m' ∧ x = y := by
  have key := a.binding.symm.trans b.binding
  rw [a.numbered k x a.operand, b.numbered k' y b.operand] at key
  obtain ⟨rfl, rfl, rfl⟩ := listed_binding_injective key
  obtain ⟨e₁, at₁, made₁⟩ := a.retained.2
  obtain ⟨e₂, at₂, made₂⟩ := b.retained.2
  have same := Option.some.inj (at₁.symm.trans at₂)
  subst e₂
  have move := Option.some.inj (made₁.symm.trans made₂)
  subst m'
  exact ⟨rfl, rfl, rfl, rfl, Option.some.inj (a.operand.symm.trans b.operand)⟩

/-- At collection the exit list contains exactly the bindings retained
by the staged walk. A result slot has no entry of its own here. -/
theorem collection_ends {scope : List (String × String)} {pos : SPos} :
    root ∈ listedOperandEnds scope pos es ↔ ∃ j m, Retained scope es 17 j m ∧
      ∃ x ∈ m.held, root = binderName (listedKey j x.1) pos := by
  rw [listedOperandEnds, List.mem_reverse, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, i⟩, item, inside⟩
    obtain ⟨m, saved, operand⟩ := ListedItem.mem_operandRoots.mp inside
    exact ⟨i, m, ⟨.inl rfl, e, List.mem_zipIdx_iff_getElem?.mp item, saved⟩, operand⟩
  · rintro ⟨j, m, ⟨_, e, item, saved⟩, operand⟩
    refine ⟨(e, j), List.mem_zipIdx_iff_getElem?.mpr item, ?_⟩
    exact ListedItem.mem_operandRoots.mpr ⟨m, saved, operand⟩

theorem RetainedOperand.ends {pos : SPos}
    (a : RetainedOperand prm sp src fn pos es 17 j k m x root ty) :
    root ∈ listedOperandEnds (scopeAt fn pos) pos es :=
  collection_ends.mpr ⟨j, m, a.retained, x, List.mem_of_getElem? a.operand, a.binding⟩

/-- No two cleanup entries can name the same operand. Within an item
use its original numbering, and across items recover the source ordinal. -/
theorem collection_distinct {bound : List (String × Owned)} {pos : SPos} {phase : Nat} {second : Bool}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pos = some s0)
    (stage : listStage? prm src fn.name s0.stmt phase = some (es, i, second)) :
    (listedOperandEnds (scopeAt fn pos) pos es).Nodup := by
  suffices h : (es.zipIdx.flatMap fun (e, j) => (listedItem (scopeAt fn pos) j e).operandRoots pos).Nodup from
    List.pairwise_reverse.mpr (List.Pairwise.imp (fun ne eq => ne eq.symm) h)
  refine Formed.nodup_flatMap Prod.snd _ _ ?_ ?_ ?_
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt
    rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_zipIdx]
    simpa using Nat.ne_of_lt lt
  · rintro ⟨e, j⟩ mem
    have atJ := List.mem_zipIdx_iff_getElem?.mp mem
    let it := listedItem (scopeAt fn pos) j e
    change (it.operandRoots pos).Nodup
    cases saved : it.move? with
    | none => simp [ListedItem.operandRoots, saved]
    | some m =>
      have active : m ∈ heldMoves prm src fn pos (20 + 2 * j) := by
        have row := (stage_next stage).2 (20 + 2 * j) (by omega)
        dsimp only at row
        rw [show (20 + 2 * j - 20) / 2 = j by omega] at row
        rw [stage_held stands row]
        exact Option.mem_toList.mpr (Option.bind_eq_some_iff.mpr ⟨e, atJ, saved⟩)
      have number := held_numbered reads hf active
      simp only [ListedItem.operandRoots, saved, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ListedItem.names, List.map_map]
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb lt eq
      rw [List.getElem_map, List.getElem_map] at eq
      have aa : a < m.held.length := by simpa using ha
      have bb : b < m.held.length := by simpa using hb
      have localEq : m.held[a].1 = m.held[b].1 := binder_name (binder_name eq)
      rw [number a _ (List.getElem?_eq_getElem aa), number b _ (List.getElem?_eq_getElem bb)] at localEq
      exact Nat.ne_of_lt lt (held_number localEq)
  · rintro ⟨e, a⟩ _ ⟨t, b⟩ _ r ha hb
    obtain ⟨_, _, _, _, left⟩ := ListedItem.mem_operandRoots.mp ha
    obtain ⟨_, _, _, _, right⟩ := ListedItem.mem_operandRoots.mp hb
    exact (List.cons.inj (binder_position (binder_name (left.symm.trans right)))).1

end SavedTypes

open DescribeProof.RootTypes in
private theorem declared_item {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (hf : fn ∈ src.fns) {pt : SourcePt} {second : Bool}
    (stands : stmtAt fn.body pt.pos = some s0)
    (stageAt : listStage? prm src fn.name s0.stmt pt.phase = some (es, i, second))
    (item : es[i]? = some e) (inside : (pt.pos, e) ∈ typedExprs fn)
    (value : Tree) (dc : DeclaredCall σ)
    (chosen : value = e ∨ ∃ move, partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = some move ∧
      value = (rowExprs move.stmt).headD e)
    (called : declaredCall? prm sp src fn.name value = some dc) :
    ∀ ty, sp.exprTy fn pt.pos e = some ty → dc.decl.resultTy = ty := by
  intro ty type
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  have check : ∀ move : PartMove, HeldAtoms move.held → move.written value = e → dc.decl.resultTy = ty := by
    intro move atoms restore
    have row : RowReads prm sp src fn pt.pos move False
        (heldReads move pt.pos (scopeReads prm sp src fn pt.pos)) :=
      ⟨fun _ => rfl, atoms, fun bad => bad.elim⟩
    exact (evals reads laws hf map row (e := value) (ty := ty) (by rw [restore]; exact inside)
      (by rw [restore]; exact type)).decl called
  rcases chosen with rfl | ⟨move, moved, rfl⟩
  · exact check noMove HeldAtoms.nil (written_none rfl _)
  · have mem : move ∈ heldMoves prm src fn pt.pos pt.phase := by
      rw [stage_held stands stageAt]
      exact Option.mem_toList.2 (Option.bind_eq_some_iff.2 ⟨e, item, moved⟩)
    have held := held_reads (body_derived reads hf) stands mem
    refine check move (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) ?_
    have row : e ∈ rowExprs s0.stmt := by
      obtain ⟨ret, exprs, _⟩ := EntryCalls.stage_facts stageAt
      simp only [rowExprs, ret, ← exprs]
      exact List.mem_of_getElem? item
    have W := row_written (root_of (stmt_derived reads hf stands)) row
    obtain ⟨ck, call, _⟩ := declared_decl called
    have form := ValueRow.held (base := actReads prm sp src fn pt) (pos := pt.pos)
      (s := s0.stmt) (e := e) (i := i) (second := true) move moved rfl
    obtain ⟨_, _, same, _⟩ := ValueRow.source_call (s0 := s0) (fn := fn) (pt := pt) form W call
    exact same.back

/-- A declared call on the value row names a result, whether or not
the row rewrites the operands. The continuation receives no passed
points between the call and the result slot. -/
private theorem supplies_result {ty : Option σ.Ty} {pt : SourcePt} {fuel : Nat} {rd : ActReads σ} {second : Bool}
    (stands : stmtAt fn.body pt.pos = some s0) (item : es[i]? = some e)
    (phase : edge.dst.phase = afterListed es.length i)
    (member : edge ∈ listEdges prm sp src fn pt rd fuel es i second)
    (original : (declaredCall? prm sp src fn.name e).isSome = true)
    (held : ∀ move, partMove? rd.names (.node "return_stmt" [e]) = some move →
      (declaredCall? prm sp src fn.name ((rowExprs move.stmt).headD e)).isSome = true)
    (check : ∀ value dc, (value = e ∨ ∃ move, partMove? rd.names (.node "return_stmt" [e]) = some move ∧
      value = (rowExprs move.stmt).headD e) → declaredCall? prm sp src fn.name value = some dc →
      ∀ t, ty = some t → dc.decl.resultTy = t) :
    edge.passed = [] ∧ ∃ c, edge.call = some c ∧ c.info.result = stageName pt "result" ∧
      ∀ t, ty = some t → c.info.resultTy = t := by
  have finish : ∀ move, partMove? rd.names (.node "return_stmt" [e]) = some move → second = true := by
    intro move moves
    cases second
    · exact (no_hold stands item phase member moves).elim
    · rfl
  revert member
  unfold listEdges
  extract_lets nm value
  intro member
  have supplied : ∀ r t leaves, (declaredCall? prm sp src fn.name t).isSome = true →
      (t = e ∨ ∃ move, partMove? rd.names (.node "return_stmt" [e]) = some move ∧
        t = (rowExprs move.stmt).headD e) →
      edge ∈ value r t leaves → edge.passed = [] ∧ ∃ c, edge.call = some c ∧
        c.info.result = stageName pt "result" ∧ ∀ u, ty = some u → c.info.resultTy = u := by
    intro r t leaves declared chosen mem
    obtain ⟨dc, decl⟩ := Option.isSome_iff_exists.mp declared
    simp only [value, decl] at mem
    split at mem
    · next made =>
      simp only [mkEdge, Option.map_some, Formed.stays_here stands, Option.toList_some,
        List.map_cons, List.map_nil, List.mem_singleton] at mem
      subst edge
      exact ⟨rfl, _, rfl, (RootTypes.info_result made).1, fun u hu =>
        (RootTypes.info_result made).2.trans (check t dc chosen decl u hu)⟩
    · cases mem
  cases moves : partMove? rd.names (.node "return_stmt" [e]) with
  | none =>
    simp only [item, listedItem, moves] at member
    exact supplied _ _ _ original (.inl rfl) member
  | some move =>
    simp only [item, listedItem, moves, finish move moves, ↓reduceIte] at member
    exact supplied _ _ _ (held move moves) (.inr ⟨move, moves, rfl⟩) member

theorem call_origin {pt : SourcePt} {x : String} {bound : List (String × Owned)}
    (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : fn ∈ src.fns)
    (inside : (pt.pos, e) ∈ typedExprs fn)
    (stands : stmtAt fn.body pt.pos = some s0) (ret : s0.stmt.prod = "return_stmt")
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (item : es[i]? = some e) (phase : pt.phase = afterListed es.length i)
    (name : (listedValues prm sp src fn.name pt.pos (scopeAt fn pt.pos) es)[i]? = some x)
    (original : (declaredCall? prm sp src fn.name e).isSome = true)
    (held : ∀ move, partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = some move →
      (declaredCall? prm sp src fn.name ((rowExprs move.stmt).headD e)).isSome = true) :
    ∃ producer, ∀ ed ∈ Formed.liveEdges prm sp src fn, ed.dst = pt →
      ed.src.pos = pt.pos ∧ ed.src.phase = producer ∧ ed.passed = [] ∧
        ∃ c, ed.call = some c ∧ c.info.result = x ∧ ∀ t, sp.exprTy fn pt.pos e = some t → c.info.resultTy = t := by
  refine ⟨(listedItem (scopeAt fn pt.pos) i e).produces, ?_⟩
  intro ed live dst
  subst pt
  obtain ⟨pos, produced⟩ := producing_phase live stands ret exprs item phase
  obtain ⟨_, second, stageAt, member⟩ := completed_origin live stands ret exprs item phase
  refine ⟨pos, produced, ?_⟩
  have source : stmtAt fn.body ed.src.pos = some s0 := by rw [pos, stands]
  have result : stageName ed.src "result" = x := by
    rw [listed_name _ _ _ _ _ _ item] at name
    unfold stageName
    rw [produced, pos]
    simpa only [original, ↓reduceIte] using Option.some.inj name
  rw [← result]
  rw [← pos] at held inside ⊢
  rw [(edge_at _ _ _ fn (live_edge live).1).2.1] at stageAt
  exact supplies_result source item phase member original held
    (declared_item reads laws hf (pt := ed.src) source stageAt item inside)

end ListStage

theorem Here.packing_return {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (phase : f.point.phase = 17) :
    s0.stmt.prod = "return_stmt" ∧ 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length := by
  obtain ⟨e, he, dst⟩ := h.incoming_edge accepts reads laws (by omega)
  obtain ⟨mem, live⟩ := live_edge he
  obtain ⟨t, es, i, second, hs, stage, target, _⟩ :=
    list_origin (edge_at _ _ _ fn mem).1 live (.inl (by rw [dst]; exact phase))
  rw [← target.1, dst, h.stands] at hs
  cases Option.some.inj hs
  obtain ⟨kind, rfl, many, _⟩ := EntryCalls.stage_facts stage
  exact ⟨kind, many⟩

end Kernel.FormsProof
