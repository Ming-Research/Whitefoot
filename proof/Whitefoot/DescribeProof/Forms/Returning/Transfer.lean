module

import all Init.Data.Repr
public import Whitefoot.DescribeProof.Forms.Returning.CallRows
public import Whitefoot.DescribeProof.Forms.Returning.Ordinary
public import Whitefoot.DescribeProof.TransferRows

/-!
# A return of a self-tail call (#2202)

The row of such a return transfers the activation [FN-10]. Where the function
starts calls, the row first waits for them to join: its one edge goes to
phase 16, and the held values a part move saved stay for the row there to read
(`transfer_edges`, `Here.transfer_step`). Elsewhere each edge has the call, so
the code has a continuation and the step asks nothing of the row's end.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s e : Tree} {as : List Tree} {rd : ActReads σ}
  {fuel : Nat}

/-- The edge to the join that a transfer waits for. -/
def joining (p : SourcePt) (name : String) : SymEdge σ :=
  { src := p, k := 0, dst := { fn := name, pos := p.pos, phase := 16 }, passed := [], acts := [], owns := [] }

set_option maxHeartbeats 1000000 in
/-- The first edges of a return of a self-tail call: none, the one to the join
it waits for, or those with the call. -/
theorem transfer_edges (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (self : tailArgs prm src fn e = some as) (object : objectOf prm src e = none) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel = [] ∨
    (atomicAround fn.body pos = none ∧ startsWhole fn.body = true ∧
      stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel =
        mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (some ((pos, 16), [])) [] none []) ∨
    ∀ ed ∈ stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel, ed.call ≠ none := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  cases made : declaredTail? prm sp src fn e with
  | none =>
    have declared : declaredCall? prm sp src fn.name e = none := (tail_plain self fn.name).2
    have never : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"value"}" e = none := by
      cases gives : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"value"}" e with
      | none => rfl
      | some r =>
        rw [no_tail gives fn] at self
        cases self
    left
    simp only [stmtEdges, early0, test, kind, one, made, declared, object, never, Option.getD_none, ↓reduceIte]
  | some dc =>
    by_cases atomic : (atomicAround fn.body pos).isSome = true
    · left
      simp only [stmtEdges, early0, test, kind, one, made, atomic, Option.getD_none, ↓reduceIte]
    by_cases joins : startsWhole fn.body = true
    · refine .inr (.inl ⟨by simpa using atomic, joins, ?_⟩)
      simp only [stmtEdges, early0, test, kind, one, made, atomic, joins, Option.getD_none, Bool.false_eq_true,
        ↓reduceIte]
    · refine .inr (.inr fun ed mem => ?_)
      have ends : dc.endsRow = true := CallEdges.declared_tail_ends made
      simp only [stmtEdges, early0, test, kind, one, made, atomic, joins, ends, Bool.true_or, Option.getD_none,
        Bool.false_eq_true, ↓reduceIte] at mem
      split at mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        exact Option.some_ne_none _
      · cases mem

end Edges

/-- A value a part move saved is kept apart from the result. -/
theorem held_apart {move : PartMove} (numbered : Numbered move.held) {pos : SPos} {x : String}
    (mem : x ∈ heldNames move pos) : x ≠ hiddenName "result" pos := by
  obtain ⟨z, there, rfl⟩ := held_name mem
  intro eq
  have same : z.1 = "#" ++ "result" := binder_name eq
  obtain ⟨i, at_⟩ := List.getElem?_of_mem there
  have number : z.1 = "#held" ++ toString i := numbered i z at_
  have chars : "#held".toList ++ (toString i).toList = ("#" ++ "result").toList := by
    rw [← String.toList_append, ← number, same]
  have left : "#held".toList = ['#', 'h', 'e', 'l', 'd'] := by decide +kernel
  have right : ("#" ++ "result").toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] := by decide +kernel
  rw [left, right] at chars
  simp at chars

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The row past the join evaluates the arguments first, so it lists no slot of
an earlier row. -/
theorem Here.joined_slots (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (joined : CallEdges.TransferAt (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 16, none⟩ s0)
    (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) (⟨fn.name, f.point.pos, 16, none⟩ : SourcePt) act) ⟨fn.name, f.point.pos, 16, none⟩
      act = [] := by
  have found : (R.source src).fn? fn.name = some fn := by
    have here := h.fn_
    rw [h.named] at here
    exact here
  refine SitePlaces.no_slots_kept (.inr (.inr (.inr (.inr rfl))))
    (row_begins (d := ⟨fn.name, f.point.pos, 16, none⟩) reads rfl (show (16 : Nat) ≠ 2 by decide)
      (show (16 : Nat) ≠ runLeavePhase by decide) (show (16 : Nat) ≠ loopLaunchPhase by decide) ?_)
  obtain ⟨fuel, tree, e, as, _, _, _, _, row⟩ := joined.row rfl found h.stands act
  rw [row]
  refine FirstReads.transfer_begins ?_
  intro x r look eq
  have same : r = hiddenName "result" f.point.pos := (Root.binding.inj eq).2
  have outer : ∀ {y : String}, List.lookup y (scopeAt fn f.point.pos) = some r → False := by
    intro y is
    have plain := (SourceNames.scopeAt (FirstReads.reads_unhashed reads h.mem) f.point.pos).lookup is
    rw [same] at plain
    exact FirstReads.hidden_hashed "result" f.point.pos plain
  cases moves : partMove? (scopeAt fn f.point.pos) s0.stmt with
  | none =>
    rw [CallEdges.rowNames_whole moves] at look
    exact outer look
  | some move =>
    rw [CallEdges.rowNames_moved moves, List.lookup_append] at look
    cases held : List.lookup x (move.names f.point.pos) with
    | none =>
      rw [held, Option.none_or] at look
      exact outer look
    | some r' =>
      rw [held, Option.some_or] at look
      obtain rfl := Option.some.inj look
      obtain ⟨p, mem, last⟩ := SourceNames.lookup_mem held
      have numbered : Numbered move.held :=
        (partMove_restored moves fun e he => row_written (root_of (stmt_derived reads h.mem h.stands)) he).1
      exact held_apart numbered (List.mem_map.2 ⟨p, mem, last⟩) same

/-- **A return of a self-tail call takes its step**, from either of its rows:
`g` is what the point's edges make of those of the statement at phase 0. -/
theorem Here.transfer_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received) {stmt e : Tree} {as : List Tree}
    {rd : ActReads (R.setting src)} {fuel : Nat} {pi : PosInfo} (g : SymEdge (R.setting src) → SymEdge (R.setting src))
    (image : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ stmt rd
        fuel).map g)
    (calls : ∀ ed, ed.call ≠ none → (g ed).call ≠ none)
    (waits : g (joining ⟨fn.name, f.point.pos, 0, none⟩ fn.name) = joining f.point fn.name)
    (prod : s0.stmt.prod = "return_stmt") (kind : stmt.prod = "return_stmt")
    (one : stmt.kids.filter (·.prod == "expr") = [e])
    (self : tailArgs (R.params src) (R.source src) fn e = some as) (object : objectOf (R.params src) (R.source src) e = none)
    (rewritten : CallEdges.Rewritten fn ⟨fn.name, f.point.pos, 16, none⟩ s0 stmt)
    (ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase) (same : pi.stmt = stmt)
    (rowed : (R.code src).preparationNames f.point = none →
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act =
        stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 0, none⟩ f.act fn pi)
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have away : DescribeProof.Formed.prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0 := fun is => by
    simp [prodAt, h.stands, prod] at is
  have plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rw [prod]
    decide
  rcases transfer_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn)
    (name := fn.name) (pos := f.point.pos) (caller := none) (rd := rd) (fuel := fuel) kind one self object with
    none_ | ⟨outside, starts, edges⟩ | called
  · refine absurd ?_ (h.listed premises.accepts premises.reads).1
    rw [image, none_]
    rfl
  · have quiet : leavingRootsBy posInfo fn f.point.pos 0 f.point.pos 16 [] = [] :=
      leaving_same h.stands (by rw [prod]; decide) (by decide) rfl
        ((level_scope_of (p := 0) h.stands plain rfl (by decide) (by decide)).trans
          (level_scope_of (p := 16) h.stands plain rfl (by decide) (by decide)).symm)
    rw [mkEdge_here h.stands quiet] at edges
    have mem : joining f.point fn.name ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
      rw [image, edges]
      exact List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, waits⟩
    rcases h.source_or_blocked ordinary jumps with ⟨role, source⟩ | blocked
    case inr => exact ⟨away, blocked _ _⟩
    refine ⟨away, ?_⟩
    rw [source, rowed role, stmtRow_tail_join (pt := ⟨fn.name, f.point.pos, 0, none⟩) (by rw [same]; exact kind)
      (by rw [same]; exact one) self outside rfl starts]
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) premises.validity
    have empty := h.joined_slots premises.reads ⟨rfl, outside, starts, stmt, e, as, rewritten, kind, one, self⟩ f.act
    refine does_finish fun _ => Or.inl ⟨joining f.point fn.name, mem, rfl, rfl, rfl, rfl, [], [], [], [], [],
      R.reading src m prior s f, inputs, {
        acts := ⟨[], rfl, .refl _⟩
        along := h.along
        places := fun _ => rfl
        early := fun _ mem => by cases mem
        leaves := fun _ _ _ eq => by simp at eq
        extras := fun _ h => by cases h
        bound := fun _ h => by cases h
        leads := .inl ⟨.inr rfl, rfl⟩
        hidden := fun _ h => by cases h
        left := .same stood.valid [] }, fun v _ _ => ?_⟩
    rw [h.own]
    show slotsAgree (R.setting src) _ v _ f.act (hiddenSlots (R.params src) (R.stateParams src) (R.source src)
      (R.symbolic src) (Code.rowAt (R.code src) (⟨fn.name, f.point.pos, 16, none⟩ : SourcePt) f.act)
      ⟨fn.name, f.point.pos, 16, none⟩ f.act) = true
    rw [empty]
    rfl
  · have passes := h.passes premises.accepts premises.reads fun ed mem => by
      rw [image] at mem
      obtain ⟨ed0, mem0, rfl⟩ := List.mem_map.1 mem
      exact calls ed0 (called ed0 mem0)
    exact ⟨away, fun _ _ _ _ no => (no passes).elim, stops passes⟩

/-- A self-tail call in the first row of a return. -/
theorem Here.first_transfer (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt) (zero : f.point.phase = 0)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name pi.stmt = .returning)
    (kind : pi.stmt.prod = "return_stmt") {e : Tree} (one : pi.stmt.kids.filter (·.prod == "expr") = [e])
    {as : List Tree} (self : tailArgs (R.params src) (R.source src) fn e = some as)
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have point : f.point = ⟨fn.name, f.point.pos, 0, none⟩ := RootTypes.source_same h.named rfl zero h.caller
  refine h.transfer_step premises (pi := pi) (rd := rd) (fuel := fuel) id ?_ (fun _ is => is)
    (congrArg (fun p => joining p fn.name) point.symm) (read.kind.symm.trans kind) kind one self
    ((returning_opening opening).1 e (by simp [rowExprs, kind, one])).1 ?_ (by rw [zero]; decide) rfl
    (fun _ => (read.row f.act).trans (congrArg (fun p => stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
      p f.act fn pi) point)) stops jumps
  · rw [List.map_id]
    exact read.edges.trans (congrArg (fun p => stmtEdges (R.params src) (R.stateParams src) (R.source src) fn p
      pi.stmt rd fuel) point)
  · cases moves : partMove? (scopeAt fn f.point.pos) s0.stmt with
    | none => exact .inl ⟨moves, statement.symm.trans (RootTypes.rowStmt_none moves)⟩
    | some move => exact .inr ⟨move, moves, statement.symm.trans (RootTypes.rowStmt_some moves)⟩

/-- A self-tail call in the second row of a return, whose operands a part move
saved. -/
theorem Here.second_transfer (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {move : PartMove}
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning)
    (kind : move.stmt.prod = "return_stmt") {e : Tree} (one : move.stmt.kids.filter (·.prod == "expr") = [e])
    {as : List Tree} (self : tailArgs (R.params src) (R.source src) fn e = some as)
    (stops : PassesCall (R.symbolic src) (SPt.of f.point) →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have prod : s0.stmt.prod = "return_stmt" := (partMove_prod moves).symm.trans kind
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  rcases h.source_or_blocked ordinary jumps with ⟨role, _⟩ | blocked
  case inr =>
    exact ⟨fun _ => by rw [second]; decide, blocked _ _⟩
  obtain ⟨pi, _, same, _, rowed, _, _⟩ := h.second_row role premises expressions writes none_ moves second
  refine h.transfer_step premises (pi := pi) _ (h.second_edges premises.accepts premises.reads none_ moves second) (fun ed called => ?_) rfl prod kind
    one self ((returning_opening opening).1 e (by simp [rowExprs, kind, one])).1 (.inr ⟨move, moves, rfl⟩) ordinary
    same (fun _ => rowed f.act) stops jumps
  unfold letLeave
  split
  · exact Option.some_ne_none _
  · next without => exact absurd without called

end Kernel.FormsProof
