module

public import Whitefoot.DescribeProof.Forms.Returning.ResumedReturn
public import Whitefoot.DescribeProof.Formed.Released
public import Whitefoot.DescribeProof.TransferRows

/-!
# Phase 1 of a returning statement (#2124)

A result list reaches phase 17 or another list position, never phase 1.
For a single return, recover the expression from the incoming edge,
including when a part move put the evaluation at phase 11.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.Formed (To to_nil to_map liveEdges live_edge edge_at)
open DescribeProof.Formed (to_mk stays_here)

/-- Only a part move can precede the second row of the same list element. -/
def ListTarget (pt : SourcePt) (n i : Nat) (pos : SPos) (phase : Nat) : Prop :=
  pos = pt.pos ∧ (phase = afterListed n i ∨ phase = 20 + 2 * i + 1)

theorem list_target {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {fn : SourceFn} {pt : SourcePt} {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    {s0 : Tree} (hs : stmtAt fn.body pt.pos = some s0) :
    To (ListTarget pt es.length i) (listEdges prm sp src fn pt rd fuel es i second) := by
  have after : ∀ a, some ((pt.pos, afterListed es.length i), ([] : List Passed)) = some a →
      ListTarget pt es.length i (throughCompletion fn.body pt.pos pt.phase a).1.1
        (throughCompletion fn.body pt.pos pt.phase a).1.2 := by
    intro a eq
    cases eq
    rw [stays_here hs]
    exact ⟨rfl, .inl rfl⟩
  unfold listEdges
  extract_lets nm value
  have values : ∀ rd e leaves, To (ListTarget pt es.length i) (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact to_mk after
      · exact to_nil
    · split
      · exact to_map _ (fun _ => ⟨rfl, rfl⟩) (to_mk after)
      · exact to_nil
    · exact to_nil
    · split
      · exact to_mk after
      · exact to_nil
  split
  · exact to_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact values _ _ _
    · split
      · exact values _ _ _
      · split
        · apply to_mk
          intro a eq
          cases eq
          rw [stays_here hs]
          exact ⟨rfl, .inr rfl⟩
        · exact to_nil

private theorem return_from_edge {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {fn : SourceFn} {pt : SourcePt} {e : SymEdge σ} {s0 : Tree}
    (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (one : e.dst.phase = 1) (hs : stmtAt fn.body e.dst.pos = some s0) (kind : s0.stmt.prod = "return_stmt") :
    ResumesReturn prm sp src fn.name (RootTypes.rowStmt fn e.dst.pos s0) := by
  rcases (RootTypes.symEdges_land prm sp src e he live).result one with bad | bad | ⟨same, first⟩
  · simp [Formed.prodAt, hs, kind] at bad
  · simp [Formed.prodAt, hs, kind] at bad
  rw [same] at hs ⊢
  unfold RootTypes.evalPhase at first
  rw [hs, Option.bind_some] at first
  have edges := List.ne_nil_of_mem he
  unfold symEdgesOf at he
  rw [hs] at he
  dsimp only at he
  cases stage : listStage? prm src fn.name s0.stmt pt.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    rw [stage] at he
    rcases (list_target hs e he live).2 with next | next
    · unfold afterListed at next
      split at next <;> omega
    · omega
  | none =>
    rw [stage] at he
    dsimp only at he
    cases moves : partMove? (scopeAt fn pt.pos) s0.stmt with
    | none =>
      rw [statementMove_none moves] at he
      rw [moves] at first
      rw [RootTypes.rowStmt_none moves]
      exact return_origin first kind he live same one
    | some m =>
      rw [moves] at first
      have first : pt.phase = afterPartMove := first
      have ordinary := CallEdges.ordinary_at_row (s := m.stmt) hs stage (.inr ⟨first, m, moves, rfl⟩) edges
      simp only [statementMove?, ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, moves] at he
      rw [RootTypes.rowStmt_some moves]
      rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
      obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
      have before : e0.exit = none ∧ e0.dst.pos = pt.pos ∧ e0.dst.phase = 1 := by
        cases called : e0.call <;> rw [called] at live same one <;> exact ⟨live, same, one⟩
      exact return_origin (pt := { pt with phase := 0 }) rfl ((Formed.partMove_prod moves).trans kind)
        mem before.1 before.2.1 before.2.2

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.incoming_edge (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (later : f.point.phase ≠ 0) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws h.mem
  have ordered := (RootTypes.code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  rcases Formed.machine_entry _ _ _ _ _ entry h.caller mem with
    first | ⟨_, _, _, _, e, he, dst, _⟩ | ⟨_, _, _, e, he, dst, _⟩
  · exact (later (by rw [first, Formed.entry_phase])).elim
  · exact ⟨e, he, dst⟩
  · exact ⟨e, he, dst⟩

theorem Here.resumed_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt ∨
      f.point.phase ≠ 0 ∧ (stagedList? (R.params src) (R.source src) fn.name s0.stmt).isSome = true ∧ pi.stmt = s0.stmt)
    (one : f.point.phase = 1) (kind : pi.stmt.prod = "return_stmt" ∨ (propagated? pi.stmt).isSome = true)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have resumed : s0.stmt.prod = "return_stmt" →
      ResumesReturn (R.params src) (R.stateParams src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) := by
    intro ret
    obtain ⟨e, he, dst⟩ := h.incoming_edge premises.accepts premises.reads premises.laws (by omega)
    obtain ⟨mem, live⟩ := live_edge he
    have source := (edge_at _ _ _ fn mem).1
    have origin := return_from_edge (s0 := s0) source live (by rw [dst]; exact one) (by rw [dst]; exact h.stands) ret
    rw [dst] at origin
    exact origin
  have statement := statement.resolve_right fun ⟨_, listed, _⟩ => by
    obtain ⟨ret, _, many⟩ := staged_counts premises.reads h.mem h.stands listed
    obtain ⟨_, only, _⟩ := resumed ret
    rw [only] at many
    simp at many
  rcases kind with ret | prop
  · refine h.resumed_return premises free ex expressions writes read statement one ret ?_ jumps
    rw [← statement]
    exact resumed (read.kind.symm.trans ret)
  · exact h.resumed_outcome premises free ex others expressions writes read statement one prop jumps

end Kernel.FormsProof
