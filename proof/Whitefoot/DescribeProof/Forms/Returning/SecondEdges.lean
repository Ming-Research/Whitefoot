module

public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.Forms.Returning.SecondCalls
public import Whitefoot.DescribeProof.Forms.Returning.SecondRow

/-!
# Lifting an opening over held values to phase 11 (#2124)

A non-call opening takes its own acts first. The actual edge appends
the held leaves. Its destination is unchanged, so the same landing
argument rules out any hidden slots there.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- An edge that lands where such a statement goes on goes to no transfer. -/
theorem landed_unjoined {σ : StateSetting} {pt : SourcePt} {e : SymEdge σ} (landed : TakeLanded fn pt e) :
    e.dst.phase ≠ 16 := by
  obtain ⟨_, _, lands⟩ := landed
  unfold TakeLands at lands
  rcases lands with came | ⟨_, at_⟩ | ⟨_, at_, _⟩ | ⟨_, at_, _⟩
  · rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
  · dsimp only at at_
    unfold leavePhase at at_
    omega
  · dsimp only at at_
    omega
  · dsimp only at at_
    omega

theorem Here.second_noncall (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (jumps : PlainJump R src m f strand)
    (opening : ∀ (pi : PosInfo) (fuel : Nat), pi.stmt = move.stmt → 2 ≤ fuel →
      AtRow R src env start m prior s f st0 strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
        (secondReads R src fn f.point move) fuel move.written →
      Begun R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi []
        (R.reading src m prior s f) inputs →
      OpeningTakes R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
        (secondReads R src fn f.point move) fuel m.store [] ∧
      ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩
          pi.stmt (secondReads R src fn f.point move) fuel, e.call = none →
        TakeLanded fn ⟨fn.name, f.point.pos, 0, none⟩ e) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  refine ⟨fun _ => by rw [second]; decide, ?_⟩
  rcases h.source_or_blocked (by rw [second]; decide) jumps with ⟨role, source⟩ | blocked
  case inr => exact blocked _ _
  obtain ⟨pi, fuel, stmt, enough, rowEq, row, image⟩ := h.second_row role premises expressions writes none_ moves second
  have code : Code.rowAt (R.code src) f.point f.act = stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
      ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi := by
    rw [source, rowEq f.act, ← h.own]
  obtain ⟨ran, lands⟩ := opening pi fuel stmt enough row (by
    refine ⟨h.along, ?_⟩
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) premises.validity
    rw [code] at stood
    exact stood)
  refine ⟨fun t events c ok _ => ?_, fun why stuck owner => ran.2 why (by rw [← code]; exact stuck) owner⟩
  have ranAt := ran.1 t events c (by rw [← code]; exact ok)
  have numbered : Numbered move.held :=
    (partMove_restored moves fun e he => row_written (root_of (stmt_derived premises.reads h.mem h.stands)) he).1
  have bound : ∀ x ∈ heldNames move f.point.pos, referentBinding x = none := fun x mem => by
    obtain ⟨z, _, rfl⟩ := held_name mem
    exact binder_own _ _
  rcases ranAt with went | saved
  case inr =>
    obtain ⟨_, e, mem, call, exit, finish⟩ := saved
    obtain ⟨pi0, info, _, scope, _⟩ := position_info h.stands
    have ends : savedOperandEnds posInfo fn f.point.pos
        (move.names f.point.pos ++ scopeAt fn f.point.pos) = (heldNames move f.point.pos).reverse := by
      rw [← scope]
      exact Kernel.DescribeProof.RootTypes.savedOperandEnds_prefix info _
    dsimp only [secondReads] at finish
    rw [ends, List.reverse_reverse] at finish
    have landed := lands e mem call
    obtain ⟨e', he', call', exit', acts, dst⟩ := image e mem call (landed_unjoined landed)
    rw [exit] at exit'
    obtain ⟨z, hz, _, _, opens, made, own, extra, roots, aside, a, out, going⟩ :=
      finish e' call' exit' acts dst (fun x hx => bound x (List.mem_reverse.1 hx))
    obtain rfl := List.mem_singleton.1 hz
    have actual : TakeLanded fn f.point e := ⟨landed.1.trans h.named.symm, landed.2⟩
    have empty := taking_slots premises.contexts.names.source premises.reads h.mem h.fn_ h.stands
      (fun is => ret ((Formed.partMove_prod moves).trans is)) (by rw [rowStmt_some moves]; exact passed) actual f.act
    refine .inl ⟨_, he', call', exit', opens, by rw [dst]; exact landed.2.1,
      made, own, extra, roots, aside, a, out, going, ?_⟩
    intro v holds covers
    rw [dst, h.own, empty]
    rfl
  obtain ⟨e, mem, call, exit, opens, made, own, extra, roots, aside, a, out, going⟩ := went
  have landed := lands e mem call
  have actual : TakeLanded fn f.point e := ⟨landed.1.trans h.named.symm, landed.2⟩
  have empty := taking_slots premises.contexts.names.source premises.reads h.mem h.fn_ h.stands
    (fun is => ret ((Formed.partMove_prod moves).trans is)) (by rw [rowStmt_some moves]; exact passed) actual f.act
  refine .inl (went_held h premises ?_ (fun e mem call => image e mem call (landed_unjoined (lands e mem call))) bound (fun x mem => held_plain numbered mem) (h.held_spent premises free reach moves ok))
  refine ⟨e, mem, call, exit, opens, landed.2.1, made, own, extra, roots, aside, a, out, going, ?_⟩
  intro v holds covers
  rw [h.own, empty]
  rfl

/-- Separate the cases with a continuation before invoking the opening proof.
Only an operation stop has to be supplied at a point passing a call. -/
theorem second_group (H : CallTaken.Known w permits src env start received m prior)
    (others : OthersKeep R src env m prior) (targets : InPlaceTargetsReach R src env start m prior)
    (ordinary : R.Described src env start (m :: prior) →
      ∀ {s f strand fn s0 st0 inputs}, Here R src m prior s f strand fn s0 st0 inputs →
        R.rowGroup src f.point = .taking → f.point.phase = afterPartMove →
        ¬ PassesCall (R.symbolic src) (SPt.of f.point) → PlainJump R src m f strand →
        ReturningStep R src m prior s f strand fn st0 inputs) :
    SecondRowsTakeEdges R src env start m prior := by
  have premises := H.base
  have free := H.free
  have reach := H.reach
  have writes := H.writes
  have takes : R.Described src env start (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point →
      R.rowGroup src f.point = .taking → f.point.phase = afterPartMove →
      ∀ strand, m.strand? s = some strand → PlainJump R src m f strand → ∃ fn s0 st0 inputs,
        Here R src m prior s f strand fn s0 st0 inputs ∧ ReturningStep R src m prior s f strand fn st0 inputs := by
    intro now s f ready source group second strand found jumps
    obtain ⟨st, fn, s0, st0, inputs, h⟩ := here_of (premises.runsAt free reach) H.covered now ready source
    obtain rfl := Option.some.inj (found.symm.trans h.at_)
    refine ⟨fn, s0, st0, inputs, h, ?_⟩
    by_cases passes : PassesCall (R.symbolic src) (SPt.of f.point)
    · exact ⟨fun _ => by rw [second]; decide, fun _ _ _ _ no => (no passes).elim,
        h.second_call_stops H targets now source group second passes⟩
    exact ordinary now h group second passes jumps
  exact {
    goes := fun described s f ready inSource group second noCall n next g step live _ found on same strand t events c look row => by
      obtain ⟨_, _, _, _, h, away, does⟩ := takes described s f ready inSource group second strand look
        (plainJump_step premises free reach ready look step)
      rcases does.1 _ _ _ row noCall with went | ⟨rs, rfl, _⟩
      · have taken := went.taken h premises free reach others writes away row step found on
        cases c <;> exact taken
      · exact absurd same (h.return_left premises free reach row step live found on)
    ends := fun described s f strand ready inSource group second look _ noCall t events rs row => by
      obtain ⟨_, _, _, _, _, _, does⟩ := takes described s f ready inSource group second strand look (by
        intro _ _ _ ran
        rw [row] at ran
        cases ran)
      rcases does.1 _ _ _ row noCall with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, going, _⟩ | ⟨_, eq, ends⟩
      · rcases going.leads with ⟨eq | eq, _⟩ | ⟨_, eq⟩ <;> cases eq
      · cases eq
        exact ends
    stops := fun described s f strand why ready inSource group second look row owner => by
      obtain ⟨_, _, _, _, _, _, does⟩ := takes described s f ready inSource group second strand look (by
        intro _ _ _ ran
        rw [row] at ran
        cases ran)
      exact does.2 why row owner }

end Kernel.FormsProof
