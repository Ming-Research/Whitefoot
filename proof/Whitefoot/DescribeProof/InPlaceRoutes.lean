import Whitefoot.DescribeProof.InPlaceSettling

/-!
# Continuing rows with an operation

The statement may run as written, in a staged list, or after holding
operands. Keep the witnesses of the calling row through that choice.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

/-- Keep the exact operation and reading for the remaining return and
held-operand routes. Successful propagation uses the decoded payload. -/
theorem continuing_routes {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : EveryDescribed ExpressionsTake) (writes : WritesTake R src env start made earlier)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    OperationReturns R src m prior s f made earlier g store events ctl ∨
      ((∀ q, ctl = .goto q → q.caller = none) ∧
       ∃ stmt rd fuel written e dc targs u own r,
         CallPoints.At R src g.point fn stmt rd fuel written ∧
         RowCall stmt e ∧ (rowExprs stmt).head? = some e ∧
         declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
         dc.endsRow = false ∧ CalledInPlace R src made s g dc.callee targs u own r ∧
         (R.setting src).typed r dc.decl.resultTy = true ∧
         (stmt.prod = "let_stmt" → formOf stmt = none) ∧
         ((g.point.phase = afterPartMove ∧ ∃ move, partMove? (scopeAt fn g.point.pos) s0.stmt = some move ∧
             stmt = move.stmt ∧ (none, move) ∈ heldRows (R.params src) (R.source src) fn g.point.pos ∧
             (∃ x, RowKids x s0.stmt) ∧
             SecondSpent made s g move own ∧ HeldRemainder R src stmt e r) ∨
          (g.point.phase = 0 ∧ partMove? (scopeAt fn g.point.pos) s0.stmt = none ∧ stmt = s0.stmt ∧
            ((stmt.prod = "return_stmt" ∧ stmt.kids.filter (·.prod == "expr") = [e]) ∨
             (stmt.prod = "let_stmt" ∧ propagated? stmt = some e ∧
               ∃ failed, (R.params src).outcome (R.source src) r = .ok (false, failed)))))) := by
  rcases continuing_cases h covered formed free known parts expressions so reads ready arrives row
    noCall noJoin noHost here passes others with done |
    ⟨ordinary, stmt, rd, fuel, written, e, dc, targs, u, own, r, point, called, item, decl, inside, op, typed, form⟩
  · exact .inl done
  rcases opening_source h.accepts h.reads h.laws here passes point with ⟨phase, moved, rfl⟩ | second
  · by_cases ret : s0.stmt.prod = "return_stmt"
    · refine .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
        .inr ⟨phase, moved, rfl, .inl ⟨ret, ?_⟩⟩⟩
      obtain ⟨x, one⟩ := ObjectRows.call_exprs called ret
      have eq : x = e := by simpa [rowExprs, ret, one] using item
      exact eq ▸ one
    cases passed : propagated? s0.stmt with
    | none =>
      have take := expressions R w permits src env start received h free made earlier (soFar_before so row.before)
      exact .inl (ordinary_opening h covered formed free known parts so reads ready arrives row here plain others
        take writes phase moved called item form ret passed decl inside op typed ordinary)
    | some x =>
      have kind : s0.stmt.prod = "let_stmt" := by
        refine Classical.byContradiction fun other => ?_
        have no := row_unpropagated h.reads here.mem here.stands other
        rw [RootTypes.rowStmt_none moved, passed] at no
        cases no
      have first := (propagation_shape (grown_at h.reads here.mem here.stands) kind (form kind) passed).2.1
      obtain rfl := Option.some.inj (first.symm.trans item)
      obtain ⟨_, _, _, _, _, outcome⟩ := propagation_outcome h.reads here.mem
        (here.listed h.accepts h.reads).2.2 here.stands kind passed decl typed
      rcases outcome with ⟨_, _, value, _, _, decoded⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, decoded⟩
      · exact .inl (success_returns h covered formed free known parts so reads ready arrives row here plain
          others writes phase kind (form kind) passed moved decl inside op typed decoded ordinary passes)
      · exact .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
          .inr ⟨phase, moved, rfl, .inr ⟨kind, passed, _, decoded⟩⟩⟩
  · obtain ⟨phase, move, moved, rfl, held⟩ := second
    obtain ⟨x, kids⟩ := second_operation_kids h.reads here.mem here.stands moved called form
    have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = none := by
      rw [phase]
      exact RootTypes.second_unstaged _ _ _ _
    have spent : SecondSpent made s g move own := by
      intro name member suffix quiet
      have recording := ExitHistory.recording (h.runsAt free (newest_reached (soFar_before so row.before).execution)).source
      exact second_operation_spent h here listed op moved kids member recording quiet
    rw [← here.named] at listed
    rcases second_routes h covered formed free known parts so reads ready arrives row here others writes
      ordinary phase listed moved plain called kids item decl inside op typed spent with done | remaining
    · exact .inl done
    · exact .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
        .inl ⟨phase, move, moved, rfl, held, ⟨x, kids⟩, spent, remaining⟩⟩

end Kernel.DescribeProof.InPlaceCalls
