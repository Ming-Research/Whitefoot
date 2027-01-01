module

public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.DescribeProof.WaysKept.KeptFits
public import Whitefoot.DescribeProof.WaysKept.Returns
public import Whitefoot.DescribeProof.WaysKept.Written

/-!
# Occupancy of a caller's targets through a call (#2136)

The two stores after argument evaluation can differ at an empty result
destination [OP-12]. A passed reference reaches no such destination.
Thus at every target under a passed argument the callee begins with the
same value as the arrival. If a reference of the caller to that target
survives, the callee leaves it occupied [REF-2].
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- This uses the history of the caller's binding, even when the callee
does not read the passed reference in a clause. -/
theorem body_occupied (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {root : String} {held : Held} {ts : List Place} (bound : made.store.root? (.binding act root) = some held)
    (refers : held.targets = some ts) (valid : refValid atEnd.trace (.binding act root) = true)
    {before : Store} (agrees : ∀ p, (∀ d ∈ dests, store.get? d = none → d.overlaps p = false) →
      before.get? p = store.get? p)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {p q : Place} (target : p ∈ us) (over : p.covers q = true) (mem : q ∈ ts) (present : before.holds q = true) :
    ∃ a, atEnd.store.get? q = some (.owned a) := by
  have quiet := (quiet_through_return h free ex (List.suffix_cons m prior) row ends).1
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.runsAt free
      (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior))))).toLandsAt now,
      Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready, eq]
  have own : g.act = act := (Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready).symm.trans row.own
  obtain ⟨n₁, step, path, segment⟩ := callee_segment ex row returns after frames (waits.trans own.symm) same
  obtain ⟨owned₀, run₀⟩ := (h.runsAt free reach₀).owned
  have owned₁ := ((h.runsAt free (reach₀.tail (s := .strand s) step)).owned).1
  have ownedₙ := ((h.runsAt free reachₙ).owned).1
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge owned₀.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    ClauseReads.call_sides h.static owned₀ run₀ (Realized.run_running.mp (SharesKept.running_of from_ pending mode stack)) stack row.row
  obtain ⟨_, begun, checked, clear, _⟩ :=
    CallWrites.call_checked_with_destinations from_ owned₁ pending mode stack row.row point caller atNode last called body
  obtain ⟨_, _, param, _, copy⟩ := passed_reference begun checked given ht
  have sameAt := agrees p fun d hd gone => clear _ _ param _ _ copy ht d hd gone p target
  have present₀ : store.holds q = true := by
    unfold Store.holds
    rw [← get_below sameAt over]
    exact present
  obtain ⟨i, _, recorded, _⟩ := ExitHistory.recordedAt owned₀ _ _ _ bound refers
  have first := FrameStep.stepAt_rel (src := .strand s)
    (FrameStep.inv_reaches reach₀ (FrameStep.inv_start (R.started src start received))) step
  have grew : made.trace.size ≤ n₁.trace.size := by simpa using first.trace.length_le
  rw [Machine.afterRow_store]
  have runₙ : (w.realized src env start received).run.Running n s under k :=
    ⟨⟨ownedₙ.2.2.1, rfl, Realized.run_calm⟩, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  obtain ⟨number, le, current⟩ := begun.under.along owned₁.2.2.1 (Realized.run_passesAbove.mpr path) ownedₙ
  obtain ⟨lastAct, lastStack, _⟩ := Returns.waiting_top current ownedₙ (Realized.run_running.mp runₙ)
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits.trans own.symm⟩
  have written := ClauseReads.written_chain (h.runsAt free reachₙ)
    (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior))) segment begun.ready checked
    (Realized.run_running.mp runₙ) lastStack resₙ rfl
  exact occupied_under begun checked path ownedₙ runₙ resₙ ⟨number, le, current, lastAct⟩ written given ht target over present₀
    valid ((quiet root).trans recorded) (Nat.lt_of_lt_of_le (OtherSteps.last_below recorded) grew) mem

/-- A covered target takes its value from the callee's store. At an
uncovered target the row may still write a descendant, but the head
there is the same, hence it still holds an owned value. -/
theorem returned_present {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a a' : ArrivalAt σ} {params sent : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (wf : StateProof.Extend.WF st) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a a' params result) (args : ReturnArgs σ st info v sent)
    {t : Store} (written : ∀ x ∈ callPlaces σ st info v a.store, a'.store.get? x.2 = t.get? x.2)
    {q : Place} (kept : ∀ e ∈ sent, e.name ∈ (σ.rowWrites info.callee).map (·.1) →
      ∀ p ∈ heldPlaces e.held, p.covers q = true →
      a.store.holds q = true → ∃ u, t.get? q = some (.owned u))
    (present : (ownedAt a.store q).isSome = true) : (ownedAt a'.store q).isSome = true := by
  by_cases covered : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers q = true
  · obtain ⟨⟨name, z⟩, hz, over⟩ := covered
    obtain ⟨e, he, region, writes, p, hp, above⟩ := written_argument wf formed args hz
    have holds : a.store.holds q = true := by
      unfold Store.holds
      cases here : a.store.get? q with
      | some => rfl
      | none => simp [ownedAt, here] at present
    obtain ⟨u, atEnd⟩ := kept e he (List.mem_map.mpr ⟨(e.name, region), writes, rfl⟩) p hp
      (ov_covers_trans above over) holds
    unfold ownedAt
    rw [get_below (written _ hz) over, atEnd]
    rfl
  · have same := head_eq (head_unwritten (d := q) returned fun x hx =>
      Bool.eq_false_iff.mpr fun above => covered ⟨x, hx, above⟩)
    simpa only [Option.isSome_map, present] using congrArg Option.isSome same

/-- The symbolic return keeps the places of a caller's surviving reference
occupied. Only the argument table belonging to this valuation is used to
locate the passed references. -/
theorem body_present (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (leaves : R.CallLeaves src atEnd atEnd (SPt.of g.point) q a1 args a2)
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (z : Place) (hz : z ∈ heldPlaces held) :
    (ownedAt a1.store z).isSome = true → (ownedAt a2.store z).isSome = true := by
  obtain ⟨_, formed, well, _⟩ := call_continues know h.accepts into state
  have refers := held_targets (h := held) (List.mem_append_left _ hz)
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) formed
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds refers valid1).1
  have still : refValid atEnd.trace (.binding act root) = true := by
    rw [← (h.validity atEnd.trace _).1, ← leaves.1.1]
    exact valid2
  obtain ⟨sent, given, passedAt⟩ := actual.2 _ _ _ _ into state v admits covers
  refine returned_present (wellFormed_iff.mp well) (ClauseReads.continuation_formed know.formed into state)
    returned given (leaves.2 _ _ _ _ into state v admits covers) ?_
  intro e he _ p hp over
  exact body_occupied h free ex row ends atRoot refers still actual.1.1 (passedAt e he)
    (held_targets (h := e.held) (List.mem_append_left _ hp)) hp over hz

end Kernel.WaysKept
