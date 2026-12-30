import Whitefoot.DescribeProof.ReturnSlots
import Whitefoot.DescribeProof.InPlaceScopes

/-!
# The store between an operation and the next arrival (#2192)

A jump, join or scope exit keeps the objects held by the strand. After
accounting for pending releases, the strand can therefore use the same
readable roots through the wait for its next row.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open ReadyArrivalsProof FormsProof Arrivals StrandLocal Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand st : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {roots : List String} {dst : SourcePt}

private theorem holding_after (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    st.holding = strand.holding := by
  obtain ⟨sid, _, _, _, _, _, _, raw, rfl⟩ := row_step row.ready row.running row.row step
  rw [ExitOthers.commit_strand?] at found
  have holds : ∀ (u : Machine SourcePt) (x : Strand SourcePt), (u.setStrand x).strand? s = some st →
      u.strands = made.strands → x.id = s → x.holding = strand.holding →
      st.holding = strand.holding := by
    intro u x there same id held
    have before : u.strand? s = some strand := by
      unfold Machine.strand?
      rw [same]
      exact row.running
    obtain rfl := Option.some.inj (there.symm.trans (FrameStep.strand?_setStrand_self u id before))
    exact held
  have kept := Machine.afterRow_strands made s store events
  rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩ <;> simp only [applyControl] at raw
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · split at raw
    · injection raw with raw _
      subst raw
      cases roots with
      | nil => exact holds _ _ found kept sid rfl
      | cons => exact holds _ _ found ((Machine.emit_strands _ _ _).trans kept) sid rfl
    · cases raw

theorem operation_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    f.point = dst ∧ SameOn (Readable id s strand.holding) (n.store.emptied st.owedPlaces) m.store := by
  rw [← holding_after row leads step found]
  have empty : ∀ z : Strand SourcePt, z.pending = [] → z.owedPlaces = [] := by
    intro z none_
    rw [owedPlaces_eq, none_]
    rfl
  by_cases once : GoesAtOnce ctl
  · obtain ⟨z, k, callers, here, mode, frames, act, plain⟩ := runs_after row.ready row.running row.row step once
    obtain rfl := Option.some.inj (found.symm.trans here)
    have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
    have own := (read_ready (h.runsAt free reach).toLandsAt row.ready).symm.trans row.own
    obtain ⟨last, atLast, _, stack, _, _, same⟩ :=
      store_since (R := w.realized src env start received) here mode frames plain prior m ex (h.lands free ex).landed sub ready.1
        fun x rest suffix size there => row.last x rest suffix (by simp only [List.length_cons] at size; omega)
          k ((read_ready (h.lands free (execution_suffix _ x rest ex
            (suffix.trans (List.suffix_cons _ _)))) there).trans (act.trans own)) there
    obtain ⟨_, _, now, _, pending, _, _, top⟩ := ready
    cases atLast.symm.trans now
    rw [empty _ pending] at same
    refine ⟨?_, same⟩
    have eq := (List.cons.inj (top.symm.trans stack)).1
    rw [eq]
    rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
    · obtain ⟨_, _, atStep, _, next, _⟩ := goto_step row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
    · cases once
    · obtain ⟨_, _, atStep, _, next, _⟩ :=
        exit_step (ExitHistory.recording (h.runsAt free reach).source) row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
  · have join : ctl = .join dst := by
      rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
      · exact absurd True.intro once
      · rfl
      · exact absurd True.intro once
    subst ctl
    obtain ⟨_, _, here, _, _, frame, same, _⟩ := joined_since (h.lands free ex) ex ready arrives row sub
    obtain ⟨_, _, atStep, _, _, pending, _⟩ := join_step row.ready row.running row.row step
    cases found.symm.trans here
    cases found.symm.trans atStep
    rw [empty _ pending]
    exact ⟨congrArg Frame.point frame, same⟩

/-- Once owed releases have been accounted for, every slot of this
activation is readable through the intervening steps, including a wait. -/
theorem operation_slots_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    f.point = dst ∧ ∀ name, m.store.get? (Place.binding f.readAct name) =
      (n.store.emptied st.owedPlaces).get? (Place.binding g.readAct name) := by
  obtain ⟨point, same⟩ := operation_since h free ex ready arrives row leads sub step found
  refine ⟨point, fun name => ?_⟩
  rw [row.own]
  have lands := h.lands free ex
  have mine : f.readAct.1 = s := by
    rw [read_ready lands ready]
    exact ready_own lands ready
  exact same.get? (r := .binding f.readAct name) [] mine

variable {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial S : State (R.setting src)} {inputs args out : SValuation → Prop} {a b : ArrivalAt (R.setting src)}
  {d : SymEdge (R.setting src)} {first : List (Act (R.setting src))} {aside : List String}

/-- A root read after cleanup is either at this activation's own binding
or was already readable at the start of the row. -/
theorem operation_store (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    (going : GoingFrom R src made earlier s g S args (some a) strand.reach d store events ctl
      first [] [] roots aside b out)
    (fromRow : ∀ r ∈ (S.applyAll first).roots, referentBinding r.1 = none ∨ ∃ y ∈ initial.roots, y.1 = r.1) :
    f.point = d.dst ∧ (OwnPlaces g.readAct (S.applyAll first) b →
      SameOn (ReadUnder ((S.applyAll first).applyAll (roots.map Act.leave)) b) b.store m.store) := by
  have before := execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _))
  have reach := newest_reached before
  have recording := ExitHistory.recording (h.runsAt free reach).source
  obtain ⟨n, sub, step, _⟩ := left_by (h.lands free ex) ex ready arrives row
  obtain ⟨z, _, found, _, _, _, beside⟩ :=
    end_step recording row.ready row.running here.reach_plain row.row step going
  obtain ⟨dst, same⟩ := operation_since h free ex ready arrives row going.leads sub step found
  refine ⟨dst, fun places => ?_⟩
  have ended : ∀ x ∈ goneNames S d [] roots,
      ∀ y ∈ ((S.applyAll first).applyAll (roots.map Act.leave)).roots, y.1 ≠ x := by
    intro x mem
    rw [← State.applyAll_append]
    have off := (mem_gone.mp mem).2
    rw [going.acts] at off
    exact off
  refine (end_same (extra := []) (gone := roots) beside (fun _ mem => by cases mem) going.left.apart ended places).trans (sameOn_fewer same ?_)
  have mine : g.readAct.1 = s := by rw [here.own]; exact ready_own (h.runsAt free reach).toLandsAt row.ready
  obtain ⟨_, z, foundZ, _, _, _, callers, frames⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans foundZ)
  rintro x (⟨k, rfl⟩ | ⟨y, mem, p, at_, root⟩)
  · exact True.intro
  rw [← root]
  rw [← State.applyAll_append] at mem
  rw [going.places] at at_
  rcases fromRow y (left_roots mem).1 with own | ⟨r, hr, eq⟩
  · rw [reading_place own] at at_
    obtain rfl := Option.some.inj at_
    exact mine
  · rw [← eq] at at_
    exact placed_readable (R := R) (src := src) (f := g) (state := initial)
      (stores_within (h.lands free before) before) mine
      (fun o no => kept.apart s g _ callers o foundZ frames no initial here.state) r hr p at_

open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

/-- At a listed operation the destination is the next stage of this
activation. The operation walk fixes the value, and the shared stage rule
carries its name and the earlier names through the remaining acts. -/
theorem operation_list_slots (h : DescribePremises w permits src env start received)
    (known : CodeKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.goto { g.point with phase := afterListed xs.length i }))
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto { g.point with phase := afterListed xs.length i })))
    (sc : ScopePlain scope)
    {c : SymCall (R.setting src)}
    (live : d ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : d.src = g.point)
    (edge : d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (call : d.call = some c)
    (original : ∃ x, xs[i]? = some x ∧
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x).isSome = true)
    {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g d.callPoint d.acts c.info (walkLeaves d c.after).2 initial inputs a1 args)
    {targs : List String} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R src made s g c.info.callee targs a1.store own r)
    {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) c.info result) (value : result.held = .owned r)
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (initial.applyAll d.acts) c.info)
      (walkLeaves d c.after).2 a2 b (FromCall (initial.applyAll d.acts) c.info a1 a2 (.owned r) args) out)
    {v : SValuation} (admitted : out v) :
    slotsAgree (R.setting src)
      ((callContinuation (R.setting src) (initial.applyAll d.acts) c.info).applyAll
        (walkLeaves d c.after).2).readMeasures v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true := by
  have point : f.point = { g.point with phase := afterListed xs.length i } :=
    congrArg Frame.point (ListCalls.goto_arrival h free ex ready arrives row rfl).1
  obtain ⟨old, written⟩ := ListCalls.in_place_written h free ex ready arrives row rfl
    here.fn_ read item shape here.plain called sc
  have listed := (CallLanding.stage_call_lands here.caller here.stands edge call stage original).2
  refine delivered_list_slots (prior := prior) (a2 := a2) (b := b) (out := out) h known row.own stage point live source
    listed at_ typed here old (written.trans (congrArg some value.symm)) ?_ admitted
  rw [value]
  exact taken

/-- Finish the acts of a statement that resumes after an operation, with
the slot comparison for its destination. The edge used for the row proof and
the original call edge share a destination and the same scope ends. -/
theorem operation_walk (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : d.dst = e.dst) (caller : d.dst.caller = g.point.caller)
    (called : e.call = some c)
    {given : ArrivalAt (R.setting src)} {domain values : SValuation → Prop}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 initial domain given values)
    {taken late : List (Act (R.setting src))}
    (split : walkLeaves e c.after = (late, first ++ taken)) (whole : taken ++ late = roots.map Act.leave)
    (slots : SlotsAfterLeaves R src m prior s f
      ((callContinuation (R.setting src) (initial.applyAll e.acts) c.info).applyAll first) taken b out) :
    let C := callContinuation (R.setting src) (initial.applyAll e.acts) c.info
    GoingFrom R src made earlier s g C args (some a) strand.reach d store events ctl
      first [] [] roots aside b out →
    Opening.Closed first → a.sameBut b →
    (∀ v, out v → CoversUnder (R.setting src) (C.applyAll first) b v →
      versionsFollow (R.setting src) (C.applyAll first) v b = true) →
    let T := (C.applyAll (walkLeaves e c.after).2).readMeasures
    ∃ last vs view gone, ActsTaken (R.setting src) C (walkLeaves e c.after).2 a last args vs ∧
      a.sameBut last ∧ R.Moment src m prior s f view gone ∧
      TakenAt R src m prior s f T (walkLeaves e c.after).1 last vs view gone ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ gone →
          ∃ ver, (x.1, ver) ∈ U.roots := by
  intro C going closed same follow
  obtain ⟨_, pre, before, cont, origin⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  obtain ⟨_, _, info, after⟩ := continuation_formed h.accepts h.reads known at_
  rw [split] at after
  change C.actsFormed (first ++ taken) = true at after
  rw [actsFormed_append, Bool.and_eq_true] at after
  have wf := acts_wellFormed h.laws cont after.1
  have original := caller_roots h.laws (before_rootless h.reads at_.into) before info
  have fromRow : ∀ r ∈ (C.applyAll first).roots, referentBinding r.1 = none ∨ ∃ y ∈ initial.roots, y.1 = r.1 := by
    intro r mem
    rcases closed_roots h.laws closed cont after.1 r mem with own | ⟨y, hy, eq⟩
    · exact .inl own
    obtain ⟨z, hz, name⟩ := original y hy
    exact .inr ⟨z, hz, name.trans eq⟩
  have named := states_referents h.laws known.formed known.states _ _ here.state
  have starts : FormalsNamed C :=
    (named.acts h.laws (StateProof.Extend.wellFormed_iff.1 here.wellFormed) pre).same origin.known
  have ends := starts.acts h.laws (StateProof.Extend.wellFormed_iff.1 cont) after.1
  have formal : ∀ x ∈ roots, (C.applyAll first).formal? x = none :=
    fun x mem => ends.own (going.bound x mem)
  obtain ⟨point, saved⟩ := operation_store h free ex ready arrives row here kept going fromRow
  obtain ⟨present, U, state, fewer⟩ := operation_next h.accepts h.reads known here.mem live source
    (dst.symm.trans point.symm) called at_ split whole
  have moment := operation_moment h free ex ready arrives row going caller state (by rw [going.acts]; exact fewer)
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  obtain ⟨places, holds, leaves⟩ := operation_cleanup h free reach here kept row.row going fromRow present
  refine finish_walk h.laws split whole going.along.taken same wf formal follow moment ?_ holds (saved places) slots
  rw [← row.own]
  exact leaves

end Kernel.DescribeProof.InPlaceCalls
