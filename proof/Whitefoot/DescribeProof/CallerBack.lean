module

public import Whitefoot.DescribeProof.ReturnSlots

/-!
# What a return leaves of the caller (part L8, #2187)

Every form of statement that takes a body's result compares the same two
stores and the same two traces. The machine's have the callee's end and the
writes of the results. The arrival's store has neither. Read once what the
caller's own roots and references give at both, and let each form say only
which places the results went to.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StrandLocal _root_.Kernel.DescribeProof.Formed

/-- When the callee's last row has run, a placed root of the caller that
holds a reference still stands at the caller's own binding. The row can put
a reference only in a binding of its own activation. -/
theorem ended_reference {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    {n made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (before : DescribedSoFar (R := R) src env start received made earlier)
    {s : StrandId} {g g' k : Frame SourcePt} {strand under : Strand SourcePt}
    {callers : List (Frame SourcePt)} (running : made.strand? s = some strand)
    (stack : strand.frames = g :: callers)
    (run : RunningFrame (R.started src start received) env n s under k) (frames : under.frames = k :: g' :: callers)
    {u : Store} {es : List RowEvent} {c : Control SourcePt}
    (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] = .ok u es c)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some st) :
    ∀ r ∈ st.roots, ∀ p, (R.reading src made earlier s g).place r.1 = some p → (∀ x, p.root ≠ .binding k.act x) →
      ∀ v, u.get? p = some v → v.targets.isNone = false → p = Place.binding g.readAct r.1 := by
  obtain ⟨_, origin⟩ := RootPlaces.placed_at (h.lands free before.execution) covered before running stack
  let Q := w.realized src env start received
  have owned : Q.run.Reached n := (h.runsAt free run.1).source
  intro r mem p loc away v get ref
  have root := reference_whole get ref
  cases targets : v.targets with
  | none => rw [targets] at ref; cases ref
  | some ts =>
    obtain ⟨a, x, eq⟩ := StackOrder.referenceAfterRow (R := Q.run) owned (Realized.run_running.mpr run) ran root targets
    rcases origin.roots st state r mem p loc with own | ⟨o, _, rfl⟩ | ⟨z, points⟩
    · exact own
    · cases eq
    · obtain ⟨t, sel⟩ := ReferenceNames.selects_some targets
      have ne : a ≠ k.act := fun same => away x (by rw [eq, same])
      rw [eq] at root
      obtain ⟨old, us, there, was, _⟩ :=
        (FrameSteps.row_holds (R := Q.run) owned (Realized.run_running.mpr run) ran s ne).1 x t ⟨v, ts, root, targets, .inl sel⟩
      have pointed := (origin.given z p points).1
      have more : Parameters.Pointed Q strand.holding g.readAct (g' :: callers) ⟨p.root, []⟩ :=
        { ordinary := pointed.ordinary
          reaches := pointed.reaches
          away := pointed.away
          states := fun o at_ => (pointed.states o at_).imp_right fun ⟨x, mem, open_⟩ =>
            ⟨x, List.mem_cons_of_mem _ mem, open_⟩
          bindings := fun a x at_ => (pointed.bindings a x at_).imp_right fun ⟨x, mem, rest⟩ =>
            ⟨x, List.mem_cons_of_mem _ mem, rest⟩
          constants := pointed.constants }
      have none_ := Parameters.pointed_owned owned (Realized.run_running.mpr run) frames more (v := old)
        (by rw [Store.get?_root, eq]; exact there)
      rw [none_] at was
      cases was

/-- The caller `g` runs again as `f` at the machine `m`, after the callee `k`
ended at `atEnd` and its results went to `dests`. `S` is the state after the
call, and `a` its arrival, which holds what `atEnd` does but at the
destinations the call had left empty. `start` is the trace the callee began
with. -/
structure CallerBack (R : Reader) (src : SourceProgram) (m atEnd : Machine SourcePt) (s : StrandId)
    (f g k : Frame SourcePt) (holding : List ObjId) (start : History) (S : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (empty dests : List Place) (rs : List Owned) : Prop where
  own : f.readAct = g.act
  mine : g.act.1 = s
  higher : g.act.2 < k.act.2
  named : ∀ x, referentBinding x = none → a.place x = some (Place.binding g.act x)
  history : a.history = R.history src atEnd.trace
  sub : ∀ p ∈ empty, p ∈ dests
  kept : SameOn (KeptRoot s holding k.act) atEnd.store (a.store.emptied empty)
  size : dests ≠ [] → rs.length = dests.length
  puts : StepShares.Puts (atEnd.store.dropActivation k.act) (dests.zip (rs.map Held.owned)) m.store
  trace : ∃ (M : Machine SourcePt) (o o' : StrandId), m.trace =
    Creation.appendEvents (Creation.appendEvents atEnd.trace s o (activationEnd M k.act)) s o'
      ((dests.zip (rs.map Held.owned)).map fun x => .access { kind := .write, place := x.1 })
  logged : ExitHistory.Logged m.store m.trace
  loggedEnd : ExitHistory.Logged atEnd.store atEnd.trace
  begun : ∃ new : List Event, atEnd.trace = start ++ new.toArray
  quiet : FrameSteps.Quiet g.act start atEnd.trace
  placed : ∀ r ∈ S.roots, ∀ p, a.place r.1 = some p → KeptRoot s holding k.act p.root
  whole : ∀ r ∈ S.roots, ∀ p, a.place r.1 = some p →
    (∃ y, p.root = .binding g.act y) ∨ (∃ h, atEnd.store.get? p = some h ∧ h.targets.isNone = false) →
      p = Place.binding g.act r.1
  wholeNow : ∀ r ∈ S.roots, ∀ p, a.place r.1 = some p → ∀ h, m.store.get? p = some h →
    h.targets.isNone = false → p = Place.binding g.act r.1
  within : ∀ x h, m.store.get? (Place.binding g.act x) = some h → refValid m.trace (.binding g.act x) = true →
    ∀ q ∈ h.places, KeptRoot s holding k.act q.root
  withinEnd : ∀ x h, atEnd.store.get? (Place.binding g.act x) = some h →
    refValid atEnd.trace (.binding g.act x) = true → ∀ q ∈ h.places, KeptRoot s holding k.act q.root
  saved : ∀ d ∈ dests, KeptRoot s holding k.act d.root

/-- A place the caller may name, at an object its strand holds, is one the
callee's end leaves. -/
private theorem reachable_kept {s : StrandId} {a k : ActId} {holding : List ObjId} (mine : a.1 = s)
    (higher : a.2 < k.2) {r : Root} (ordinary : r.isFrozen = false) (near : ExitFacts.accessible ActOrder.machine a r) (held : ExitFacts.stateHeld holding r) :
    KeptRoot s holding k r := by
  refine ⟨readable_of_accessible (ord := .machine) mine r ordinary near held, fun y eq => ?_⟩
  rw [eq] at near
  exact Nat.not_le_of_lt higher near.le

theorem caller_back {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) {m made atEnd : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {fn : SourceFn} {t : Tree} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 a2 : ArrivalAt (R.setting src)} {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned}
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume)
      (st.applyAll before) info a1 args a2 params result atEnd k rs)
    (others : OthersKeep R src env made earlier) (here : Here R src made earlier s g strand fn t st inputs)
    (rootless : Rootless before) (wf : (st.applyAll before).WellFormed = true)
    (formed : info.formedIn (st.applyAll before) = true) :
    ∃ holding, CallerBack R src m atEnd s f g k holding (made.emit s (events.map RowEvent.toEvKind)).trace
      (callContinuation (R.setting src) (st.applyAll before) info) a2
      ((Control.call entry given dests resume).vacated store) dests rs := by
  have ex := so.execution
  have reach := newest_reached ex
  have beforeCall := soFar_before so row.before
  obtain ⟨under, n, later, callers, u, es, eqPrior, runningN, stackN, dueN, modeN, _, savedN, _, higher, held, stack,
    ⟨now, found, resumed⟩, ran, endEq, _, _⟩ := returned_at h free ex ready arrives row kept.ends
  obtain ⟨_, _, _, puts, size, under', now', endFound, nowFound, holding, M, o, o', _, trace⟩ :=
    returned_writes h free ex ready arrives row kept.ends
  have running : atEnd.strand? s = some under := by
    rw [endEq, ExitOthers.afterRow_strand?]
    exact runningN
  obtain rfl := Option.some.inj (running.symm.trans endFound)
  obtain rfl := Option.some.inj (found.symm.trans nowFound)
  have subN : (n :: later) <:+ (m :: prior) := by
    rw [eqPrior]
    exact List.suffix_cons _ _
  have reachN := newest_reached (execution_suffix (m :: prior) n later ex subN)
  let Q := w.realized src env start received
  have ownedN : Q.run.Reached n := (h.runsAt free reachN).source
  have liveN : n.ended = none := RootsLive.runs_before ex ready.1 subN
  have runN : RunningFrame (R.started src start received) env n s under k :=
    ⟨reachN, liveN, runningN, dueN, modeN, _, stackN⟩
  have apart : g.act ≠ k.act := fun eq => Nat.ne_of_lt higher (congrArg Prod.snd eq)
  have quietRow : FrameSteps.Quiet g.act n.trace atEnd.trace := by
    rw [endEq]
    exact FrameSteps.row_quiet (R := Q.run) ownedN (Realized.run_running.mpr runN) ran s apart
  have loggedEnd : ExitHistory.Logged atEnd.store atEnd.trace := by
    obtain ⟨_, n', later', _, _, ret, _⟩ := kept.ends.returns
    have reach' := newest_reached (execution_suffix (m :: prior) n' later' ex
      (ret.before.trans (List.suffix_cons m prior)))
    obtain ⟨_, _, ran', eq⟩ := ret.row
    rw [eq, Machine.afterRow_store]
    exact row_logged (h.runsAt free reach') ret.ready ret.running ran'
  have own : f.readAct = g.act := row.own.symm.trans here.own
  have mine : g.act.1 = s := ready_own (h.runsAt free (newest_reached beforeCall.execution)).toLandsAt here.ready
  have mineF : f.readAct.1 = s := by rw [own]; exact mine
  have original := caller_roots h.laws rootless wf formed
  have readable := caller_kept_root h free beforeCall.execution others here higher held
  have locate : ∀ x, a2.place x = (R.reading src made earlier s g).place x := by
    intro x
    rw [kept.same.2.1, at_.place]
  refine ⟨under.holding, own, mine, higher, ?_, kept.history, fun _ mem => (List.mem_filter.1 mem).1,
    kept.kept under running, size, puts, ⟨M, o, o', trace⟩,
    ExitHistory.recordedAt (h.runsAt free reach).source, loggedEnd,
    arguments_trace h free ex ready arrives row kept.ends, BoundRoots.return_quiet h free ex ready arrives row kept.ends,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x plain
    rw [locate, ← here.own]
    exact reading_place plain
  · intro r mem p loc
    obtain ⟨r', prev, name⟩ := original r mem
    rw [locate, ← name] at loc
    exact readable r' prev p loc
  · intro r mem p loc which
    obtain ⟨r', prev, name⟩ := original r mem
    rw [locate, ← name] at loc
    rw [← name, ← here.own]
    rcases which with ⟨y, eq⟩ | ⟨v, get, ref⟩
    · exact others.placed s g here.ready st here.state r' prev p loc (.inl ⟨y, by rw [here.own]; exact eq⟩)
    · rw [endEq, Machine.afterRow_store] at get
      exact ended_reference h covered free beforeCall row.running stack runN stackN ran here.state r' prev p loc
        (readable r' prev p loc).2 v get ref
  · intro r mem p loc v get ref
    obtain ⟨r', prev, name⟩ := original r mem
    rw [locate, ← name] at loc
    rw [← name, ← here.own]
    exact caller_reference h covered free beforeCall row.running stack reach ready found resumed here.state
      r' prev p loc v get ref
  · intro x v get valid q mem
    rw [← own] at get valid
    obtain ⟨near, ordinary⟩ := Arrivals.stores_within (h.lands free ex) ex m List.mem_cons_self f.readAct x v get q mem
    have obj := ready_held h free reach ready found x v get valid q mem
    rw [holding] at obj
    rw [own] at near
    exact reachable_kept mine higher ordinary near obj
  · intro x v get valid q mem
    cases targets : v.targets with
    | none =>
      cases v with
      | owned => cases mem
      | ref | range => cases targets
    | some ts =>
      have ordinary : q.root.isFrozen = false := by
        have stored := get
        rw [endEq, Machine.afterRow_store] at stored
        exact ((h.frozenUnread free n reachN).2 s under k _ _ _ runN ran).1 _ v stored q mem
      have mem : q ∈ ts ∨ q ∈ v.support.places := by
        have := List.mem_append.1 mem
        rwa [targets] at this
      obtain ⟨i, _, last, _⟩ := loggedEnd (.binding g.act x) v ts get targets
      have bounded := BoundRoots.return_within h free ex kept.ends x i ts v.support last
      have near : ExitFacts.accessible ActOrder.machine g.act q.root := mem.elim (bounded.1 q) (bounded.2 q)
      refine reachable_kept mine higher ordinary near ?_
      cases root : q.root with
      | state o =>
        have there := (quietRow x).symm.trans last
        have appended : atEnd.trace = n.trace ++
            ((es.map RowEvent.toEvKind).map fun k => (⟨s, k, n.originOf s, false⟩ : Event)).toArray := by
          rw [endEq, RowKept.trace_after _ (ExitHistory.recording ownedN)]
          rfl
        rw [appended] at last valid
        obtain ⟨bound, old⟩ := caller_binding_before (OtherSteps.last_below there) last valid
        exact BoundStates.held_running (R := Q) ownedN BoundStates.bound liveN (by rw [mine]; exact runningN) modeN
          ⟨old, i, ts, v.support, bound, BoundStates.uses_iff.mpr ⟨q, List.mem_append.mpr mem, root⟩⟩
      | _ => trivial
  · intro d hd
    have mem : under ∈ n.strands := List.mem_of_find?_eq_some runningN
    have top : k ∈ under.frames := by
      rw [stackN]
      exact List.mem_cons_self
    rw [← savedN] at hd
    have near := OtherRoots.dest_readable (R := Q.run) ownedN liveN mem top hd
      (FrozenFrames.all_dests_unfrozen ownedN (h.runsAt free reachN).owned.2 liveN runningN top d hd)
    rw [ExitOthers.strand_id runningN] at near
    exact ⟨near, fun x eq => Nat.lt_irrefl _ ((StackOrder.destsBelow ownedN mem k top d hd).2 k.act x eq)⟩

end Kernel.DescribeProof
