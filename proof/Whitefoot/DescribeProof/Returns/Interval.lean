module

public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Returns.CallerRoots
public import Whitefoot.DescribeProof.Returns.End
public import Whitefoot.DescribeProof.SiteReturns
public import Whitefoot.SafetyProof.Contexts

/-!
# Writes of a source call up to the row that returns

The store at the first turn includes the argument bindings. The last
store includes the effects of the return row but excludes writeback.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

private theorem handles_counted (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (m : Machine SourcePt) :
    ∀ u, PassesThrough (R.started src start received) env m u → HandlesCountedIn u := by
  intro u past
  obtain ⟨own, run⟩ := (h.runsAt free past.1).owned
  exact (CountSteps.counted (Realized.run_rowsKeepHandles h.memberFree (h.ownership.handles free)) (Realized.run_hostValues h.memberFree (h.ownership.quiet free))
    (Realized.run_exits h.memberFree (h.ownership.walks free)) (Realized.run_starts h.memberFree (h.ownership.starts free)) own run).elim StrandCount.Count.counted fun x => x.2.1

private theorem good_at (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    MemberStands.Good (R.started src start received) env m := by
  have count := handles_counted h free m
  exact ⟨reach, count m ⟨reach, .refl _⟩, HeldLive.All.passed count ⟨reach, .refl _⟩⟩

/-- What the cover of a call's writes takes of an execution that took no
permission, read from the program or owed of its machines. -/
theorem row_facts (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {ms : Nat → Machine SourcePt} {p : Nat}
    (run : RunTo (R.started src start received) env ms p) (none_ : NoneTaken (ms p)) :
    letI := R.bodyTypes src
    CallProof.RowPremises (R.functions src) (R.started src start received) (w.realization src) env ms p := by
  letI := R.bodyTypes src
  have F := h.callRuns free ms p run none_
  have layers : 0 < p → CallProof.RowPremises (R.functions src) (R.started src start received)
      (w.realization src) env ms p := by
    intro pos
    cases p with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ q =>
      obtain ⟨srcStep, step⟩ := run.2 q (Nat.lt_succ_self q)
      have reach := run.started (Nat.le_succ q)
      have prior := free _ reach
      obtain ⟨_, _, typed, _⟩ := h.base.entry.2.typed
      have D := h.contexts.redirectInputs typed.callerPlain h.accepts h.rows.texts
        (permittedLaunches_started (received := received) h.base.choice)
      have endpoint := D.endpoint _ _ srcStep reach prior step
      have cut := CallProof.traceCut reach prior step
      exact (h.contexts.members ms (q + 1) run endpoint _ _ cut).row
  exact {
    run
    laid := ⟨h.accepts.calls, (h.calls.realizes free).1, h.calls.structural, h.calls.members, h.base.supplied⟩
    destinations := by
      intro q _ s st fr fn i f b store evs ctl running site named body row
      have dest := (h.calls.realizes free).2.1 (ms q) s st fr fn i f b store evs ctl running site named body row
      obtain ⟨rest, frames⟩ := running.2.2.2.2.2
      have same := h.memberFree.acts (ms q) running.1 st (List.mem_of_find?_eq_some running.2.2.1) fr
        (by rw [frames]; exact List.mem_cons_self)
      unfold Realization.placesAt at dest
      rw [same] at dest
      exact dest
    paths := h.paths
    unnamed := h.summaries
    refs := F.refs
    passed := F.passed
    positions := F.positions
    written := h.callPaths.written
    stored := F.stored
    arguments := F.arguments
    rows := F.rows
    wrappers := fun t n s x a j z st g A lt =>
      (layers (Nat.lt_of_le_of_lt (Nat.zero_le t) lt)).wrappers t n s x a j z st g A lt
    handBack := fun t lt => (layers (Nat.lt_of_le_of_lt (Nat.zero_le t) lt)).handBack t lt
    guards := F.guards
    joins := F.joins
    supplied := F.supplied
    controls := F.controls
    parts := h.callPaths.parts
    crossing := F.crossing }

/-- In such an execution no write from outside a call reaches what the call
was passed (`CallProof.untouched`). -/
theorem calls_untouched (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {ms : Nat → Machine SourcePt} {p : Nat}
    (run : RunTo (R.started src start received) env ms p) (none_ : NoneTaken (ms p)) :
    letI := R.bodyTypes src
    ∀ i s st g A, BeginsAt (R.started src start received) env (ms i) s st g (ms (i + 1)) A → i < p →
      ¬ SuppliedRun (w.realization src) ms p A →
      RowUntouchedFromOutside (R.started src start received) env (w.realization src) ms p i A := by
  letI := R.bodyTypes src
  exact fun _ _ _ _ _ begins _ _ => CallProof.untouched run
    (siteCode_startArgsAreValues (R.started src start received).code)
    (SiteSteps.rows_local h.contexts.places free _) (h.callRuns free ms p run none_).states
    (handles_counted h free _) none_ begins

/-- The function at return is the function named at the calling
continuation. The entry bindings and the store used by the row cover
are those of the very step that started this activation. -/
structure SourceInterval (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (ms : Nat → Machine SourcePt) (p j e : Nat)
    (s : StrandId) (under : Strand SourcePt) (k : Frame SourcePt)
    (callee : String) (store : Store) (passed : List (String × Held)) : Prop where
  facts : letI := R.bodyTypes src
    CallProof.RowPremises (R.functions src) (R.started src start received) (w.realization src) env ms p
  after : j < e
  bound : e < p
  begins : ∃ s₀ caller g, BeginsAt (R.started src start received) env (ms j) s₀ caller g (ms (j + 1)) k.act
  stored : (ms (j + 1)).store = bindArgs store k.act passed
  running : RunningFrame (R.started src start received) env (ms e) s under k
  roots : ∀ name h, (name, h) ∈ passed → ∀ q ∈ heldPlaces h, KeptRoot s under.holding k.act q.root
  declaration : ∃ i f b, ∃ cb : Body R.BodyTy, ∃ id,
    AtNode (R.functions src) (w.realization src) k.point callee i f b ∧
    cb.params = f.boundary.bodyParams ∧ EntryBindings cb store id passed

/-- The caller only needs to account for places selected by the callee's
row at entry, including the writes of nested calls. -/
theorem source_root_edits {ms : Nat → Machine SourcePt} {p j e : Nat}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand under : Strand SourcePt} {a store out : Store} {events evs : List RowEvent}
    {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place} {rs : List Owned}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (row : CallRow R src prior s act (ms j) earlier g strand store events (.call entry given dests resume))
    {q : SPt} {before afterActs : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info afterActs)
    (stores : ArgumentStoresAgree a store events (.call entry given dests resume))
    (premises : letI := R.bodyTypes src
      CallProof.RowPremises (R.functions src) (R.started src start received) (w.realization src) env ms p)
    (none_ : NoneTaken (ms p))
    (standing : letI := R.bodyTypes src
      WritesStandAtEntry (R.started src start received) env (R.functions src) (w.realization src) ms p)
    (waiting : WaitsDeclared (R.bodies src) (R.functions src) w.views)
    (opens : OpensOnlyWhereWaiting (R.functions src) (w.realization src))
    (direct : ∀ i, i < p → Direct (R.started src start received) env (ms i))
    (after : j < e) (last : e < p)
    (step : stepBy (R.started src start received) env (ms j) s = some (ms (j + 1)))
    (path : DirectPath (R.started src start received) env s strand.frames.length (ms (j + 1)) (ms e))
    (deep : ∀ i, j + 1 < i → i ≤ e → FrameReach.Deep (ms i) s strand.frames.length)
    (endFrame : RunningFrame (R.started src start received) env (ms e) s under k)
    (frames : ∃ below rest, under.frames = k :: below :: rest ∧ below.act = g.act)
    (finish : stepBy (R.started src start received) env (ms e) s = some (ms (e + 1)))
    (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act) (ms e).store [] = .ok out evs (.ret rs))
    (source : ∃ fn i, (w.realization src).site k.point = some (fn, i)) :
    letI := R.bodyTypes src
    SourceInterval w src env start received ms p j e s under k info.callee store given ∧
    KeptOutside (KeptRoot s under.holding k.act)
      (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
        (ms (j + 1)) k.act d ∧ ParentsThere (ms (j + 1)).store d) ∧
        KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
      (a.emptied ((Control.call entry given dests resume).vacated store)) out := by
  letI := R.bodyTypes src
  have reaches : ∀ t, t ≤ p →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) (ms t) := by
    intro t le
    have walk := premises.run.reaches (Nat.zero_le t) le
    rw [premises.run.1] at walk
    exact walk
  have reach := reaches j (Nat.le_of_lt (Nat.lt_trans after last))
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (R.started src start received) env (ms j) s strand g :=
    ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨ci, cj, caller, callNode, ev, fa, ws, cb, boundary, here, body, atNode, final, called,
    enter, calleeBody, ⟨id, bindings⟩, ofName, layout, _⟩ :=
    ClauseReads.call_sides h.static owned run running stack row.row
  have next := reaches (j + 1) (Nat.le_trans after (Nat.le_of_lt last))
  have nextOwned := (h.runsAt free next).source
  have from_ : (w.realized src env start received).run.StepFrom (ms j) s strand (ms (j + 1)) :=
    ⟨owned, run.agree, row.running, step, run.share, run, nextOwned.edge owned.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨_, _, stackEnd, waits⟩ := frames
  have same := callee_act from_ pending mode stack row.row here body atNode final called (path.onRun (w.realized src env start received))
    (h.runsAt free endFrame.1).source endFrame.2.2.1 stackEnd waits
  obtain ⟨_, begun, checked, clear, _⟩ :=
    call_checked_with_destinations from_ nextOwned pending mode stack row.row here body atNode final called calleeBody
  obtain ⟨fn, i, site⟩ := source
  obtain ⟨_, at_, _⟩ := chained_all
    (premises.laid.chained endFrame.1 under (List.mem_of_find?_eq_some endFrame.2.2.1)) k
    (by rw [stackEnd]; exact List.mem_cons_self)
  obtain ⟨_, f, b, hf, hb, _⟩ := premises.laid.at_site at_ site
  have node : AtNode (R.functions src) (w.realization src) k.point fn i f b := ⟨site, hf, hb⟩
  have F := CallTurns.of_begun (R := w.realized src env start received) premises
    (calls_untouched h free premises.run none_) standing
    (h.runsAt free (reaches p (Nat.le_refl _))).source
    (SiteSteps.rows_local h.contexts.places free _) (fun t le => good_at h free (reaches t le))
    running step begun direct (FormsProof.machine_plain h.static
      (fun _ _ _ _ => SiteSteps.rows_local h.contexts.places free _) next).store after last deep h.runs
    waiting opens endFrame same node
  constructor
  · have callee := h.callees.calls g.point ci cj caller callNode ev fa ws here body atNode final called
      q before info afterActs into
    let first : Frame SourcePt :=
      { point := entry, act := (g.origin, ((ms j).counts g.origin).acts), dests, origin := g.origin }
    obtain ⟨⟨_, y, found, still, going, stack'⟩, _⟩ := from_.callControl pending mode stack row.row
    simp only [Machine.afterRow_counts] at stack'
    have firstRun : RunningFrame (R.started src start received) env (ms (j + 1)) s y first :=
      ⟨next, from_.callEnded pending mode stack row.row, found, still, going, _, stack'⟩
    have le := Nat.le_trans after (Nat.le_of_lt last)
    have firstSite : (w.realization src).site first.point = some (w.views.name fa, w.views.node fa 0) :=
      h.runs.site entry fa 0 enter
    obtain ⟨started, _⟩ := premises.laid.began premises.paths.selfTail (premises.run.before le) firstRun firstSite
    have ended := (premises.known (Nat.le_of_lt last) endFrame node).1
    rw [same] at ended
    obtain ⟨s₀, st₀, g₀, begins⟩ := F.begins
    have eq := Began.same premises.run begins (Nat.lt_trans after last) ended (Nat.le_of_lt last) started le
    rw [← eq, boundaryOf, hf] at ofName
    have matchBody : f.boundary = boundary := Option.some.inj ofName
    refine ⟨premises, after, last, ?_, ?_, endFrame, ?_, i, f, b, cb, id, ?_, ?_, bindings⟩
    · rw [same]
      exact ⟨s₀, st₀, g₀, begins⟩
    · rw [same]
      exact begun.stored
    · intro name h' mem q hq
      rw [same]
      exact (passed_roots begun checked path (h.runsAt free endFrame.1).source
        endFrame.2.1 endFrame.2.2.1 clear
        (h.frozenUnread free _ (Realized.run_at.mp begun.reached.2.2.1)).1 mem q hq).1
    · rw [callee, ← eq]
      exact node
    · rw [matchBody]
      exact layout
  obtain ⟨inside, mutableRoot, edits⟩ := caller_roots (Realized.run_rowsKeepHandles h.memberFree (h.ownership.handles free)) (Realized.run_hostValues h.memberFree (h.ownership.quiet free))
    (Realized.run_exits h.memberFree (h.ownership.walks free)) (Realized.run_starts h.memberFree (h.ownership.starts free)) F begun path endFrame same finish ran stores
  rw [same]
  exact edits.widen fun d hd _ => ⟨d, ⟨hd.1, inside d hd, mutableRoot d hd⟩, ov_covers_refl d⟩

/-- Recover the last row and its edits from the caller's arrival. Keep the
site test separate so the supplied case can use its own execution evidence. -/
theorem returned_edits {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {afterActs : List (Act (R.setting src))}
    (at_ : ArgumentsAt R src made earlier s g q before info afterActs st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args) :
    letI := R.bodyTypes src
    let ms := turn m prior
    ∃ n later under k rs atEnd, prior = n :: later ∧
      CalleeEnds R src prior s g.act earlier k rs atEnd ∧ atEnd.strand? s = some under ∧
      ((∃ fn i, (w.realization src).site k.point = some (fn, i)) →
        SourceInterval w src env start received ms prior.length earlier.length later.length s under k
          info.callee store passed ∧
        KeptOutside (KeptRoot s under.holding k.act)
          (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
            (ms (earlier.length + 1)) k.act d ∧
            ParentsThere (ms (earlier.length + 1)).store d) ∧
            KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store) := by
  letI := R.bodyTypes src
  obtain ⟨n, later, under, k, out, evs, rs, past, ends, found, run, direct, first, last, newest, after, bound,
    step, path, deep, endFrame, frames, finish, ran⟩ := returning_turns h covered free so ready arrives row
  refine ⟨n, later, under, k, rs, n.afterRow s out evs, past, ends, found, ?_⟩
  intro site
  rw [Machine.afterRow_store]
  rw [← first] at row step
  rw [← last] at path endFrame finish ran
  have none_ : NoneTaken (turn m prior prior.length) := by rw [newest]; exact so.inOrder
  exact source_root_edits h free row at_.into given.2.2.2.2.1
    (row_facts h free run none_) none_ (h.callRuns free _ _ run none_).standing h.callPaths.waiting
    h.callPaths.opens direct after bound step path deep endFrame frames finish ran site

/-- Use the ending supplied by the comparison, including the edits of its
last row, without requiring the caller's restored store. -/
theorem returned_edits_at {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {afterActs : List (Act (R.setting src))}
    (at_ : ArgumentsAt R src made earlier s g q before info afterActs st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    letI := R.bodyTypes src
    let ms := turn m prior
    ∃ n later under, prior = n :: later ∧ atEnd.strand? s = some under ∧
      ((∃ fn i, (w.realization src).site k.point = some (fn, i)) →
        SourceInterval w src env start received ms prior.length earlier.length later.length s under k
          info.callee store passed ∧
        KeptOutside (KeptRoot s under.holding k.act)
          (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
            (ms (earlier.length + 1)) k.act d ∧
            ParentsThere (ms (earlier.length + 1)).store d) ∧
            KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store) := by
  obtain ⟨n, later, under, k', rs', end', past, found, running, edits⟩ :=
    returned_edits h covered free so ready arrives row at_ given
  obtain ⟨rfl, rfl, rfl⟩ := ending_unique h free so row ends found
  exact ⟨n, later, under, past, running, edits⟩

end Kernel.DescribeProof.Returns
