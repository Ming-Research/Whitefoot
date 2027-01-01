module

public import Whitefoot.DescribeProof.AfterReturn
public import Whitefoot.DescribeProof.ArgumentVersions
public import Whitefoot.DescribeProof.DeliveryScope
public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.Entries

/-!
# From a body's return to the caller's next arrival (part L8, #2187)

Choose the live edge before taking the arguments. For every return on
that edge, the callee's guarantees supply the reads at the return. The
versions carried from the caller then agree at the continuation under
each valuation it admits. Only the acts receiving the result depend on
the form of the statement.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof Arrivals CallLanding _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The acts that receive a delivered value depend on the caller's
continuation, independently of how the call produced the value. -/
def ReceivesDelivery (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (e : SymEdge (R.setting src))
    (c : SymCall (R.setting src)) (st : State (R.setting src)) (a1 : ArrivalAt (R.setting src))
    (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src))
    (result : RootEntry (R.setting src).toRelSetting) : Prop :=
    let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    let vs := FromCall (st.applyAll e.acts) c.info a1 a2 result.held args
    (∀ v, vs v → CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) →
    ∃ b out, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b vs out ∧
      a2.sameBut b ∧ TakenResult R src m prior s f (S.applyAll (walkLeaves e c.after).2).readMeasures
        (walkLeaves e c.after).1 b out

/-- Body and host deliveries both resume at the first running machine.
Carry the caller's versions to the continuation and follow the same live
edge from there, including any deferred scope ends. -/
theorem delivered_way (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    (moment : R.Moment src m prior s f m.view [])
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (acts : ArgumentActs e.acts)
    (initial : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (argued : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events ctl a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events ctl (st.applyAll e.acts)
      c.info a1 args a2 params result atEnd view)
    (contract : ClauseReads.ContractAt R src (m :: prior) s made earlier g atEnd ctl view)
    (post : ResultGiven R src c.info a1 { a2 with history := view } params result)
    (windows : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll e.acts) a1 v →
      WindowsHeld (R.setting src) (st.applyAll e.acts) c.info v a1.store)
    (takes : ReceivesDelivery R src m prior s f e c st a1 args a2 result) :
    WayOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 result := by
  have returned := (return_arguments reads row at_ (fun _ => argued) kept contract post).2.2
  have follow := ReturnVersions.arguments_follow h covered formed free so row at_ acts initial kept.given
    windows (params := params) (result := result) (a2 := a2) (fun v hv cov => (returned v hv cov).1)
  obtain ⟨b, out, taken, same, landing⟩ := takes follow
  exact call_way h free known parts so.execution ready arrives row closed moment hf live source dst
    called at_ kept.same taken same landing (fun _ _ _ _ ended => absurd ended List.not_mem_nil)

/-- The local obligation at a body return. The destination is the one
saved at the call. The acts deferred to the walk are scope ends. -/
def BodyTakesResult (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
  ∀ made earlier g strand store events entry given dests resume,
    CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
    f = { g with point := resume } →
  ∀ (fn : SourceFn) (t : Tree),
  ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.src = g.point →
  ∀ c, e.call = some c →
    Delivered (R.params src) (R.stateParams src) (R.source src) fn g.point t g.act dests (.call entry given dests resume) resume e c →
  ∀ st inputs a1 args,
    ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args →
    Here R src made earlier s g strand fn t st inputs →
    ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.call entry given dests resume) a1 args →
  ∀ a2 params result atEnd k rs,
    BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume) (st.applyAll e.acts)
      c.info a1 args a2 params result atEnd k rs →
    ResultGiven R src c.info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd } params result →
    ReceivesDelivery R src m prior s f e c st a1 args a2 result

/-- Choose the caller edge before the argument valuation. Both returning
controls use the same destination and produce the same caller evidence
for the inputs actually supplied by the trace. -/
theorem delivery_at (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {dests : List Place} {next : SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (returns : Resumes ctl dests next) (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    (R.symbolic src).opens (PointReading.statement g.point) = [] ∧
    ∃ fn t, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn,
      e.src = g.point ∧ e.dst = next ∧ ∃ c, e.call = some c ∧
      Delivered (R.params src) (R.stateParams src) (R.source src) fn g.point t g.act dests ctl next e c ∧
      SymCode.into (R.symbolic src) e.callPoint =
        .continuation (SPt.of g.point) e.acts c.info (walkLeaves e c.after).2 ∧
      ∀ st inputs a1 args,
        ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
          (R.reading src made earlier s g) inputs →
        R.SlotsHold src g (R.reading src made earlier s g) inputs →
        Here R src made earlier s g strand fn t st inputs := by
  have before := soFar_before so row.before
  have runs := h.runsAt free (newest_reached before.execution)
  have plain := Others.ready_plain runs row.ready
  obtain ⟨z, fn, t, st0, _, here⟩ := here_of runs covered (so.before _ row.before) row.ready
    (SiteCode.has_of_ran h.contexts.sites plain row.row)
  have eq : z = strand := Option.some.inj (here.at_.symm.trans row.running)
  subst z
  obtain ⟨closed, e, live, source, c, called, landed, into⟩ :=
    delivery_edge returns h.accepts h.reads here row.row passes
  have dst : e.dst = next := by
    rcases landed.destination here.named here.stands with eq | ⟨_, _, _, init, next, empty, leaves⟩
    · exact eq
    · exact absurd empty (BlockBindings.atomic_leaves h.reads h.rows.formed here.mem here.stands init next leaves)
  refine ⟨closed, fn, t, e, live, source, dst, c, called, landed, into, ?_⟩
  intro st inputs a1 args at_ initial slots
  -- The edge fixes the state. Its argument run supplies the valuation
  -- predicate, which need not be the one originally chosen by here_of.
  have eqState := Option.some.inj (here.state.symm.trans at_.state)
  subst st0
  obtain ⟨state, v, found, holds, cov, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs h.laws h.sound h.accepts.headers known.formed (traced_run at_.traced)
  have eqCovered := Option.some.inj (found.symm.trans at_.state)
  subst state
  exact
    { here with admits := ⟨v, holds, cov⟩, walked := at_.walked, follows := initial, slots, started := at_.started }

theorem body_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior) (gives : BodyGives R src m prior)
    (windows : CallHoldsWindows R src env start m prior)
    (takes : BodyTakesResult R src m prior) : BodyGoesOn R src m prior := by
  intro s f ready arrives made earlier g strand store events entry given dests resume row passes
  obtain ⟨closed, fn, t, e, live, source, dst, c, called, landed, into, atCall⟩ :=
    delivery_at h covered free known so row .body passes
  refine ⟨e.callPoint, e.acts, c.info, (walkLeaves e c.after).2, into, ?_⟩
  intro st inputs a1 args at_ initial slots argued a2 params result atEnd k rs kept
  have post := gives s f ready arrives made earlier g strand store events entry given dests resume row
    _ _ _ _ st inputs a1 args at_ argued a2 params result atEnd k rs kept
  obtain ⟨frame, _, moment, _⟩ := returned_writes h free so.execution ready arrives row kept.ends
  have actual := atCall st inputs a1 args at_ initial slots
  have point : e.dst = f.point := dst.trans (congrArg Frame.point frame).symm
  exact delivered_way h covered formed free known parts so reads ready arrives row closed moment actual.mem
    live source point called at_ landed.properties.1 initial argued kept.toStoreKept kept.contract post
    (windows s f ready arrives made earlier g strand store events entry given dests resume row _ _ _ _ st inputs a1 args at_)
    (takes s f ready arrives made earlier g strand store events entry given dests resume row frame fn t e live source c
      called landed st inputs a1 args at_ actual argued a2 params result atEnd k rs kept post)

end Kernel.DescribeProof
