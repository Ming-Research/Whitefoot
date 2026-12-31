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
    Delivered (R.params src) (R.stateParams src) (R.source src) fn g.point t g.act dests entry resume e c →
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
    let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    let vs := FromCall (st.applyAll e.acts) c.info a1 a2 result.held args
    (∀ v, vs v → CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) →
    ∃ b out, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b vs out ∧
      a2.sameBut b ∧ TakenResult R src m prior s f (S.applyAll (walkLeaves e c.after).2).readMeasures
        (walkLeaves e c.after).1 b out

theorem body_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior) (gives : BodyGives R src m prior)
    (windows : CallHoldsWindows R src env start m prior)
    (takes : BodyTakesResult R src m prior) : BodyGoesOn R src m prior := by
  intro s f ready arrives made earlier g strand store events entry given dests resume row passes
  have before := soFar_before so row.before
  have runs := h.runsAt free (newest_reached before.execution)
  have plain := Others.ready_plain runs row.ready
  obtain ⟨z, fn, t, st0, _, here⟩ := here_of runs covered (so.before _ row.before) row.ready
    (SiteCode.has_of_ran h.contexts.sites plain row.row)
  have eq : z = strand := Option.some.inj (here.at_.symm.trans row.running)
  subst z
  obtain ⟨closed, e, live, source, c, called, landed, into⟩ :=
    body_edge h.accepts h.reads here row.row passes
  refine ⟨e.callPoint, e.acts, c.info, (walkLeaves e c.after).2, into, ?_⟩
  intro st inputs a1 args at_ initial slots argued a2 params result atEnd k rs kept
  have post := gives s f ready arrives made earlier g strand store events entry given dests resume row
    _ _ _ _ st inputs a1 args at_ argued a2 params result atEnd k rs kept
  have returned := (return_arguments reads row at_ (fun _ => argued) kept.toStoreKept kept.contract post).2.2
  have follow := ReturnVersions.arguments_follow h covered formed free so row at_ landed.properties.1 initial kept.given
    (windows s f ready arrives made earlier g strand store events entry given dests resume row _ _ _ _ st inputs a1 args at_)
    (params := params) (result := result) (a2 := a2) (fun v hv cov => (returned v hv cov).1)
  obtain ⟨frame, _, moment, _⟩ := returned_writes h free so.execution ready arrives row kept.ends
  have dst : e.dst = resume := by
    rcases landed.destination here.named here.stands with eq | ⟨_, _, _, init, next, empty, leaves⟩
    · exact eq
    · exact absurd empty (BlockBindings.atomic_leaves h.reads h.rows.formed here.mem here.stands init next leaves)
  -- The edge fixes the state. Its argument run supplies the valuation
  -- predicate, which need not be the one originally chosen by here_of.
  have eqState := Option.some.inj (here.state.symm.trans at_.state)
  subst st0
  obtain ⟨state, v, found, holds, cov, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs h.laws h.sound h.accepts.headers known.formed (traced_run at_.traced)
  have eqCovered := Option.some.inj (found.symm.trans at_.state)
  subst state
  have actual : Here R src made earlier s g strand fn t st inputs :=
    { here with admits := ⟨v, holds, cov⟩, traced := at_.traced, follows := initial, slots, started := at_.started }
  obtain ⟨b, out, taken, same, landing⟩ := takes s f ready arrives made earlier g strand store events
    entry given dests resume row frame fn t e live source c called landed
    st inputs a1 args at_ actual argued a2 params result atEnd k rs kept post follow
  have point : e.dst = f.point := dst.trans (congrArg Frame.point frame).symm
  exact call_way h free known parts so.execution ready arrives row closed moment here.mem live source point
    called at_ kept.same taken same landing

end Kernel.DescribeProof
