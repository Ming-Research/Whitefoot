module

public import Whitefoot.RowActsStatements.Arrivals
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeStatements.Composition

/-!
# The pieces give that symbolic execution describes real execution (part L8)

`piecesDescribe` proves `PiecesDescribe` by induction on an execution's
machines. `all_viewed` uses `all_described` while every machine in the
execution prefix satisfies `CallsOnly`. Even a group of calls can leave a
`.launch` frame when it reads references before launch. From the first
failure of `CallsOnly` onwards, `RunLaunchesTaken` covers the preparatory
read and launch of a run, `LoopStepsTaken` covers loop steps, and
`MemberInnerSteps` (#2353) covers the remaining steps, including subsequent
calls and returns.

In `all_described`, a strand that executes a row next at the newest machine either has
the record it had, and `OthersKeep.others` carries its run; or began an overlap
site's members, and `SiteStepsTake.launches` carries the run of the activation
that reached the site; or arrived in the last step. Then its arrival is reached
from an entry, a row's point, a call's continuation or a member's return
(`RowsTake`, `EntersAndReturns`, `SiteStepsTake.returns`), and the transfers on
that way (`StepWay`) are a run, one after another (`Reader.Walked.way`): each asks
beside its acts only what `JoinsTake` and `ReadsThere` say of it. The run ends
at the machine's arrival by `SymRun.others`, the edges the joins took being
the record's (`JoinsTake.took`) and the references valid there valid at the way's
end (`moment_from`). The names of a started call's arguments stand there for what
the start gave the function (`kept_way`).
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-! ## The way to an arrival is a run -/

/-- Each edge on the way to an arrival of the newest machine, from a walk that
ends where it begins, reaches an arrival that the state there covers
(`Reader.Seen`). The transfers alone take the edge (the run that keeps
nothing). `EdgeFacts.seen` proves it from what the single edges give. -/
def EdgesSeen (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ (p q : SPt) (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop),
      R.Walked src s f.readAct (m :: prior) p a before → SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.OnTheWay src m prior s f p a before q b after →
      SymRun (R.setting src) (R.symbolic src) (R.derives src) (fun _ _ _ => True) q b after → R.Seen src q b after

/-- A transfer on the way to an arrival is one of a run: what a run asks of a
header and of an invariant statement is what the pieces say of the way, and
`has`, what the run keeps there. The header's last visit ends a run of the
program, which keeps no less (`keeps`). -/
theorem step_onward {good : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop}
    (keeps : ∀ p a inputs, R.Seen src p a inputs → good p a inputs) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (way : R.OnTheWay src m prior s f p a before q b after)
    (run : SymRun (R.setting src) (R.symbolic src) (R.derives src) good p a before) (has : good q b after) :
    SymRun (R.setting src) (R.symbolic src) (R.derives src) good q b after := by
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken => exact .step p q acts st a b before after into at_ run taken
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    exact .join q j fork inputs i p acts st a a' before out into input at_ run taken
  | headerEnter _ _ acts h st _ _ _ out into at_ taken =>
    obtain ⟨binder, summaries, apart⟩ := joins.enters s f ready arrives q p acts h st a b before out into at_ taken way
    obtain ⟨available, endpoints, clauses, sources⟩ :=
      reads.enters s f ready arrives q p acts h st a b before out into at_ taken way
    exact .headerEnter q p acts h st a b before out into at_ run taken binder summaries apart available endpoints
      clauses sources has
  | headerNext _ _ e acts eacts h st est _ _ _ out into next entering at_ taken =>
    obtain ⟨previous, earlier, before_, kept, binder, counts, took, summaries⟩ :=
      joins.goesOn s f ready arrives q p e acts eacts h st est a b before out into next entering at_ taken way
    obtain ⟨available, held, sources⟩ :=
      reads.goesOn s f ready arrives q p e acts eacts h st est a b before out into next entering at_ taken way
    exact .headerNext q p e acts eacts h st est previous a b earlier before out into next entering at_
      (before_.weaken keeps) run
      taken kept binder counts took available summaries held sources has
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    obtain ⟨available, held⟩ :=
      reads.invariants s f ready arrives q p acts inv site st a b before out into at_ taken way
    exact .invariant q p acts inv site st a b before out into at_ run taken
      (joins.apart q p acts inv site st into at_) available held has

/-- The run a walk goes on with over such a transfer keeps what a run of the
program keeps. -/
theorem step_run {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) (seen : EdgesSeen R src m prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (walked : R.Walked src s f.readAct (m :: prior) p a before)
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (way : R.OnTheWay src m prior s f p a before q b after) : R.Run src q b after := by
  have run := traced_run walked.traced
  exact step_onward (fun _ _ _ has => has) reads joins ready arrives step way run (seen s f ready arrives p q a b before after walked step way
    (step_onward (fun _ _ _ _ => trivial) reads joins ready arrives step way (run.weaken fun _ _ _ _ => trivial) trivial))

/-- The transfers on the way to an arrival continue a walk that stands where
the way begins (`Reader.Begins`). -/
theorem _root_.Kernel.Reader.Walked.way {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt}
    (reads : ReadsThere R src m prior) (joins : JoinsTake R src m prior) (seen : EdgesSeen R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {p r : SPt} {a last : ArrivalAt (R.setting src)}
    {before to_ : SValuation → Prop} {t : MomentView} {ends : List Root} (moment : R.Moment src m prior s f t ends)
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) p a before r last to_) :
    r = SPt.of f.point → R.Walked src s f.readAct (m :: prior) p a before →
      (∃ start a0 from0, R.Begins src m prior s f start a0 from0 ∧
        R.WayIn src f.readAct t ends start a0 from0 p a before) →
      Settles (R.symbolic src) (R.derives src) r to_ last (R.reading src m prior s f) →
      R.Walked src s f.readAct (m :: prior) r last to_ := by
  induction way with
  | here => intro _ walked _ _; exact walked
  | last p q a b before after step valid =>
    intro point walked begun settles
    subst point
    have on : R.OnTheWay src m prior s f p a before _ b after :=
      ⟨walked.traced, t, ends, moment, begun, valid, b, after, .inl ⟨rfl, rfl, rfl⟩, settles⟩
    exact .edge m prior f p _ a b before after walked ready arrives rfl step on
      (step_run reads joins seen ready arrives walked step on)
  | more p q r a b last before here to_ step valid between rest ih =>
    intro point walked begun settles
    subst point
    have on : R.OnTheWay src m prior s f p a before q b here :=
      ⟨walked.traced, t, ends, moment, begun, valid, last, to_, .inr ⟨between, rest⟩, settles⟩
    obtain ⟨start, a0, from0, begins, since⟩ := begun
    exact ih rfl (.edge m prior f p q a b before here walked ready arrives rfl step on
        (step_run reads joins seen ready arrives walked step on))
      ⟨start, a0, from0, begins, SymChain.snoc since step ⟨between, valid⟩⟩ settles

/-- The last arrival of a step's way is one it passes. -/
theorem stepWay_last {ok : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (way : R.StepWay src ok p a before q b after) : ok q b := by
  induction way with
  | here _ _ _ _ valid => exact valid
  | last _ _ _ _ _ _ _ valid => exact valid
  | more _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- One step of the machine: a walk that stands where the way to an arrival
begins comes to the arrival's own reading. The way is that of
`Reader.ReachedFrom`, begun at the walk in hand. -/
theorem _root_.Kernel.Reader.Walked.arrives {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt}
    (reads : ReadsThere R src m prior) (joins : JoinsTake R src m prior) (seen : EdgesSeen R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {start : SPt} (from_ : R.StartsFrom src prior s f start)
    {a0 last : ArrivalAt (R.setting src)} {from0 to_ : SValuation → Prop}
    (walked : R.Walked src s f.readAct (m :: prior) start a0 from0) (begins : R.Begins src m prior s f start a0 from0)
    (before : a0.took = R.tookBefore src prior s f.readAct) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends)
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) start a0 from0 (SPt.of f.point) last to_)
    (settles : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f))
    (valid : R.ValidFrom src f.readAct (SPt.of f.point) last (R.reading src m prior s f)) :
    R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) to_ := by
  have done := Reader.Walked.way reads joins seen ready arrives moment way rfl walked
    ⟨start, a0, from0, begins, .nil start a0 from0⟩ settles
  exact .settles m prior f last to_ done (.inl ready) rfl settles valid
    (joins.took s f ready arrives start from_ a0 from0 last to_ walked.traced before
      (stepWay_mono (fun _ _ _ => trivial) way) (traced_run done.traced) settles)

/-- On the way to an arrival in the reach of a start the arguments of the call
it started keep their values. `first` is the last point before the way at
which a machine stood. -/
theorem kept_way {m : Machine SourcePt} {prior : List (Machine SourcePt)} (known : CodeKnown R src)
    (reads : ReadsThere R src m prior) (joins : JoinsTake R src m prior) (seen : EdgesSeen R src m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) {p0 : SPt} {acts0 : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (given : (p0, acts0, info) ∈ (R.symbolic src).starts) {first : SPt}
    (from_ : first = p0 ∨ Reader.startReach p0 first = true) (reached : Reader.startReach p0 (SPt.of f.point) = true)
    {args : List (String × Held)} {p r : SPt} {a last : ArrivalAt (R.setting src)} {before to_ : SValuation → Prop}
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) p a before r last to_) :
    r = SPt.of f.point → R.Walked src s f.readAct (m :: prior) p a before →
      (∃ start a0 from0, R.Begins src m prior s f start a0 from0 ∧
        R.WayIn src f.readAct t ends start a0 from0 p a before) →
      Settles (R.symbolic src) (R.derives src) r to_ last (R.reading src m prior s f) →
      (p = first ∨ (R.Between src p ∧ R.Leads src first p)) → R.ArgumentsKept src p before info args →
      R.ArgumentsKept src r to_ info args := by
  induction way with
  | here => intro _ _ _ _ _ kept; exact kept
  | last p q a b before after step valid =>
    intro point walked begun settles came kept
    subst point
    have run := step_run reads joins seen ready arrives walked step
      ⟨walked.traced, t, ends, moment, begun, valid, b, after, .inl ⟨rfl, rfl, rfl⟩, settles⟩
    exact step_kept known given from_ reached step run came (.inl rfl) kept
  | more p q r a b d before here after step valid tag rest ih =>
    intro point walked begun settles came kept
    subst point
    have on : R.OnTheWay src m prior s f p a before q b here :=
      ⟨walked.traced, t, ends, moment, begun, valid, d, after, .inr ⟨tag, rest⟩, settles⟩
    have run := step_run reads joins seen ready arrives walked step on
    obtain ⟨start, a0, from0, begins, since⟩ := begun
    exact ih rfl (.edge m prior f p q a b before here walked ready arrives rfl step on run)
      ⟨start, a0, from0, begins, SymChain.snoc since step ⟨tag, valid⟩⟩ settles
      (.inr ⟨.inl tag, leads_on came (edge_of_step step)⟩)
      (step_kept known given from_ reached step run came (.inr ⟨.inl tag, leads_of_way rest⟩) kept)

/-- The way of a step in the reach of a start begins at the last point a
machine stood at, or at a continuation there, and that point is the start's or
in its reach. -/
theorem way_begins {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} {start : SPt}
    (from_ : R.StartsFrom src prior s f start) {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {g : Frame SourcePt} {args : List (String × Held)} {acts : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (row : R.StartRow src (m :: prior) s f.readAct n later g args acts info)
    (reach : Reader.InReach (m :: prior) s f.readAct later (SPt.of g.point)) :
    ∃ first, (first = SPt.of g.point ∨ Reader.startReach (SPt.of g.point) first = true) ∧
      (start = first ∨ (R.Between src start ∧ R.Leads src first start)) := by
  have sub := start_before row
  unfold Reader.StartsFrom at from_
  cases point : R.lastPoint src prior s f with
  | none => exact absurd point (arrived_before ex sub row.ready row.own)
  | some p =>
    rw [point] at from_
    obtain ⟨made, earlier, g', ⟨sub', ready', own', last⟩, here⟩ := last_left ex point
    refine ⟨SPt.of p, ?_, ?_⟩
    · have newer : ¬ earlier.length < later.length := fun lt => last n later sub lt g row.own row.ready
      by_cases same : later.length = earlier.length
      · have one : n :: later = made :: earlier :=
          (List.suffix_of_suffix_length_le sub sub' (by simp [same])).eq_of_length (by simp [same])
        injection one with en _
        subst en
        rw [ready_frame row.ready ready', here]
        exact .inl rfl
      · rw [← here]
        exact .inr (reach made earlier (sub'.trans (List.suffix_cons _ _)) (by omega) g' ready' own')
    · rcases from_ with rfl | ⟨before, info', after, into⟩
      · exact .inl rfl
      · refine .inr ⟨.inr ⟨_, before, info', after, into⟩, .on _ start start (.inl ?_) (.inl rfl) (.here start)⟩
        rw [into]
        exact List.mem_cons_self

/-- An arrival reached from a walk where the activation stood before the step
is a walk's, whose versions follow the store, whose hidden slots hold what it
names, and which keeps the arguments of the calls the activation started. -/
theorem reached_walked {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) (known : CodeKnown R src) (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) (seen : EdgesSeen R src m prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (since : ∀ t ends, R.Moment src m prior s f t ends → ∀ a, R.ValidIn src f.readAct t ends (SPt.of f.point) a →
      R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f))
    {start : SPt} (from_ : R.StartsFrom src prior s f start) (h : R.ReachedFrom src m prior s f start) :
    ∃ inputs, R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      R.SlotsHold src f (R.reading src m prior s f) inputs ∧ R.StartedHold src (m :: prior) s f inputs := by
  obtain ⟨a0, from0, last, to_, walked, begins, before, ⟨t, ends, moment, way, kept⟩, settles, follow, slots⟩ := h
  have begun : ∃ start' a0' from0', R.Begins src m prior s f start' a0' from0' ∧
      R.WayIn src f.readAct t ends start' a0' from0' start a0 from0 := ⟨start, a0, from0, begins, .nil start a0 from0⟩
  refine ⟨to_, walked.arrives reads joins seen ready arrives from_ begins before moment way settles
    (since t ends moment last (stepWay_last way)),
    follow, slots, ?_⟩
  intro n later g args acts info row reach
  obtain ⟨first, near, came⟩ := way_begins ex from_ row reach
  have reached : Reader.startReach (SPt.of g.point) (SPt.of f.point) = true := by
    refine reach m prior (List.suffix_refl _) ?_ f ready rfl
    have size := (start_before row).length_le
    simp only [List.length_cons] at size
    omega
  rcases kept n later g args acts info row reach with held | ⟨q, b, here, step, valid, goes, held⟩
  · exact kept_way known reads joins seen ready arrives moment row.given near reached way rfl walked begun settles came
      held
  · rcases goes with ⟨rfl, rfl, rfl⟩ | ⟨tag, rest⟩
    · exact held
    · have on : R.OnTheWay src m prior s f start a0 from0 q b here :=
        ⟨walked.traced, t, ends, moment, begun, valid, last, to_, .inr ⟨tag, rest⟩, settles⟩
      have run := step_run reads joins seen ready arrives walked step on
      exact kept_way known reads joins seen ready arrives moment row.given near reached rest rfl
        (.edge m prior f start q a0 b from0 here walked ready arrives rfl step on run)
        ⟨start, a0, from0, begins, .cons start q q a0 b b from0 here here step ⟨tag, valid⟩ (.nil q b here)⟩ settles
        (.inr ⟨.inl tag, leads_on came (edge_of_step step)⟩) held

/-! ## The newest machine -/

/-- What the pieces say of one machine of an execution, and that a reference
valid there was valid at the moment the way to an arrival reads. -/
structure PiecesAt (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  others : OthersKeep R src env m prior
  rows : RowsTake R src env start m prior
  objects : R.ObjectStatesHold src env start (m :: prior)
  reads : ReadsThere R src m prior
  enters : EntersAndReturns R src env start m prior
  joins : JoinsTake R src m prior
  seen : EdgesSeen R src m prior
  since : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ t ends, R.Moment src m prior s f t ends →
    ∀ a, R.ValidIn src f.readAct t ends (SPt.of f.point) a →
      R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f)
  sites : SiteStepsTake R src env start m prior

/-- An arrival is a site's launch, comes to one, or is one of its activation. -/
theorem launches_or_arrives {ms : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {a : StepArrival SourcePt} (mem : a ∈ arrivalsAt (fromStart ms) (ms.length - 1))
    (here : a.strand = s ∧ a.frame = f) :
    Reader.Launches ms s f ∨ Reader.Prepares ms s f ∨ Reader.Arrives ms s f := by
  by_cases launch : a.how = .enter ∧ f.point.callAct?.isSome = true
  · exact .inl ⟨a, mem, here.1, here.2, launch⟩
  · by_cases there : Reader.AtLaunch f
    · exact .inr (.inl ⟨⟨a, mem, here.1, here.2⟩, there⟩)
    · exact .inr (.inr ⟨a, mem, here.1, here.2, launch, there⟩)

/-- A strand that executes a row next at the newest machine has the record it
had before the last step, began a site's members, read what they are given, or
arrived. -/
theorem same_or_arrives {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) :
    (∃ m0 before, prior = m0 :: before ∧ Ready m0 s f ∧ m.strand? s = m0.strand? s) ∨
      Reader.Launches (m :: prior) s f ∨ Reader.Prepares (m :: prior) s f ∨ Reader.Arrives (m :: prior) s f := by
  cases prior with
  | nil =>
    refine .inr ?_
    have start : m = Machine.start (R.started src start received) := ex
    obtain ⟨_, st, hs, _, _, _, rest, hf⟩ := ready
    obtain ⟨a, ha, here⟩ := startArrivals_of hs hf
    have zero : (fromStart [m])[0]? = some m := by simp [fromStart]
    refine launches_or_arrives (a := a) ?_ here
    show a ∈ arrivalsAt (fromStart [m]) 0
    rw [arrivalsAt_zero zero]
    exact ha
  | cons m0 before =>
    have ex' : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧
        Execution (R.started src start received) env (m0 :: before) := ex
    obtain ⟨⟨from_, step⟩, earlier⟩ := ex'
    have at0 := fromStart_last m0 before
    by_cases same : m.strand? s = m0.strand? s
    · exact .inl ⟨m0, before, rfl, ready_of_same (running_of_stepAt step) ready same, same⟩
    · refine .inr ?_
      obtain ⟨a, ha, here⟩ := stepArrives (execution_reaches earlier _ _ at0) step ready same
      refine launches_or_arrives (a := a) ?_ here
      show a ∈ arrivalsAt (fromStart (m :: m0 :: before)) (before.length + 1)
      have h0 : (fromStart (m :: m0 :: before))[before.length]? = some m0 := by
        have len : (fromStart (m0 :: before)).length = before.length + 1 := by simp [fromStart]
        rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
        exact at0
      have h1 : (fromStart (m :: m0 :: before))[before.length + 1]? = some m := fromStart_last m (m0 :: before)
      rw [arrivalsAt_succ h0 h1]
      exact ha

/-- The newest arrival needs no proof of a call, return or stop from it. -/
theorem describe_incoming {m : Machine SourcePt} {prior : List (Machine SourcePt)} (known : CodeKnown R src)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (incoming : ArrivalsReached R src env start m prior)
    (objects : R.ObjectStatesHold src env start (m :: prior)) (reads : ReadsThere R src m prior)
    (enters : EntersAndReturns R src env start m prior) (joins : JoinsTake R src m prior)
    (seen : EdgesSeen R src m prior) (since : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ t ends, R.Moment src m prior s f t ends →
      ∀ a, R.ValidIn src f.readAct t ends (SPt.of f.point) a →
        R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f))
    (sites : SiteStepsTake R src env start m prior) : R.Described src env start (m :: prior) :=
by
  refine ⟨fun s f ready source => ?_, objects⟩
  -- A step of a site that leaves the activation at its statement.
  have stays : StepKeepsArrival R src m prior s f → ∃ inputs,
      R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
        R.SlotsHold src f (R.reading src m prior s f) inputs ∧ R.StartedHold src (m :: prior) s f inputs := by
    rintro ⟨m0, before, f0, eq, ready0, act, point, keeps⟩
    have described : R.Described src env start (m0 :: before) := so.before _ (by rw [eq]; exact List.suffix_refl _)
    have source0 : R.InSource src f0.point := by
      have fn : f0.point.fn = f.point.fn := congrArg SPt.fn point
      show ((R.source src).fn? f0.point.fn).isSome = true
      rw [fn]
      exact source
    obtain ⟨inputs, walked, follow, slots, started⟩ := described.1 s f0 ready0 source0
    obtain ⟨settles, valid, took, follows, held, starts⟩ := keeps inputs walked.traced
    rw [act, point] at walked valid
    rw [point] at settles
    have followed := follows follow
    rw [point] at followed
    refine ⟨inputs, .settles m prior f _ inputs ?_ (.inl ready) rfl settles valid took, followed, held slots,
      starts started⟩
    rw [eq]
    exact .later m (m0 :: before) _ _ inputs walked
  rcases same_or_arrives so.execution ready with ⟨m0, before, eq, ready0, same⟩ | launch | prepares | arrives
  · have described : R.Described src env start (m0 :: before) := so.before _ (by rw [eq]; exact List.suffix_refl _)
    obtain ⟨inputs, walked, follow, slots, started⟩ := described.1 s f ready0 source
    obtain ⟨settles, valid, took, keeps, held⟩ := others.others m0 before eq s f ready same inputs walked.traced
    subst eq
    exact ⟨inputs, .settles m _ f _ inputs (.later m (m0 :: before) _ _ inputs walked) (.inl ready) rfl settles
      valid took, keeps follow, held slots, started_same same started⟩
  · exact stays (sites.launches s f ready launch)
  · exact stays (sites.prepares s f ready prepares)
  · cases point : R.lastPoint src prior s f with
    | none =>
      obtain ⟨start, sig, into, reached⟩ := enters.enters s f ready source arrives point
      have from_ : R.StartsFrom src prior s f start := by
        unfold Reader.StartsFrom
        rw [point]
        exact ⟨sig, into⟩
      exact reached_walked so.execution known reads joins seen ready arrives
        (since s f ready arrives) from_ reached
    | some p =>
      by_cases call : PassesCall (R.symbolic src) (SPt.of p)
      · obtain ⟨start, before, info, after, into, reached⟩ := enters.returns s f ready arrives p point call
        have from_ : R.StartsFrom src prior s f start := by
          unfold Reader.StartsFrom
          rw [point]
          exact .inr ⟨before, info, after, into⟩
        exact reached_walked so.execution known reads joins seen ready arrives
          (since s f ready arrives) from_ reached
      · have from_ : R.StartsFrom src prior s f (SPt.of p) := by
          unfold Reader.StartsFrom
          rw [point]
          exact .inl rfl
        cases site : p.returnsMember with
        | true =>
          exact reached_walked so.execution known reads joins seen ready arrives
            (since s f ready arrives) from_
            (sites.returns s f ready arrives p point site)
        | false =>
          exact reached_walked so.execution known reads joins seen ready arrives
            (since s f ready arrives) from_
            (incoming s f ready source arrives p point site call)

/-- The newest machine is described where every one before it is. -/
theorem newest_described {m : Machine SourcePt} {prior : List (Machine SourcePt)} (known : CodeKnown R src)
    (so : DescribedSoFar (R := R) src env start received m prior) (pieces : PiecesAt R src env start m prior) :
    R.Described src env start (m :: prior) := by
  exact describe_incoming known so pieces.others pieces.rows.arrives pieces.objects pieces.reads
    pieces.enters pieces.joins pieces.seen pieces.since pieces.sites

/-! ## Every machine -/

/-- Every machine of an execution that takes no group's permission and satisfies
`CallsOnly` throughout is described, by induction on the execution. -/
theorem all_described (known : CodeKnown R src)
    (pieces : ∀ m prior, DescribedSoFar (R := R) src env start received m prior → PiecesAt R src env start m prior) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
      Execution (R.started src start received) env (m :: prior) →
      NoneTaken m → (∀ n ∈ m :: prior, n.CallsOnly (R.code src)) → R.DescribedBefore src env start (m :: prior)
  | [], m, ex, none_, calls => by
    have before : R.DescribedBefore src env start [] := by
      intro ms suffix_
      rw [List.suffix_nil.mp suffix_]
      exact True.intro
    have so : DescribedSoFar (R := R) src env start received m [] := ⟨ex, none_, fun n hn => (calls n hn).orLaunch, before⟩
    intro ms suffix_
    rcases List.suffix_cons_iff.mp suffix_ with rfl | shorter
    · exact newest_described known so (pieces m [] so)
    · exact before ms shorter
  | m0 :: rest, m, ex, none_, calls => by
    have ex' : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧
        Execution (R.started src start received) env (m0 :: rest) := ex
    have before := all_described known pieces rest m0 ex'.2 (noneTaken_before ex none_)
      fun n hn => calls n (List.mem_cons_of_mem _ hn)
    have so : DescribedSoFar (R := R) src env start received m (m0 :: rest) := ⟨ex, none_, fun n hn => (calls n hn).orLaunch, before⟩
    intro ms suffix_
    rcases List.suffix_cons_iff.mp suffix_ with rfl | shorter
    · exact newest_described known so (pieces m (m0 :: rest) so)
    · exact before ms shorter

/-- An execution satisfying `CallsOrLaunch` throughout is read as it is. -/
theorem asStatements_callsOrLaunch {c : SiteCode} {ms : List (Machine SourcePt)} (calls : ∀ n ∈ ms, n.CallsOrLaunch c) :
    ms.map (Machine.asStatements c) = ms :=
  (List.map_congr_left fun n hn => Machine.asStatements_callsOrLaunch (calls n hn)).trans (List.map_id _)

/-- What is described of an execution satisfying `CallsOrLaunch` throughout is described of it
as the source's statements have it. -/
theorem asSource_callsOrLaunch {ms : List (Machine SourcePt)} (calls : ∀ n ∈ ms, n.CallsOrLaunch (R.code src))
    (h : R.Described src env start ms) : R.DescribedAsSource src env start ms := by
  cases ms with
  | nil => exact True.intro
  | cons m prior =>
    have newest := Machine.asStatements_callsOrLaunch (calls m List.mem_cons_self)
    have before := asStatements_callsOrLaunch fun n hn => calls n (List.mem_cons_of_mem _ hn)
    refine ⟨fun s f ready => ?_, h.2⟩
    rw [newest] at ready ⊢
    rw [before]
    exact h.1 s f ready

theorem asStatements_calls {c : SiteCode} {ms : List (Machine SourcePt)} (calls : ∀ n ∈ ms, n.CallsOnly c) :
    ms.map (Machine.asStatements c) = ms :=
  asStatements_callsOrLaunch (fun n hn => (calls n hn).orLaunch)

/-- What is described of an execution satisfying `CallsOnly` throughout is described of it
as the source's statements have it. -/
theorem asSource_calls {ms : List (Machine SourcePt)} (calls : ∀ n ∈ ms, n.CallsOnly (R.code src))
    (h : R.Described src env start ms) : R.DescribedAsSource src env start ms :=
  asSource_callsOrLaunch (fun n hn => (calls n hn).orLaunch) h

/-- Every machine of an execution that takes no group's permission is described
as the source's statements have it: by the pieces while `CallsOnly` holds,
and from its first failure by what each kind of step gives. -/
theorem all_viewed (known : CodeKnown R src)
    (pieces : ∀ m prior, DescribedSoFar (R := R) src env start received m prior → PiecesAt R src env start m prior)
    (viewed : ∀ m prior, ViewedSoFar (R := R) src env start received m prior →
      (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
        R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f) ∧
      R.ObjectStatesHold src env start (m :: prior)) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
      Execution (R.started src start received) env (m :: prior) →
      NoneTaken m → ∀ ms, ms <:+ m :: prior → R.DescribedAsSource src env start ms := by
  have newest : ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
      Execution (R.started src start received) env (m :: prior) →
      NoneTaken m → (∀ ms, ms <:+ prior → R.DescribedAsSource src env start ms) →
        ∀ ms, ms <:+ m :: prior → R.DescribedAsSource src env start ms := by
    intro prior m ex none_ before ms suffix_
    by_cases calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src)
    · exact asSource_calls (fun n hn => calls n (suffix_.subset hn))
        (all_described known pieces prior m ex none_ calls ms suffix_)
    · have members : ∃ n ∈ m :: prior, ¬ n.CallsOnly (R.code src) := by
        simpa only [Classical.not_forall, Classical.not_imp, exists_prop] using calls
      rcases List.suffix_cons_iff.mp suffix_ with rfl | shorter
      · exact viewed m prior ⟨ex, none_, members, before⟩
      · exact before ms shorter
  intro prior
  induction prior with
  | nil =>
    intro m ex none_
    refine newest [] m ex none_ fun ms suffix_ => ?_
    rw [List.suffix_nil.mp suffix_]
    exact True.intro
  | cons m0 rest ih =>
    intro m ex none_
    exact newest (m0 :: rest) m ex none_ (ih m0 (execution_tail ex).2 (noneTaken_before ex none_))

/-! ## Every ready strand is described -/

/-- Locate this occurrence before forgetting its index. Equal readings at
different turns need evidence at their own execution prefixes. -/
theorem ready_occurrence {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (view : Machine SourcePt → Machine SourcePt)
    (keepsIds : ∀ m, (view m).strands.map (·.id) = m.strands.map (·.id))
    (i : Nat) (v : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (at_ : (fromStart (ms.map view))[i]? = some v) (pair : (s, f) ∈ readyOf v) :
    ∃ (m : Machine SourcePt) (prior : List (Machine SourcePt)), v = view m ∧ prior.length = i ∧ m :: prior <:+ ms ∧ Ready (view m) s f ∧
      (arrivalRecords (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
        (fromStart (ms.map view)))[i]? = R.recordsOf src ((m :: prior).map view) := by
  obtain ⟨more, before, eq, size⟩ := machine_at _ i v at_
  obtain ⟨front, back, split_, rfl, rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨m, prior, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp rest
  have size : prior.length = i := by rw [← size, List.length_map]
  have there : (fromStart ms)[i]? = some m := by
    have whole : fromStart ms = fromStart prior ++ m :: fromStart front := by simp [fromStart, split_]
    have len : (fromStart prior).length = i := by simp [fromStart, size]
    rw [whole, ← len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have ids : ((view m).strands.map (·.id)).Nodup := by
    rw [keepsIds]
    exact strandIds_nodup (execution_reaches ex _ _ there)
  have ready : Ready (view m) s f := (readyOf_iff ids).mp pair
  have whole : fromStart (ms.map view) =
      fromStart ((m :: prior).map view) ++
        fromStart (front.map view) := by
    simp [fromStart, split_]
  have records : (arrivalRecords (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
        (fromStart (ms.map view)))[i]? =
      R.recordsOf src ((m :: prior).map view) := by
    have lt : i < (fromStart ((m :: prior).map view)).length := by
      simp [fromStart, size]
    rw [whole, arrivalRecords_append _ _ i lt]
    show _ = (arrivalRecords _ _ _ (fromStart ((m :: prior).map view)))[
      ((m :: prior).map view).length - 1]?
    rw [List.length_map, List.length_cons, Nat.add_sub_cancel, size]
  exact ⟨m, prior, rfl, size, ⟨front, split_.symm⟩, ready, records⟩

/-- Read ready arrivals in the same machines as the strand descriptions.
Both the original machines and their source readings keep the strand ids. -/
theorem property_in_view {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (view : Machine SourcePt → Machine SourcePt)
    (keepsIds : ∀ m, (view m).strands.map (·.id) = m.strands.map (·.id))
    (holds : SourcePt → ArrivalAt (R.setting src) → Prop)
    (all : ∀ m prior, m :: prior <:+ ms → ∀ s f, Ready (view m) s f → R.InSource src f.point →
      holds f.point (R.reading src (view m) (prior.map view) s f)) :
    ∀ x ∈ readyArrivals (R.setting src) (R.history src) (R.symbolic src).joinOf (R.symbolic src).preds
      (R.symbolic src).opens referentBinding (fromStart (ms.map view)), R.InSource src x.1 → holds x.1 x.2 := by
  intro x hx source
  obtain ⟨i, v, s, f, at_, pair, rfl⟩ := mem_readyArrivals_of hx
  obtain ⟨m, prior, rfl, _, sub, ready, records⟩ := ready_occurrence ex view keepsIds i v s f at_ pair
  rw [records]
  exact all m prior sub s f ready source

theorem arrivals_in_view {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (view : Machine SourcePt → Machine SourcePt)
    (keepsIds : ∀ m, (view m).strands.map (·.id) = m.strands.map (·.id))
    (all : ∀ m prior, m :: prior <:+ ms → ∀ s f, Ready (view m) s f → R.InSource src f.point →
      R.StrandDescribed src (view m) (prior.map view) s f) :
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (ms.map view) := by
  refine property_in_view ex view keepsIds (fun pt a =>
    ∃ inputs, SymRun (R.setting src) (R.symbolic src) (R.derives src) (fun _ _ _ => True) (SPt.of pt) a inputs) ?_
  intro m prior sub s f ready source
  obtain ⟨inputs, walked, _⟩ := all m prior sub s f ready source
  exact ⟨inputs, (traced_run walked.traced).weaken fun _ _ _ _ => trivial⟩

/-- Where every machine of an execution is described as the source's statements
have it, each strand that executes a row of the source next is reached by a
symbolic run. -/
theorem arrivals_described {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (all : ∀ ms', ms' <:+ ms → R.DescribedAsSource src env start ms') :
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (ms.map (Machine.asStatements (R.code src))) := by
  exact arrivals_in_view ex (Machine.asStatements (R.code src)) (Machine.asStatements_ids _) fun m prior sub =>
    (all (m :: prior) sub).1

/-! ## The composition -/

/-- No strand of an execution that launches no site is about to launch one:
each runs at a point without a caller. -/
private theorem prepares_never {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : RunsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (comes : Reader.Prepares (m :: prior) s f) : StepKeepsArrival R src m prior s f := by
  obtain ⟨_, _, _, _, launch⟩ := comes
  rw [Others.ready_plain h ready] at launch
  cases launch

end DescribeProof

open DescribeProof in
/-- The pieces give what part L8 owes of the executions that take no parallel
group's permission. -/
theorem piecesDescribe (seen : EveryDescribed fun R src _ _ m prior => EdgesSeen R src m prior) : PiecesDescribe := by
  intro covered formed typed rows objects reads defined enters joins others started parts sites names launched looped inner
    R w permits src env start received h
  have formed_ := formed R src h.accepts h.reads
  have known := codeKnown covered formed started h.static
  have pieces : RaceFreeRuns (R.started src start received) env → ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
      PiecesAt R src env start m prior := fun free m prior so =>
    { others := others covered formed R w permits src env start received h free m prior so
      rows := rows covered formed typed others R w permits src env start received h free m prior so
      objects := objects covered formed typed others rows R w permits src env start received h free m prior so
      reads := reads covered formed R w permits src env start received h free m prior so
      enters := enters covered formed typed others rows reads parts R w permits src env start received h free m prior so
      joins := joins covered formed typed others rows R w permits src env start received h free m prior so
      seen := seen R w permits src env start received h free m prior so
      since := fun _ _ ready arrives _ _ moment _ valid => moment_from (h.lands free so.execution) so.execution ready arrives moment valid
      sites := ⟨sites formed parts R w permits src env start received h.toSitePremises (.inr h.unlaunched) free m prior so,
        fun _ _ ready comes => prepares_never (h.runsAt free (newest_reached so.execution)) ready comes⟩ }
  have viewed : RaceFreeRuns (R.started src start received) env →
      ∀ m prior, ViewedSoFar (R := R) src env start received m prior →
      (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
        R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f) ∧
      R.ObjectStatesHold src env start (m :: prior) := fun free m prior so => by
    have rest := inner formed parts R w permits src env start received h free m prior so
    refine ⟨fun s f ready source => ?_, rest.objects⟩
    by_cases launch : Reader.StepFrom m prior s (R.code src).launchesRun
    · exact launched names formed R w permits src env start received h free m prior so s f ready launch
    · by_cases loop : Reader.StepFrom m prior s (R.code src).loopStep
      · exact looped formed parts R w permits src env start received h free m prior so s f ready source loop
      · exact rest.strands s f ready source launch loop
  refine ⟨formed_.1, { describes := ?_, stops := ?_ }⟩
  · intro free m prior ex none_
    exact arrivals_described ex (all_viewed known (pieces free) (viewed free) prior m ex none_)
  · intro free m prior ex none_ _ s why source stuck owner
    by_cases calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src)
    · have all := all_described known (pieces free) prior m ex none_ calls
      have so : DescribedSoFar (R := R) src env start received m prior :=
        ⟨ex, none_, fun n hn => (calls n hn).orLaunch, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
      exact defined covered formed R src h.accepts h.reads h.laws h.sound
        ((pieces free m prior so).rows.stops (all _ (List.suffix_refl _)) s why source
          ((stepStrand_started (R.started src start received) env m s).symm.trans stuck) owner)
    · have members : ∃ n ∈ m :: prior, ¬ n.CallsOnly (R.code src) := by
        simpa only [Classical.not_forall, Classical.not_imp, exists_prop] using calls
      have all := all_viewed known (pieces free) (viewed free) prior m ex none_
      have so : ViewedSoFar (R := R) src env start received m prior :=
        ⟨ex, none_, members, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
      exact defined covered formed R src h.accepts h.reads h.laws h.sound
        ((inner formed parts R w permits src env start received h free m prior so).stops
          (all _ (List.suffix_refl _)) s why source
          ((stepStrand_started (R.started src start received) env m s).symm.trans stuck) owner)

end Kernel
