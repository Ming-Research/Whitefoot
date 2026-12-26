import Whitefoot.DescribeStatements
import Whitefoot.ReadyArrivalsProof
import Whitefoot.FactsStep
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The pieces give that symbolic execution describes real execution (part L8)

`piecesDescribe` proves `PiecesDescribe`, by induction on an execution's
machines. At the newest machine a strand that executes a row next either has
the record it had, and `OthersKeep.others` carries its run; or began an overlap
site's members, and `SiteStepsTake.launches` carries the run of the activation
that reached the site; or arrived in the last step. Then its arrival is reached
from an entry, a row's point, a call's continuation or a member's return
(`RowsTake`, `EntersAndReturns`, `SiteStepsTake.returns`), and the transfers on
that way (`StepWay`) are a run, one after another (`way_traced`): each asks
beside its acts only what `JoinsTake` and `ReadsThere` say of it. The run ends
at the machine's arrival by `SymRun.others`, the edges the joins took being
the record's (`JoinsTake.took`).
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env}

/-! ## Runs that read the execution are runs -/

theorem return_run {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] {c : C}
    {derives : State σ → Obligation → Bool} {p q : P} {a b : ArrivalAt σ} {before after : SValuation → Prop}
    {ended : σ.History} (run : SymRun σ c derives p a before) (back : SymReturn c derives p a before ended q b after) :
    SymRun σ c derives q b after := by
  cases back with
  | mk _ _ pre post info st _ a1 a2 _ _ args _ params result into at_ acts returned entry posts invs rest =>
    exact .continuation q p pre post info st a a1 a2 b before args after params result into at_ run acts returned
      entry posts invs rest

theorem traced_run {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (h : R.Traced src s act ms p a inputs) :
    R.Run src p a inputs := by
  induction h with
  | entry ms p sig a into arrival _ => exact .entry p sig a into arrival
  | along ms p q a b before after _ _ run _ => exact run
  | returned ms p q a b before after ended _ back _ ih => exact return_run ih back
  | later m ms p a inputs _ ih => exact ih
  | settles m prior f a inputs _ _ _ keeps took ih =>
    exact .others _ a _ inputs ih keeps.1 keeps.2.1 took keeps.2.2

/-- A run that reads an execution reads every longer one. -/
theorem traced_later {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} {ms : List (Machine SourcePt)} (h : R.Traced src s act ms p a inputs) :
    ∀ more : List (Machine SourcePt), R.Traced src s act (more ++ ms) p a inputs
  | [] => h
  | m :: more => .later m (more ++ ms) p a inputs (traced_later h more)

/-! ## The way to an arrival is a run -/

/-- A transfer on the way to an arrival is one of a run: what a run asks of a
header and of an invariant statement is what the pieces say of the way. -/
theorem step_run {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (way : R.OnTheWay src m prior s f p a before q b after) : R.Run src q b after := by
  have run := traced_run way.1
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken => exact .step p q acts st a b before after into at_ run taken
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    exact .join q j fork inputs i p acts st a a' before out into input at_ run taken
  | headerEnter _ _ acts h st _ _ _ out into at_ taken =>
    obtain ⟨binder, summaries, apart⟩ := joins.enters s f ready arrives q p acts h st a b before out into at_ taken way
    obtain ⟨available, endpoints, clauses, sources⟩ :=
      reads.enters s f ready arrives q p acts h st a b before out into at_ taken way
    exact .headerEnter q p acts h st a b before out into at_ run taken binder summaries apart available endpoints
      clauses sources
  | headerNext _ _ e acts eacts h st est _ _ _ out into next entering at_ taken =>
    obtain ⟨previous, earlier, before_, kept, binder, counts, took, summaries⟩ :=
      joins.goesOn s f ready arrives q p e acts eacts h st est a b before out into next entering at_ taken way
    obtain ⟨available, held, sources⟩ :=
      reads.goesOn s f ready arrives q p e acts eacts h st est a b before out into next entering at_ taken way
    exact .headerNext q p e acts eacts h st est previous a b earlier before out into next entering at_ before_ run
      taken kept binder counts took available summaries held sources
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    obtain ⟨available, held⟩ :=
      reads.invariants s f ready arrives q p acts inv site st a b before out into at_ taken way
    exact .invariant q p acts inv site st a b before out into at_ run taken
      (joins.apart q p acts inv site st into at_) available held

/-- The transfers on the way to an arrival are a run, one after another. -/
theorem way_traced {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p r : SPt} {a last : ArrivalAt (R.setting src)}
    {before to_ : SValuation → Prop} {t : Array Event} {ends : List Root}
    (moment : R.Moment src m prior s f t ends)
    (way : R.WayIn src f.readAct t ends p a before r last to_) :
    r = SPt.of f.point → R.Traced src s f.readAct (m :: prior) p a before →
      Settles (R.symbolic src) (R.derives src) r to_ last (R.reading src m prior s f) →
      R.Traced src s f.readAct (m :: prior) r last to_ := by
  induction way with
  | nil p a inputs => intro _ traced _; exact traced
  | cons p q r a b last before here to_ step valid rest ih =>
    intro point traced settles
    subst point
    have run := step_run reads joins ready arrives step ⟨traced, t, ends, moment, valid, last, to_, rest, settles⟩
    exact ih rfl (.along _ p q a b before here traced step run) settles

/-- The transfers a step passes are transfers. -/
theorem way_of_step {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (h : R.StepWay src passes p a before q b after) :
    SymChain (R.symbolic src) (R.derives src) passes p a before q b after := by
  induction h with
  | here p a inputs => exact .nil p a inputs
  | last p q a b before after step valid => exact .cons p q q a b b before after after step valid (.nil q b after)
  | more p q r a b d before here after step valid _ _ ih => exact .cons p q r a b d before here after step valid ih

theorem stepWay_mono {ok ok' : SPt → ArrivalAt (R.setting src) → Prop} (weaker : ∀ p a, ok p a → ok' p a) {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop} (way : R.StepWay src ok p a before q b after) :
    R.StepWay src ok' p a before q b after := by
  induction way with
  | here p a inputs tagged => exact .here p a inputs tagged
  | last p q a b before after step valid => exact .last p q a b before after step (weaker q b valid)
  | more p q r a b d before here after step valid between _ ih =>
    exact .more p q r a b d before here after step (weaker q b valid) between ih

/-- An arrival reached from a run where the activation stood before the step
is a run's, whose versions follow the store and whose hidden slots hold what it
names. -/
theorem reached_traced {m : Machine SourcePt} {prior : List (Machine SourcePt)} (reads : ReadsThere R src m prior)
    (joins : JoinsTake R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {start : SPt} (from_ : R.StartsFrom src prior s f start)
    (h : R.ReachedFrom src m prior s f start) :
    ∃ inputs, R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      R.SlotsHold src f (R.reading src m prior s f) inputs := by
  obtain ⟨a0, from0, last, to_, traced, before, ⟨t, ends, moment, way⟩, settles, follow, slots⟩ := h
  have took := joins.took s f ready arrives start from_ a0 from0 last to_ traced before
    (stepWay_mono (fun _ _ _ => trivial) way) settles
  exact ⟨to_, .settles m prior f last to_
    (way_traced reads joins ready arrives moment (way_of_step way) rfl traced settles) ready rfl settles took, follow,
    slots⟩

/-! ## The newest machine -/

/-- What the pieces say of one machine of an execution. -/
structure PiecesAt (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  others : OthersKeep R src env m prior
  rows : RowsTake R src env m prior
  objects : R.ObjectStatesHold src env (m :: prior)
  reads : ReadsThere R src m prior
  enters : EntersAndReturns R src env m prior
  joins : JoinsTake R src m prior
  sites : SiteStepsTake R src env m prior

/-- An arrival is a site's launch or an arrival of its activation. -/
theorem launches_or_arrives {ms : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {a : StepArrival SourcePt} (mem : a ∈ arrivalsAt (fromStart ms) (ms.length - 1))
    (here : a.strand = s ∧ a.frame = f) : Reader.Launches ms s f ∨ Reader.Arrives ms s f := by
  by_cases launch : a.how = .enter ∧ f.point.caller.isSome = true
  · exact .inl ⟨a, mem, here.1, here.2, launch⟩
  · exact .inr ⟨a, mem, here.1, here.2, launch⟩

/-- A strand that executes a row next at the newest machine has the record it
had before the last step, or began a site's members, or arrived. -/
theorem same_or_arrives {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    (∃ m0 before, prior = m0 :: before ∧ Ready m0 s f ∧ m.strand? s = m0.strand? s) ∨
      Reader.Launches (m :: prior) s f ∨ Reader.Arrives (m :: prior) s f := by
  cases prior with
  | nil =>
    refine .inr ?_
    have start : m = Machine.start (R.code src) := ex
    obtain ⟨_, st, hs, _, _, _, rest, hf⟩ := ready
    obtain ⟨a, ha, here⟩ := startArrivals_of hs hf
    have zero : (fromStart [m])[0]? = some m := by simp [fromStart]
    refine launches_or_arrives (a := a) ?_ here
    show a ∈ arrivalsAt (fromStart [m]) 0
    rw [arrivalsAt_zero zero]
    exact ha
  | cons m0 before =>
    have ex' : (∃ from_, stepAt (R.code src) env m0 from_ = some m) ∧ Execution (R.code src) env (m0 :: before) := ex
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

/-- The newest machine is described where every one before it is. -/
theorem newest_described {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env m prior) (pieces : PiecesAt R src env m prior) :
    R.Described src env (m :: prior) := by
  refine ⟨fun s f ready => ?_, pieces.objects⟩
  rcases same_or_arrives so.execution ready with ⟨m0, before, eq, ready0, same⟩ | launch | arrives
  · have described : R.Described src env (m0 :: before) := so.before _ (by rw [eq]; exact List.suffix_refl _)
    obtain ⟨inputs, traced, follow, slots⟩ := described.1 s f ready0
    obtain ⟨settles, took, keeps, held⟩ := pieces.others.others m0 before eq s f ready same inputs traced
    refine ⟨inputs, .settles m prior f _ inputs ?_ ready rfl settles took, keeps follow, held slots⟩
    rw [eq]
    exact .later m (m0 :: before) _ _ inputs traced
  · obtain ⟨m0, before, f0, eq, ready0, act, point, keeps⟩ := pieces.sites.launches s f ready launch
    have described : R.Described src env (m0 :: before) := so.before _ (by rw [eq]; exact List.suffix_refl _)
    obtain ⟨inputs, traced, follow, slots⟩ := described.1 s f0 ready0
    obtain ⟨settles, took, follows, held⟩ := keeps inputs traced
    rw [act, point] at traced
    rw [point] at settles
    have followed := follows follow
    rw [point] at followed
    refine ⟨inputs, .settles m prior f _ inputs ?_ ready rfl settles took, followed, held slots⟩
    rw [eq]
    exact .later m (m0 :: before) _ _ inputs traced
  · cases point : R.lastPoint src prior s f with
    | none =>
      obtain ⟨start, sig, into, reached⟩ := pieces.enters.enters s f ready arrives point
      have from_ : R.StartsFrom src prior s f start := by
        unfold Reader.StartsFrom
        rw [point]
        exact ⟨sig, into⟩
      exact reached_traced pieces.reads pieces.joins ready arrives from_ reached
    | some p =>
      by_cases call : PassesCall (R.symbolic src) (SPt.of p)
      · obtain ⟨start, before, info, after, into, reached⟩ := pieces.enters.returns s f ready arrives p point call
        have from_ : R.StartsFrom src prior s f start := by
          unfold Reader.StartsFrom
          rw [point]
          exact .inr ⟨before, info, after, into⟩
        exact reached_traced pieces.reads pieces.joins ready arrives from_ reached
      · have from_ : R.StartsFrom src prior s f (SPt.of p) := by
          unfold Reader.StartsFrom
          rw [point]
          exact .inl rfl
        cases site : p.returnsMember with
        | true =>
          exact reached_traced pieces.reads pieces.joins ready arrives from_
            (pieces.sites.returns s f ready arrives p point site)
        | false =>
          exact reached_traced pieces.reads pieces.joins ready arrives from_
            (pieces.rows.arrives s f ready arrives p point site call)

/-! ## Every machine -/

/-- An execution up to a machine took no group's permission where it took none
up to a later one. -/
theorem noneTaken_before {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: m0 :: before)) (none_ : NoneTaken m) : NoneTaken m0 := by
  have ex' : (∃ from_, stepAt (R.code src) env m0 from_ = some m) ∧ Execution (R.code src) env (m0 :: before) := ex
  obtain ⟨⟨from_, step⟩, earlier⟩ := ex'
  have reach := execution_reaches earlier _ _ (fromStart_last m0 before)
  have grow := members_of_reaches reach ((Reaches.refl m0).tail step)
  exact fun x hx => none_ x (grow hx)

/-- Every machine of an execution that takes no group's permission is
described, by induction on the execution. -/
theorem all_described
    (pieces : ∀ m prior, DescribedSoFar (R := R) src env m prior → PiecesAt R src env m prior) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), Execution (R.code src) env (m :: prior) →
      NoneTaken m → R.DescribedBefore src env (m :: prior)
  | [], m, ex, none_ => by
    have before : R.DescribedBefore src env [] := by
      intro ms suffix_
      rw [List.suffix_nil.mp suffix_]
      exact True.intro
    have so : DescribedSoFar (R := R) src env m [] := ⟨ex, none_, before⟩
    intro ms suffix_
    rcases List.suffix_cons_iff.mp suffix_ with rfl | shorter
    · exact newest_described so (pieces m [] so)
    · exact before ms shorter
  | m0 :: rest, m, ex, none_ => by
    have ex' : (∃ from_, stepAt (R.code src) env m0 from_ = some m) ∧ Execution (R.code src) env (m0 :: rest) := ex
    have before := all_described pieces rest m0 ex'.2 (noneTaken_before ex none_)
    have so : DescribedSoFar (R := R) src env m (m0 :: rest) := ⟨ex, none_, before⟩
    intro ms suffix_
    rcases List.suffix_cons_iff.mp suffix_ with rfl | shorter
    · exact newest_described so (pieces m (m0 :: rest) so)
    · exact before ms shorter

/-! ## The records of the execution's beginning -/

section Records

variable {P : Type} [BEq P] [PointReading P] {joinOf : P → Option String} {preds : P → List P} {opens : P → List (String × String)}

theorem recordsAfter_append : ∀ (rest more : List (Machine P)) (w : ArrivalState P) (m : Machine P) (i : Nat),
    i < rest.length →
      (recordsAfter joinOf preds opens w m (rest ++ more))[i]? = (recordsAfter joinOf preds opens w m rest)[i]?
  | [], _, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, _, _, 0, _ => rfl
  | m' :: rest, more, w, m, i + 1, h => by
    simp only [List.cons_append, recordsAfter, List.getElem?_cons_succ]
    exact recordsAfter_append rest more _ m' i (Nat.lt_of_succ_lt_succ h)

/-- The records of an execution up to a machine are those of its beginning. -/
theorem arrivalRecords_append (l more : List (Machine P)) (i : Nat) (h : i < l.length) :
    (arrivalRecords joinOf preds opens (l ++ more))[i]? = (arrivalRecords joinOf preds opens l)[i]? := by
  cases l with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons m rest =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, arrivalRecords, List.getElem?_cons_succ]
      exact recordsAfter_append rest more _ m i (Nat.lt_of_succ_lt_succ h)

omit [BEq P] [PointReading P] in
/-- The machine at an index from the start, with those before it. -/
theorem machine_at : ∀ (ms : List (Machine P)) (i : Nat) (n : Machine P), (fromStart ms)[i]? = some n →
    ∃ more before, ms = more ++ n :: before ∧ before.length = i
  | [], i, n, h => by simp [fromStart] at h
  | m :: rest, i, n, h => by
    have e : fromStart (m :: rest) = fromStart rest ++ [m] := by simp [fromStart]
    have len : (fromStart rest).length = rest.length := by simp [fromStart]
    rw [e, snoc_get, len] at h
    by_cases lt : i < rest.length
    · rw [ite_eq_left lt] at h
      obtain ⟨more, before, eq, size⟩ := machine_at rest i n h
      exact ⟨m :: more, before, by rw [eq]; rfl, size⟩
    · rw [ite_eq_right lt] at h
      by_cases last : i = rest.length
      · rw [ite_eq_left last] at h
        cases h
        exact ⟨[], rest, rfl, last.symm⟩
      · rw [ite_eq_right last] at h
        cases h

end Records

/-- Where every machine of an execution is described, each of its ready
strands is reached by a symbolic run. -/
theorem arrivals_described {ms : List (Machine SourcePt)} (ex : Execution (R.code src) env ms)
    (all : R.DescribedBefore src env ms) :
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of ms := by
  intro x hx
  obtain ⟨i, m, s, f, at_, ready, rfl⟩ := mem_readyArrivals_of hx
  have ready : Ready m s f := (readyOf_iff (strandIds_nodup (execution_reaches ex _ _ at_))).mp ready
  obtain ⟨more, before, eq, size⟩ := machine_at ms i m at_
  have described : R.Described src env (m :: before) := all _ ⟨more, eq.symm⟩
  obtain ⟨inputs, traced, _⟩ := described.1 s f ready
  have whole : fromStart ms = fromStart (m :: before) ++ fromStart more := by simp [fromStart, eq]
  have records : (arrivalRecords (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens (fromStart ms))[i]? =
      R.recordsOf src (m :: before) := by
    have lt : i < (fromStart (m :: before)).length := by simp [fromStart, size]
    rw [whole, arrivalRecords_append _ _ i lt]
    show _ = (arrivalRecords _ _ _ (fromStart (m :: before)))[before.length]?
    rw [size]
  refine ⟨inputs, ?_⟩
  rw [records]
  exact traced_run traced

/-! ## The composition -/

end DescribeProof

open DescribeProof in
/-- The pieces give what part L8 owes of the executions that take no parallel
group's permission. -/
theorem piecesDescribe : PiecesDescribe := by
  intro covered formed rows objects reads defined enters joins others sites R w permits src env h
  have formed_ := formed R src h.accepts h.reads
  have pieces : RaceFreeRuns (R.code src) env → ∀ m prior, DescribedSoFar (R := R) src env m prior →
      PiecesAt R src env m prior := fun free m prior so =>
    { others := others covered formed R w permits src env h free m prior so
      rows := rows covered formed others R w permits src env h free m prior so
      objects := objects covered formed others rows R w permits src env h free m prior so
      reads := reads covered formed R w permits src env h free m prior so
      enters := enters covered formed others rows reads R w permits src env h free m prior so
      joins := joins covered formed others rows R w permits src env h free m prior so
      sites := sites formed R w permits src env h free m prior so }
  refine ⟨formed_.1, { describes := ?_, stops := ?_ }⟩
  · intro free m prior ex none_
    exact arrivals_described ex (all_described (pieces free) prior m ex none_)
  · intro free m prior ex none_ _ s why stuck owner
    have all := all_described (pieces free) prior m ex none_
    have so : DescribedSoFar (R := R) src env m prior :=
      ⟨ex, none_, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
    exact defined covered formed R src h.accepts h.reads h.laws h.sound
      ((pieces free m prior so).rows.stops (all _ (List.suffix_refl _)) s why stuck owner)

end Kernel
