import Whitefoot.DescribeProof.SiteLaunch
import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.ContextParts

/-!
# The step that begins a site's members keeps its activation's arrival (part L8, #2024)

The activation that reached a site stands, after the step that begins the
members, at the statement it stood at, now its first member's (`launches`). Its
record keeps the entry store, the edges the joins took and the states it
opened (`arrival_record`), and the store is as it was at every root the state
is placed at. A member's row takes no hidden slot, and the step starts no call.
-/

namespace Kernel
namespace DescribeProof
namespace SiteSteps

open ReadyArrivalsProof SitePlaces Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Two arrivals whose records have one entry store, one opened list and one
list of edges taken read alike in the activation, whatever their frames. -/
theorem reading_kept {m m' : Machine SourcePt} {prior prior' : List (Machine SourcePt)} {s : StrandId}
    {f f' : Frame SourcePt} {r r' : ArrivalRecord SourcePt}
    (before : recordOf R src (m :: prior) s f.readAct = some r)
    (after : recordOf R src (m' :: prior') s f'.readAct = some r') (same : f.readAct = f'.readAct)
    (entry : r'.entry = r.entry) (took : r'.took = r.took) (opened : r'.opened = r.opened) :
    (R.reading src m' prior' s f').entry = (R.reading src m prior s f).entry ∧
      (R.reading src m' prior' s f').place = (R.reading src m prior s f).place ∧
      (R.reading src m' prior' s f').took = (R.reading src m prior s f).took := by
  have first : (R.recordsOf src (m :: prior)).bind (·.get (s, f.readAct)) = some r := before
  have second : (R.recordsOf src (m' :: prior')).bind (·.get (s, f'.readAct)) = some r' := after
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [first, second]
  dsimp only [Option.map_some, Option.getD_some, Option.bind_some]
  rw [entry, took, opened, same]
  exact ⟨rfl, rfl, rfl⟩

/-- The record of an activation that executes a row next has its point. -/
theorem newest_last {m : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: before)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    {r : ArrivalRecord SourcePt} (record : recordOf R src (m :: before) s f.readAct = some r) : r.last = f.point := by
  obtain ⟨made, earlier, g, ⟨sub, there, _, last⟩, point, _⟩ :=
    left_from (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m ex s f.readAct r record
  have long : ¬ earlier.length < before.length := fun lt => last m before (List.suffix_refl _) lt f rfl ready
  have whole : made :: earlier = m :: before := by
    refine sub.eq_of_length ?_
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  have there : Ready m s g := (List.cons.inj whole).1 ▸ there
  rw [ready_frame ready there]
  exact point.symm

/-- An arrival at a point of the statement the activation stood at, where no
join is, by a step from a point that opens no state, keeps what its activation's record holds. -/
theorem arrival_record {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) {arr : StepArrival SourcePt}
    (mem : arr ∈ stepArrivals m0 m) {r : ArrivalRecord SourcePt}
    (record : recordOf R src (m0 :: before) arr.strand arr.frame.readAct = some r)
    (stays : PointReading.statement arr.frame.point = PointReading.statement r.last)
    (closed : (R.symbolic src).opens (PointReading.statement r.last) = [])
    (apart : (R.symbolic src).joinOf arr.frame.point = none) :
    ∃ r', recordOf R src (m :: m0 :: before) arr.strand arr.frame.readAct = some r' ∧ r'.entry = r.entry ∧
      r'.took = r.took ∧ r'.opened = r.opened := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) before m0
  have hw' : R.recordsOf src (m0 :: before) = some w := hw
  have old : (R.recordsOf src (m0 :: before)).bind (·.get (arr.strand, arr.frame.readAct)) = some r := record
  rw [hw', Option.bind_some] at old
  have e : R.recordsOf src (m :: m0 :: before) = _ := recordsAt_cons (m := m) hw
  unfold recordOf
  rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) mem, step_get_self, old]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · have here : joinPoint r.last arr.frame.point = arr.frame.point := by
      unfold joinPoint
      exact ite_eq_left (beq_iff_eq.2 stays)
    simp only [here, apart]
  · simp only [closed, openedAfter, List.foldl_nil]

/-- An arrival by a step is one of the step's. -/
theorem step_arrival {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {a : StepArrival SourcePt}
    (mem : a ∈ arrivalsAt (fromStart (m :: m0 :: before)) ((m :: m0 :: before).length - 1)) :
    a ∈ stepArrivals m0 m := by
  have len : (fromStart (m0 :: before)).length = before.length + 1 := by simp [fromStart]
  have h0 : (fromStart (m :: m0 :: before))[before.length]? = some m0 := by
    rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
    exact fromStart_last m0 before
  have h1 : (fromStart (m :: m0 :: before))[before.length + 1]? = some m := fromStart_last m (m0 :: before)
  rw [← arrivalsAt_succ h0 h1]
  exact mem

/-- A start's arrival is at no member's point. -/
theorem start_plain {m : Machine SourcePt} (known : MemberStacks.SourceRows (R.started src start received) env)
    (ex : Execution (R.started src start received) env [m]) (none_ : NoneTaken m) {a : StepArrival SourcePt}
    (mem : a ∈ arrivalsAt (fromStart [m]) ([m].length - 1)) : a.frame.point.callAct? = none := by
  have reach := newest_reached ex
  have mem : a ∈ startArrivals m := by
    rw [← arrivalsAt_zero (fromStart_last m [])]
    exact mem
  obtain ⟨st, hst, _, rest, frames⟩ := mem_startArrivals mem
  have stack := ((MemberStacks.good known reach none_).stands st hst).stack
  rw [frames] at stack
  cases called : a.frame.point.callAct? with
  | none => rfl
  | some act =>
    obtain ⟨f, below, eq, _⟩ := (MemberStacks.parts stack).1 act called
    have start : m = Machine.start (R.started src start received) := ex
    rw [start] at hst
    obtain rfl := List.mem_singleton.mp hst
    have only := (List.cons.inj frames).2
    rw [eq] at only
    cases only

/-- `SiteStepsTake.launches`: a site's launch leaves the activation that
reached it where it was. -/
theorem launches (reads : R.Reads src) (known : MemberStacks.SourceRows (R.started src start received) env)
    (sites : SitesFormed (R.code src)) (rows : ∀ last : Machine SourcePt, RowsStayLocalIn (R.started src start received) env last)
    (formed : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (validity : ReadsTrace (R.setting src) (R.history src)) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (launch : Reader.Launches (m :: prior) s f) :
    ∃ m0 before f0, prior = m0 :: before ∧ Ready m0 s f0 ∧ f0.readAct = f.readAct ∧
      SPt.of f0.point = SPt.of f.point ∧
      ∀ inputs, R.Traced src s f0.readAct (m0 :: before) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
        Settles (R.symbolic src) (R.derives src) (SPt.of f0.point) inputs (R.reading src m0 before s f0)
            (R.reading src m prior s f) ∧
          R.ValidFrom src f0.readAct (SPt.of f0.point) (R.reading src m0 before s f0) (R.reading src m prior s f) ∧
          (R.reading src m prior s f).took = (R.reading src m0 before s f0).took ∧
          (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
            VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m prior s f) inputs) ∧
          (R.SlotsHold src f0 (R.reading src m0 before s f0) inputs →
            R.SlotsHold src f (R.reading src m prior s f) inputs) ∧
          (R.StartedHold src (m0 :: before) s f0 inputs → R.StartedHold src (m :: prior) s f inputs) := by
  obtain ⟨arr, mem, rfl, rfl, enter, member⟩ := launch
  cases prior with
  | nil =>
    rw [start_plain known ex none_ mem] at member
    cases member
  | cons m0 before =>
  have mem := step_arrival mem
  obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
  have reach0 := newest_reached earlier
  have reach := newest_reached ex
  obtain ⟨x, f0, callers, site, fn, ms, next, at_⟩ :=
    MemberStacks.launched_at known reach0 step none_ mem enter member
  obtain ⟨_, _, _, sound⟩ := sites site (List.mem_of_find?_eq_some at_.at_)
  simp only [at_.form] at sound
  obtain ⟨two, placed, _⟩ := sound
  obtain ⟨rest, first⟩ := SiteEdges.positions_cons two placed
  -- The strand stands at the first member's entry.
  have point : arr.frame.point = site.entry f0.act site.first := by
    obtain ⟨d, after⟩ := at_.after
    obtain ⟨_, y, found, _, _, _, below, frames⟩ := ready
    have points := at_.points
    rw [first] at points
    have top := after y found
    cases ms with
    | nil => simp at points
    | cons e es =>
      obtain ⟨p, args⟩ := e
      rw [frames] at top
      have top : arr.frame :: below = { point := p, act := (f0.origin ++ [d], 0), origin := f0.origin ++ [d] } ::
          (ReplayEffects.orderedFrames f0.origin (d + 1) es ++ { f0 with point := next } :: callers) := top
      have points : p :: es.map Prod.fst = site.entry f0.act site.first :: rest.map (site.entry f0.act) := points
      rw [(List.cons.inj top).1]
      exact (List.cons.inj points).1
  have act : arr.frame.readAct = f0.act := by
    show PointReading.act arr.frame.point arr.frame.act = f0.act
    rw [point]
    rfl
  have own : f0.readAct = f0.act := by
    show f0.point.callAct?.getD ((f0.point.inside.map (·.base)).getD f0.act) = f0.act
    rw [at_.plain, at_.outside]
    rfl
  have same : f0.readAct = arr.frame.readAct := own.trans act.symm
  have here := List.find?_some at_.at_
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  obtain ⟨⟨inFn, atPos⟩, _⟩ := here
  have phase := SiteCode.siteAt_run at_.at_ at_.form
  have source := SiteCode.siteAt_run_source at_.at_ at_.form
  have spt : SPt.of f0.point = SPt.of arr.frame.point := by
    have entry : SPt.of (site.entry f0.act site.first) = { fn := site.fn, pos := site.first, phase := 0 } := rfl
    have plain : SPt.of f0.point = { fn := f0.point.fn, pos := f0.point.pos, phase := f0.point.phase } := by
      simp [SPt.of, at_.plain, source]
    rw [point, entry, plain, inFn, atPos, phase]
  have reads0 : PointReading.statement f0.point = { f0.point with caller := none } := by
    simp [PointReading.statement, at_.plain, source]
  have stays : PointReading.statement arr.frame.point = PointReading.statement f0.point := by
    have made : ∀ q : SourcePt, site.fn = q.fn → site.first = q.pos → q.phase = 0 →
        ({ fn := site.fn, pos := site.first } : SourcePt) = { q with caller := none } := by
      intro ⟨_, _, _, _⟩ sameFn samePos phase
      dsimp only at sameFn samePos phase
      subst sameFn samePos phase
      rfl
    rw [point, reads0]
    exact made f0.point inFn atPos phase
  -- The statement there is a call, whose row opens no state.
  obtain ⟨g, _, _, _, fn_, made⟩ := at_.made site.first (by rw [first]; exact List.mem_cons_self)
  obtain ⟨s0, statement⟩ := SiteEdges.member_statement made rfl
  have closed : (R.symbolic src).opens (PointReading.statement f0.point) = [] := by
    rw [reads0]
    refine SiteEdges.opens_call (s := site) (f := g) (s0 := s0) reads ?_ (.inl phase) ?_
    · show (R.source src).fn? f0.point.fn = some g
      rw [← inFn]
      exact fn_
    · show SiteEdges.MemberStatement _ _ site g f0.point.pos s0
      rw [← atPos]
      exact statement
  have ready0 : Ready m0 arr.strand f0 := at_.ready
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) earlier ready0)
  have last := newest_last earlier ready0 record
  obtain ⟨r', record', entry, took, opened⟩ := arrival_record ex mem (r := r) (by rw [← same]; exact record)
    (by rw [last]; exact stays)
    (by rw [last]; exact closed) (SiteEdges.joinOf_member reads member)
  obtain ⟨entry, place, took⟩ := reading_kept record record' same entry took opened
  refine ⟨m0, before, f0, rfl, ready0, same, spt, fun inputs _ => ?_⟩
  obtain ⟨settles, _, follow⟩ := kept_reading (Z := AboveOrigin f0.origin) (c := R.symbolic src)
    (derives := R.derives src) (q := SPt.of f0.point) (a := R.reading src m0 before arr.strand f0)
    (a' := R.reading src m (m0 :: before) arr.strand arr.frame) (inputs := inputs)
    (fun state found => formed _ state found) entry place took at_.store (constants_kept reach0 reach)
    fun x p found => by
      have near := placed_local (R := R) (src := src) (stores_local rows earlier) arr.strand f0 found
      rw [own, at_.home] at near
      exact near
  -- The step puts references into bindings of the members alone.
  have valid : R.ValidFrom src f0.readAct (SPt.of f0.point) (R.reading src m0 before arr.strand f0)
      (R.reading src m (m0 :: before) arr.strand arr.frame) := by
    intro state _ x _ valid
    obtain ⟨new, trace, begun⟩ := at_.trace
    have valid : (R.setting src).refValid (R.history src m.trace) (.binding f0.readAct x.1) = true := valid
    rw [(validity m.trace _).1, trace] at valid
    show (R.setting src).refValid (R.history src m0.trace) (.binding f0.readAct x.1) = true
    rw [(validity m0.trace _).1]
    refine (valid_since new _ (fun e he q ts b kind other => ?_) valid).1
    obtain ⟨d, k, y, eq⟩ := begun e he q ts b kind
    rw [eq, own] at other
    injection other with acts _
    have len : (f0.origin ++ [d]).length = f0.act.1.length := congrArg (fun a : ActId => a.1.length) acts
    rw [at_.home, List.length_append, List.length_singleton] at len
    omega
  refine ⟨settles, valid, took, follow, fun _ => ?_, fun started => ?_⟩
  · have empty : hiddenSlots (R.params src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) arr.frame.point arr.frame.act) arr.frame.point arr.frame.readAct = [] := by
      refine no_slots (.inl (by rw [point]; exact Nat.zero_lt_succ 3)) ?_
      rw [act]
      exact FirstReads.member_begins (c := R.code src) (fun g hg => FirstReads.reads_unhashed reads hg)
        (by rw [point]; rfl) (by rw [point]; rfl) _ _ _
    intro st _ v _ _
    rw [empty]
    rfl
  · have started : ∀ n later g args acts info, R.StartRow src (m0 :: before) arr.strand arr.frame.readAct n later g
        args acts info → Reader.InReach (m0 :: before) arr.strand arr.frame.readAct later (SPt.of g.point) →
        R.ArgumentsKept src (SPt.of arr.frame.point) inputs info args := by
      rw [← same, ← spt]
      exact started
    intro n later g' args acts info row within
    refine started n later g' args acts info ?_ (inReach_within within (List.suffix_cons _ _))
    obtain ⟨⟨n', sub, changed⟩, there, mine, ran, given⟩ := row
    refine ⟨⟨n', ?_, changed⟩, there, mine, ran, given⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · exfalso
      obtain ⟨_, back⟩ := List.cons.inj eq
      obtain ⟨atM0, _⟩ := List.cons.inj back
      subst atM0
      obtain rfl := ready_frame ready0 there
      obtain ⟨z, store, events, entry', dest, next', rel, running, ran⟩ := ran
      obtain rfl : x = z := Option.some.inj (at_.running.symm.trans running)
      cases at_.row.symm.trans ran
    · exact shorter

end SiteSteps
end DescribeProof
end Kernel
