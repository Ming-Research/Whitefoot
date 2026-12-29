import Whitefoot.CallProof.Progress
import Whitefoot.SafetyProof.Calls
import Whitefoot.SafetyProof.States
import Whitefoot.SafetyProof.Contexts
import Whitefoot.SafetyProof.Rows
import Whitefoot.FormedRows.Arrival

/-!
# The chapters give the safety statement (part L14)

`ChaptersGiveSafety` combines the chapters for an accepted program under
the trusted base. It takes the two statements that `Launched.lean` leaves open
for executions with parallel groups (#2253, #2118). `Safety.lean` states the
guarantees at the reader.
`firstCase_realizes` gives realization for one program. The remaining
constructs are tracked at the premises and in `StopOwner.unmodeled`.
-/

namespace Kernel

open ReadyArrivalsProof

/-- The composition, for every start of the entry the trusted base makes. The
five statements it takes first are the parts' own, each stated for every
code, so for the code that carries the start (`Started`). The next two give
what chapter 7 gives only where no parallel group is launched. -/
def ChaptersGiveSafety : Prop :=
  OwnershipStepsProgress → CallStepsProgress → StepStaysCovered → ChapterTwelveRaceFree →
  TypedRowsEnd → InOrderGroupsGiveFacts → OverlappedGroupsGiveFacts →
  ∀ (R : Reader) (src : SourceProgram) (permits : HostPermits) (env : Env)
    (start : EntryStart) (base : R.TrustedBase permits src env start),
    R.Accepts src → (∃ w : Witness R, ChapterPremises w src env start base.entry.2.formed) →
    R.NeverStuckAt src env start ∧ R.FactsHoldAt src env start ∧ R.RaceFreeAt src env start

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Classify a failed attempt at one machine. In particular the join
argument concerns its current strands, even if a later step takes permission. -/
theorem prefixProgress {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {c : Started SiteCode} {prog : Prog T K} {r : Realization T SourcePt} {tc : TypeCells T}
    {env : Env} {m : Machine SourcePt} {s : StrandId} {why : String} {ty : SourceTyping}
    (accepted : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SourceFormed c.code.base.params c.code.base.source)
    (sites : SitesFormed c.code) (permitted : SitesPermitted c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (laid : CallProof.Laid prog c r) (exact_ : TypeValuesExact tc r)
    (reach : Reaches c env (Machine.start c) m)
    (plain : ∀ st ∈ m.strands, ∀ ids cells next, st.mode = .joining ids cells next → cells = [])
    (free : ¬ MemberWaits c m s) (typed : CallProof.DispatchTyped tc prog r m s)
    (stop : stepStrand c env m s = .stop (.stuck why))
    (own : stuckOwner why ≠ some .ownership) (types : stuckOwner why ≠ some .typing)
    (ops : stuckOwner why ≠ some .operations) (modeled : stuckOwner why ≠ some .unmodeled)
    (statements : why ∉ statementStops) (guards : why ∉ guardStops) : False := by
  have follow := sitesFollow_of_formed sites
  cases owner : stuckOwner why with
  | none => exact (siteCode_stops accepted sites follow texts once reach free stop).1 owner
  | some reason =>
    cases reason with
    | form => exact formStopsExcluded (b := c) formedRowsEnd env formed sites permitted m s why reach stop owner
    | ownership => exact own owner
    | typing => exact types owner
    | operations => exact ops owner
    | unmodeled => exact modeled owner
    | calls => exact laid.progressAt laid.starts_paid typed exact_ reach stop (l6Stuck_of_owner owner)
    | contexts =>
      rcases siteCode_contextStops accepted sites follow texts once reach free stop owner with stmt | guard | reduce
      · exact statements stmt
      · exact guards guard
      · exact SourceStops.noReductionStop (siteCode_rowsSettle accepted sites follow texts once)
          reach plain stop reduce

/-- No strand is stuck: each reason's part excludes it. -/
theorem stuckExcluded (owned : OwnershipStepsProgress) (progress : CallStepsProgress)
    (covered : StepStaysCovered) (typedRows : TypedRowsEnd)
    (accepts : R.Accepts src)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (supplied : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src))
    (definitions : SuppliedMeets (R.setting src) (R.history src) (R.declaration src) (R.layout src) (R.code src) env
      (R.startOf src start))
    (h : ChapterPremises w src env start received) (plain : start.CallerPlain)
    (free : RaceFreeRuns (R.started src start received) env)
    (launched : ¬ LaunchesNone (R.started src start received) env → LaunchedRunFacts w src env start received) :
    ∀ m : Machine SourcePt, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      ∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why) := by
  have inOrder : OwnershipStopsIn (R.started src start received) env NoneTaken :=
    owned (Started SiteCode) SourcePt R.BodyTy (w.realized src env start received) (codeRealizes accepts h.ownership free)
      (h.ownership.holds free) h.ownership.constants (fun m at_ => free m at_.1) (h.ownership.attempts free) (h.ownership.headers free)
      h.ownership.named h.ownership.states h.ownership.results
      (h.ownership.handles free) (h.ownership.quiet free)
      (h.ownership.walks free) (h.ownership.starts free) (h.ownership.edges free)
      h.ownership.owners (h.ownership.copies free) h.ownership.waits (h.ownership.contents free)
      (h.ownership.types free) h.ownership.literals
  have own : StopsExcluded (R.started src start received) env .ownership := by
    intro m s why reach
    rcases memberKinds m with none_ | taken
    · exact inOrder m s why reach none_
    · exact h.ownership.afterOverlap free m s why reach taken
  have ctx : StopsExcluded (R.started src start received) env .contexts :=
    contextStopsExcluded accepts h.ownership choice h.contexts plain h.rows.texts h.rows.once free launched
  -- Chapter 7 types the reads of an execution that launches no parallel group.
  -- Of the others `launched` says what follows from them.
  have typings : StopsExcluded (R.started src start received) env .typing ∧
      ValuesWellTyped (R.cells src) (R.started src start received) (R.functions src) (w.realization src) env := by
    by_cases never : LaunchesNone (R.started src start received) env
    · have reads := readsOfRuns accepts h free never
      letI := R.bodyTypes src
      exact ⟨typingStopsExcluded typedRows h.rows.typed reads,
        valuesWellTyped_of typedRows h.rows.typed reads (h.calls.realizes free) rfl⟩
    · have rest := launched never
      exact ⟨rest.typing, rest.values⟩
  intro m reach s why stuck
  cases owner : stuckOwner why with
  | none =>
    exact (siteCode_stops (c := R.started src start received) (sourceJudged accepts) h.contexts.sites (sitesFollow_of_formed h.contexts.sites)
      h.rows.texts h.rows.once reach (noMemberWaits accepts h.rows.texts choice h.contexts plain free reach s) stuck).1 owner
  | some o =>
    cases o with
    | form =>
      exact formStopsExcluded (b := R.started src start received) formedRowsEnd env
        h.rows.formed h.contexts.sites h.contexts.permitted m s why reach stuck owner
    | typing => exact typings.1 m s why reach stuck owner
    | unmodeled => exact h.rows.modeled m s why reach stuck owner
    | ownership => exact own m s why reach stuck owner
    | contexts => exact ctx m s why reach stuck owner
    | operations =>
      exact operationsExcluded covered accepts definitions h.states free m s why reach stuck owner
    | calls =>
      have noRelease : ReturnsLeaveNoReleaseWork (R.started src start received) env := fun m s reach =>
        ⟨fun e => own m s _ reach e ownership_owns.1, fun e => own m s _ reach e ownership_owns.2.1,
          fun e => own m s _ reach e ownership_owns.2.2.1⟩
      have dests : DestinationsExist (R.started src start received) env := fun m s why reach e eq =>
        own m s why reach e (by rw [eq]; exact ownership_owns.2.2.2)
      have joined : ChildrenJoinedBeforeLeave (R.started src start received) env := fun m s reach =>
        ⟨fun e => ctx m s _ reach e contexts_own.1, fun e => ctx m s _ reach e contexts_own.2⟩
      letI := R.bodyTypes src
      exact progress R.BodyTy R.Clause (Started SiteCode) SourcePt (R.cells src) (R.functions src)
        (R.started src start received) (w.realization src) env
        m s why accepts.calls (h.calls.realizes free) h.calls.structural h.calls.members
        (suppliedCodeConfined w supplied)
        typings.2
        h.calls.cells.exact
        noRelease dests joined reach stuck (l6Stuck_of_owner owner)

/-- Where every ready strand of an execution is covered, as the source's
statements read it, so is every arrival. -/
theorem arrivalsAsStatements {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (cov : ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (ms.map (Machine.asStatements (R.code src)))) :
    ∀ x ∈ arrivalsOf (R.setting src) (R.history src) (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens referentBinding (fromStart (ms.map (Machine.asStatements (R.code src)))), R.InSource src x.1 →
      ∃ st, R.stateAt src (SPt.of x.1) = some st ∧ Covers (R.setting src) st x.2 := by
  refine covered_arrivals_of (R.setting src) ?_ ?_ cov
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    rw [Machine.asStatements_ids]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
    exact strandIds_nodup (execution_reaches ex i m hi)
  · intro n hn a ha
    have first : (fromStart (ms.map (Machine.asStatements (R.code src))))[0]? =
        some ((Machine.start (R.started src start received) : Machine SourcePt).asStatements (R.code src)) := by
      show (ms.map (Machine.asStatements (R.code src))).reverse[0]? = _
      rw [← List.map_reverse, List.getElem?_map]
      show ((fromStart ms)[0]?).map _ = _
      rw [(execution_steps ex).1, Option.map_some]
    have same : (Machine.start (R.started src start received) : Machine SourcePt).asStatements (R.code src) =
        Machine.start (R.started src start received) :=
      Machine.asStatements_callsOnly (Machine.start_callsOnly (R.started src start received))
    rw [first, same] at hn
    cases hn
    exact ready_start (R.started src start received) env ha

/-- Recover the reader's guarantees through the last machine before overlap.
For facts the caller's history matters, even when several reach the same machine. -/
theorem safetyOfPrefixes
    (history : ∀ m prior, Execution (R.started src start received) env (m :: prior) → NoneTaken m →
      (∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why)) ∧
      ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
        (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
        ((m :: prior).map (Machine.asStatements (R.code src))) ∧ ¬ Race m.trace) :
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m →
      ∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why)) ∧
    R.FactsHoldAt src env start ∧
    (∀ m, Reaches (R.code src) env (R.startOf src start) m → NoneTaken m → ¬ Race m.trace) := by
  have endpoint (m : Machine SourcePt) (reach : Reaches (R.code src) env (R.startOf src start) m)
      (none_ : NoneTaken m) :
      (∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why)) ∧ ¬ Race m.trace := by
    obtain ⟨prior, ex⟩ := execution_of_reaches
      ((reaches_started (c := R.started src start received)).mpr reach)
    obtain ⟨moves, _, free⟩ := history m prior ex none_
    refine ⟨?_, free⟩
    intro s why
    have step := moves s why
    rwa [stepStrand_started] at step
  refine ⟨fun m reach order => (endpoint m reach order).1, ?_,
    fun m reach order => (endpoint m reach order).2⟩
  intro ms ex order
  have run := (executionFrom_started (c := R.started src start received) ms).mp ex
  cases ms with
  | nil => exact (run : False).elim
  | cons m prior =>
    exact arrivalsAsStatements run (history m prior run (order m List.mem_cons_self)).2.1

theorem chaptersGiveSafety : ChaptersGiveSafety := by
  intro owned progress covered races typedRows ordered overlapped R src permits env start base accepts ⟨w, h⟩
  have plain : start.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := base.entry.2.typed
    exact typed.callerPlain
  have choice : PermittedLaunches (R.started src start base.entry.2.formed) env (R.judges src) (R.views src)
      (Machine.start (R.started src start base.entry.2.formed)) := permittedLaunches_started base.choice
  have free := racesExcluded races accepts h.rows.texts choice h.contexts plain
  have launched : ¬ LaunchesNone (R.started src start base.entry.2.formed) env →
      LaunchedRunFacts w src env start base.entry.2.formed := fun some_ => by
    by_cases taken : ∃ m : Machine SourcePt, Reaches (R.started src start base.entry.2.formed) env
        (Machine.start (R.started src start base.entry.2.formed)) m ∧ MembersOverlapped m
    · exact overlapped R src permits env start base w accepts h free some_ taken
    · exact ordered R src permits env start base w accepts h free some_ fun m reach =>
        (memberKinds m).resolve_right fun over => taken ⟨m, reach, over⟩
  refine ⟨fun m reach s why => ?_, ?_, fun m reach => free m (reaches_started.mpr reach)⟩
  · have moves := stuckExcluded owned progress covered typedRows accepts choice base.supplied base.definitions h plain free launched m
      (reaches_started.mpr reach) s why
    rwa [stepStrand_started] at moves
  intro ms ex none_ x hx source
  have ex := (executionFrom_started (c := R.started src start base.entry.2.formed) ms).mp ex
  cases ms with
  | nil => exact (ex : False).elim
  | cons m prior =>
    exact arrivalsAsStatements ex (coveredInOrder covered accepts h.states free ex (none_ m List.mem_cons_self)) x hx source

end Kernel
