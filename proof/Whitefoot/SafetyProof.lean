import Whitefoot.SafetyPremises
import Whitefoot.SafetyMachine
import Whitefoot.TypingProof
import Whitefoot.OwnProofs.CountedRuns
import Whitefoot.OwnProofs.ReadsTyped
import Whitefoot.StateProof.Described
import Whitefoot.ReadyArrivalsProof
import Whitefoot.SourceRowsProof
import Whitefoot.SourceLaunches
import Whitefoot.LaunchPlacesProof
import Whitefoot.ViewsProof.Realized
import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.ConcurrencyProof.StatementStops

/-!
# The chapters give the safety statement (part L14)

`ChaptersGiveSafety` composes the chapters: for every reader, every program
it accepts and every environment the trusted base allows, if some witness
meets the chapters' premises, then no execution of the program from an entry
that takes nothing is stuck, every recorded fact holds in those that overlap
no members, and none has a race.

It is the composition and not the safety statement, which is `NeverStuck`,
`FactsHold` and `RaceFree` at the reader that reads every view from the
records (#762). Three things stand between them.

1. That the construct table's rows meet `RealizesProgram` is proved of one
   program (`firstCase_realizes`) and not of every program (#1225). The
   relation itself admits no overlapped run (#1890), no self-tail transfer
   (#1889), and no closing of a shared handle and no creation of a frozen
   object or a one-word cell (#1899). The witness takes only a program within
   the limit of `ViewPremises` (#2018, #2047).
2. The rows give no step for the forms `StopOwner.unmodeled` lists, with the
   item that owes each. One of them stands at every call of a
   function whose definition the build supplies: the rows enter the definition
   and `LinkedCode` runs it, but `Reader.code` links none
   (`whyUnlinked`, #1872), so the trusted base's conditions on those
   definitions speak of no step of a program yet.
3. The statements of the chapters start an execution at `Machine.start`, so an
   entry with parameters, which `startWith` begins, is outside the
   composition (#1824).

`research/investigations/spec-redesign/S5-PREMISES.md` lists what gives each
premise of `ChapterPremises`, and the item that owes it;
`S5-PREMISES/1882.md`, `S5-PREMISES/1923.md` and `S5-PREMISES/2067.md` beside
it do so for chapter 12, and `S5-PREMISES/1915.md` has the rows that parallel
groups concern; each holds where it differs from the list.
-/

namespace Kernel

open ReadyArrivalsProof

/-- The composition, for an entry that takes nothing. The seven statements
it takes first are the parts' own, each stated for every code. -/
def ChaptersGiveSafety : Prop :=
  OwnershipStepsProgress → CallStepsProgress → StepStaysCovered → ChapterTwelveRaceFree →
  EventReadsTyped → TypedRowsEnd → FormedRowsEnd →
  ∀ (R : Reader) (src : SourceProgram) (permits : HostPermits) (env : Env),
    R.Accepts src → R.TrustedBase permits src env {} →
    (∃ w : Witness R, ChapterPremises w src env) →
    R.NeverStuckAt src env {} ∧ R.FactsHoldAt src env {} ∧ R.RaceFreeAt src env {}

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}

/-- Every machine one step from one whose trace has no race is faithful to
the views read at its launches. -/
theorem ContextPremises.faithful (h : ContextPremises w src env) :
    AfterRaceFree (R.code src) env fun m =>
      StepsFaithful (R.code src) env (R.judges src) (viewsAt (R.code src) (R.views src) m)
        (denotesAt (R.code src) env (launchDenotes (w.launchReading src)) m) m :=
  .of_parts h.covered (launchWordsApart (r := w.launchReading src) h.own7 h.facts h.apart h.spared)
    (siteCode_launchesFit h.sites h.views (launchDenotes (w.launchReading src))) h.waits
    h.places h.counted (firstFramesMakeNoTail _ _ _) (siteCode_copiesUnnamed h.names h.places)

/-- No execution has a race, by induction on its steps: the start's trace is
empty, and a step from a machine with no race is faithful, so chapter 12's
statement gives the next machine none. -/
theorem racesExcluded (races : ChapterTwelveRaceFree)
    (choice : PermittedLaunches (R.code src) env (R.judges src) (R.views src) (Machine.start (R.code src)))
    (h : ContextPremises w src env) : RaceFreeRuns (R.code src) env := by
  have separate : LaunchesSeparate (R.code src) env (R.judges src) (R.views src)
      (launchDenotes (w.launchReading src)) :=
    launchesSeparate (r := w.launchReading src) h.own7 h.facts h.apart
  have along : ∀ m n : Machine SourcePt, Reaches (R.code src) env m n →
      Reaches (R.code src) env (Machine.start (R.code src)) m → ¬ Race m.trace → ¬ Race n.trace := by
    intro m n reach
    induction reach with
    | refl m => intro _ free; exact free
    | step m m' n s hs _ ih =>
      intro start free
      have next := start.tail hs
      exact ih next (races SiteCode SourcePt R.OverlapPlace (R.code src) env (R.judges src)
        (viewsAt (R.code src) (R.views src) m')
        (denotesAt (R.code src) env (launchDenotes (w.launchReading src)) m') m'
        (separate m m' s start free hs) (LaunchViews.permittedChoice_viewsAt choice next)
        (siteCode_startArgsAreValues _) next (h.faithful m m' s start free hs))
  intro m reach
  refine along _ m reach (.refl _) ?_
  intro race
  have race : Kernel.races (#[] : Array Event) = true := race
  have none : Kernel.races (#[] : Array Event) = false := by decide
  rw [none] at race
  cases race

/-- In an execution that overlaps no members every ready strand is covered, by
part L8's statements. -/
theorem coveredInOrder (covered : StepStaysCovered) (accepts : R.Accepts src) (h : StatePremises (R := R) src env)
    (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: prior)) (none_ : NoneTaken m) :
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      ((m :: prior).map (Machine.asStatements (R.code src))) :=
  describedRunsCovered (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
    (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
    covered h.laws h.sound accepts.headers (codeFormed_of h.ordered accepts.complete.2.2.2) _
    (h.inOrder.describes free m prior ex none_)

/-- No strand is stuck for a reason of an operation's, a subscript's or a
run's: in an execution that overlaps no members by the states that cover it,
in any other by the premise about the members' obligations. -/
theorem operationsExcluded (covered : StepStaysCovered) (accepts : R.Accepts src)
    (h : StatePremises (R := R) src env) (free : RaceFreeRuns (R.code src) env) :
    StopsExcluded (R.code src) env .operations := by
  intro m s why reach stuck
  obtain ⟨prior, ex⟩ := execution_of_reaches reach
  rcases memberKinds m with kind | kind
  · exact h.inOrder.stops free m prior ex kind (coveredInOrder covered accepts h free ex kind) s why stuck
  · exact h.overlapped free m prior ex kind s why stuck

/-- The trusted base's condition on the supplied definitions, stated over the
reader's layout, is chapter 9's over the witness's realization, which takes
its points from that layout. -/
theorem suppliedCodeConfined (w : Witness R)
    (h : SuppliedConfined (R.code src) (R.functions src) (R.layout src)) :
    SuppliedCodeConfined (R.code src) (R.functions src) (w.realization src) := h

/-- The code realizes chapter 7's bodies: the conjuncts other chapters judge,
from the two views' agreement. -/
theorem codeRealizes (accepts : R.Accepts src) (h : OwnershipPremises w src env)
    (free : RaceFreeRuns (R.code src) env) :
    RealizesProgram (R.code src) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal :=
  letI := R.bodyTypes src
  viewsRealize SiteCode SourcePt R.BodyTy R.Clause (R.code src) env (R.cells src) (R.answers src) (R.bodies src)
    (R.functions src) (R.nodeStates src) w.views w.nodeOf w.ownVal accepts.ownership accepts.calls h.views
    (h.realizes free)

/-- No member's next step waits, since the choice overlaps only what the
judgment permits (`membersNeverWait`). -/
theorem noMemberWaits
    (choice : PermittedLaunches (R.code src) env (R.judges src) (R.views src) (Machine.start (R.code src)))
    (h : ContextPremises w src env) (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt}
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (s : StrandId) :
    ¬ MemberWaits (R.code src) m s := by
  rcases reach.last with rfl | ⟨u, taken, before, step⟩
  · rintro ⟨_, st, _, _, _, _, _, found, member, _⟩
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    cases member
  · have faithful := h.faithful u m taken before (free u before) step
    exact membersNeverWait SiteCode SourcePt R.OverlapPlace (R.code src) env (R.judges src)
      (viewsAt (R.code src) (R.views src) m)
      (denotesAt (R.code src) env (launchDenotes (w.launchReading src)) m) m
      (LaunchViews.permittedChoice_viewsAt choice reach) reach faithful.sites faithful.stayLocal s

/-- Chapter 12's judgments reject nothing of the source the code is of. -/
theorem sourceJudged (accepts : R.Accepts src) :
    sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [] := accepts.contexts

/-- SHARE-2: each atomic statement of an accepted source begins outside every
other, on an object with a handle that has not ended. -/
theorem statementsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env)
    (h : ContextPremises w src env) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source) :
    StatementsAreDefined (P := SourcePt) (R.code src) env := fun free _ _ _ reach stuck =>
  StatementStops.statementStops_never (R := w.realized src env)
    (siteCode_rowsSettle (c := R.code src) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts)
    (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
    (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals reach stuck

/-- SHARE-2 and SHARE-3: each guard of an accepted source only reads, and
reads one-word cells only before the statement's point. -/
theorem guardsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env)
    (h : ContextPremises w src env) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source) :
    GuardsAreDefined (P := SourcePt) (R.code src) env := fun free _ _ _ reach stuck =>
  StatementStops.guardStops_never (R := w.realized src env)
    (siteCode_rowsSettle (c := R.code src) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts)
    (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
    (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals (own.headers free)
    own.transfers own.named
    (SiteCode.rowAt_guardReads (c := R.code src) (sourceJudged accepts) texts) reach stuck

/-- No strand is stuck for a reason of chapter 12's: at a join or for what the
code is, for what acceptance judges (`siteCode_contextStops`), and where an
atomic statement begins or at its guard, for that and what the bodies and
their states say. No member waits, by the choice. -/
theorem contextStopsExcluded (accepts : R.Accepts src) (own : OwnershipPremises w src env)
    (choice : PermittedLaunches (R.code src) env (R.judges src) (R.views src) (Machine.start (R.code src)))
    (h : ContextPremises w src env)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (free : RaceFreeRuns (R.code src) env) : StopsExcluded (R.code src) env .contexts := by
  intro m s why reach stuck owner
  rcases siteCode_contextStops (c := R.code src) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts reach
      (noMemberWaits choice h free reach s) stuck owner with statement | guard
  · exact statementsDefined accepts own h texts free m s why reach stuck statement
  · exact guardsDefined accepts own h texts free m s why reach stuck guard

/-- Each read of the code gives a value of its place's kind: the ownership
premises give what chapter 7's statement of one event's reads asks. -/
theorem readsOfRuns (eventReads : EventReadsTyped) (accepts : R.Accepts src) (h : ChapterPremises w src env)
    (free : RaceFreeRuns (R.code src) env) :
    ReadsTyped (R.code src) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.types.runs :=
  readsTyped_of (R := w.realized src env) eventReads partBoundariesHold
    (fun m reach => (reached_of_realizes (R := w.realized src env)
      (codeRealizes accepts h.ownership free) (h.ownership.holds free) h.ownership.constants
      (h.ownership.handles free) (h.ownership.quiet free) (h.ownership.walks free) (h.ownership.starts free)
      h.ownership.waits (h.ownership.contents free) (h.ownership.types free) h.ownership.literals m reach).1)
    (h.ownership.attempts free) (h.ownership.headers free) h.ownership.transfers h.ownership.named
    (h.rows.references free)

/-- No strand is stuck: each reason's part excludes it. -/
theorem stuckExcluded (owned : OwnershipStepsProgress) (progress : CallStepsProgress)
    (covered : StepStaysCovered) (eventReads : EventReadsTyped) (typedRows : TypedRowsEnd)
    (formedRows : FormedRowsEnd) (accepts : R.Accepts src)
    (choice : PermittedLaunches (R.code src) env (R.judges src) (R.views src) (Machine.start (R.code src)))
    (supplied : SuppliedConfined (R.code src) (R.functions src) (R.layout src))
    (h : ChapterPremises w src env) (free : RaceFreeRuns (R.code src) env) :
    ∀ m : Machine SourcePt, Reaches (R.code src) env (Machine.start (R.code src)) m →
      ∀ s why, stepStrand (R.code src) env m s ≠ .stop (.stuck why) := by
  have own : StopsExcluded (R.code src) env .ownership :=
    owned SiteCode SourcePt R.BodyTy (w.realized src env) (codeRealizes accepts h.ownership free)
      (h.ownership.holds free) h.ownership.constants free (h.ownership.attempts free) (h.ownership.headers free)
      h.ownership.transfers h.ownership.named h.ownership.states h.ownership.results
      (h.ownership.handles free) (h.ownership.quiet free)
      (h.ownership.walks free) (h.ownership.starts free) (h.ownership.edges free)
      h.ownership.owners (h.ownership.copies free) h.ownership.waits (h.ownership.contents free)
      (h.ownership.types free) h.ownership.literals
  have ctx : StopsExcluded (R.code src) env .contexts :=
    contextStopsExcluded accepts h.ownership choice h.contexts h.rows.texts free
  have reads := readsOfRuns eventReads accepts h free
  intro m reach s why stuck
  cases owner : stuckOwner why with
  | none =>
    exact (siteCode_stops (c := R.code src) (sourceJudged accepts) h.contexts.sites
      (sitesFollow_of_formed h.contexts.sites) h.rows.texts reach
      (noMemberWaits choice h.contexts free reach s) stuck).1 owner
  | some o =>
    cases o with
    | form => exact formStopsExcluded formedRows env h.rows.formed m s why reach stuck owner
    | typing => exact typingStopsExcluded typedRows h.rows.typed reads m s why reach stuck owner
    | unmodeled => exact h.rows.modeled m s why reach stuck owner
    | ownership => exact own m s why reach stuck owner
    | contexts => exact ctx m s why reach stuck owner
    | operations =>
      exact operationsExcluded covered accepts h.states free m s why reach stuck owner
    | calls =>
      have noRelease : ReturnsLeaveNoReleaseWork (R.code src) env := fun m s reach =>
        ⟨fun e => own m s _ reach e ownership_owns.1, fun e => own m s _ reach e ownership_owns.2.1,
          fun e => own m s _ reach e ownership_owns.2.2.1⟩
      have dests : DestinationsExist (R.code src) env := fun m s why reach e eq =>
        own m s why reach e (by rw [eq]; exact ownership_owns.2.2.2)
      have joined : ChildrenJoinedBeforeLeave (R.code src) env := fun m s reach =>
        ⟨fun e => ctx m s _ reach e contexts_own.1, fun e => ctx m s _ reach e contexts_own.2⟩
      letI := R.bodyTypes src
      exact progress R.BodyTy R.Clause SiteCode SourcePt (R.cells src) (R.functions src) (R.code src) (w.realization src) env
        m s why accepts.calls (h.calls.realizes free) h.calls.structural h.calls.members
        (suppliedCodeConfined w supplied)
        (valuesWellTyped_of typedRows h.rows.typed reads (h.calls.realizes free) rfl)
        h.calls.cells.exact
        noRelease dests joined reach stuck (l6Stuck_of_owner owner)

/-- Where every ready strand of an execution is covered, as the source's
statements read it, so is every arrival. -/
theorem arrivalsAsStatements {ms : List (Machine SourcePt)} (ex : Execution (R.code src) env ms)
    (cov : ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      (ms.map (Machine.asStatements (R.code src)))) :
    ∀ x ∈ arrivalsOf (R.setting src) (R.history src) (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens referentBinding (fromStart (ms.map (Machine.asStatements (R.code src)))),
      ∃ st, R.stateAt src (SPt.of x.1) = some st ∧ Covers (R.setting src) st x.2 := by
  refine covered_arrivals_of (R.setting src) ?_ ?_ cov
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    rw [Machine.asStatements_ids]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
    exact strandIds_nodup (execution_reaches ex i m hi)
  · intro n hn a ha
    have first : (fromStart (ms.map (Machine.asStatements (R.code src))))[0]? =
        some ((Machine.start (R.code src) : Machine SourcePt).asStatements (R.code src)) := by
      show (ms.map (Machine.asStatements (R.code src))).reverse[0]? = _
      rw [← List.map_reverse, List.getElem?_map]
      show ((fromStart ms)[0]?).map _ = _
      rw [(execution_steps ex).1, Option.map_some]
    rw [first, Machine.asStatements_callsOnly (Machine.start_callsOnly _)] at hn
    cases hn
    exact ready_start (R.code src) env ha

theorem chaptersGiveSafety : ChaptersGiveSafety := by
  intro owned progress covered races eventReads typedRows formedRows R src permits env accepts base ⟨w, h⟩
  have free := racesExcluded races base.choice h.contexts
  refine ⟨fun m reach => stuckExcluded owned progress covered eventReads typedRows formedRows accepts base.choice
      base.supplied h free m reach,
    ?_,
    fun m reach => free m reach⟩
  intro ms ex none_ x hx
  have ex := (executionFrom_start ms).mp ex
  cases ms with
  | nil => exact (ex : False).elim
  | cons m prior =>
    exact arrivalsAsStatements ex (coveredInOrder covered accepts h.states free ex (none_ m List.mem_cons_self)) x hx

end Kernel
