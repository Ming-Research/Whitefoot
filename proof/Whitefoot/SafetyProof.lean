import Whitefoot.SafetyPremises
import Whitefoot.SafetyMachine
import Whitefoot.RaceByEvents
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
meets the chapters' premises, then no execution of the program is stuck,
every recorded fact holds in those that overlap no members, and none has a
race, whatever start of the entry the trusted base makes.

It is the composition and not the safety statement, which is `NeverStuck`,
`FactsHold` and `RaceFree` at the reader that reads every view from the
records (#762). Two things stand between them.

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

`research/investigations/spec-redesign/S5-PREMISES.md` lists what gives each
premise of `ChapterPremises`, and the item that owes it;
`S5-PREMISES/1882.md`, `S5-PREMISES/1923.md` and `S5-PREMISES/2067.md` beside
it do so for chapter 12, `S5-PREMISES/1915.md` has the rows that parallel
groups concern, and `S5-PREMISES/1824.md` those of what the entry receives;
each holds where it differs from the list.
-/

namespace Kernel

open ReadyArrivalsProof

/-- The composition, for every start of the entry the trusted base makes. The
seven statements it takes first are the parts' own, each stated for every
code, so for the code that carries the start (`Started`). -/
def ChaptersGiveSafety : Prop :=
  OwnershipStepsProgress → CallStepsProgress → StepStaysCovered → ChapterTwelveRaceFree →
  EventReadsTyped → TypedRowsEnd → FormedRowsEnd →
  ∀ (R : Reader) (src : SourceProgram) (permits : HostPermits) (env : Env)
    (start : EntryStart) (base : R.TrustedBase permits src env start),
    R.Accepts src → (∃ w : Witness R, ChapterPremises w src env start base.entry.2.formed) →
    R.NeverStuckAt src env start ∧ R.FactsHoldAt src env start ∧ R.RaceFreeAt src env start

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The caller of a typed start keeps no binding under a name the machine
gives, so none under that of a member's copy of a cell. -/
theorem StartTyped.callerPlain {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {entry : Option (Body Ty)}
    {start : EntryStart} {callerTy : String → Ty} {objectTy : Nat → Ty}
    (typed : StartTyped tc entry start callerTy objectTy) : start.CallerPlain := by
  intro x mem
  obtain ⟨⟨y, v⟩, held, rfl⟩ := List.mem_map.mp mem
  have name := (typed.caller y v held).2
  refine plainName_of fun copy => ?_
  have first : "%".toList <+: copyPrefix.toList := by decide +kernel
  have reserved : machineName y = true :=
    Bool.or_eq_true_iff.mpr (.inr (String.startsWith_string_iff.2 (first.trans copy)))
  exact Bool.false_ne_true (name.symm.trans reserved)

/-- A choice permitted at each launch of an execution from `start` is
permitted at each launch of the code that carries `start`. -/
theorem permittedLaunches_started {views : SourcePt → SiteView R.OverlapPlace} {J : Judges R.OverlapPlace}
    (choice : PermittedLaunches (R.code src) env J views (R.startOf src start)) :
    PermittedLaunches (R.started src start received) env J views (Machine.start (R.started src start received)) :=
  fun m st f members cells next reach site taken =>
    choice m st f members cells next ((reaches_started (c := R.started src start received)).mp reach) site taken

/-- Every machine one step from one whose trace has no race is faithful to
the views read at its launches, where the caller keeps no binding under a name
of a member's copy. -/
theorem ContextPremises.faithful (h : ContextPremises w src env start received) (plain : start.CallerPlain) :
    AfterRaceFree (R.started src start received) env fun m =>
      StepsFaithful (R.started src start received) env (R.judges src) (viewsAt (R.started src start received) (R.views src) m)
        (denotesAt (R.started src start received) env (launchDenotes (w.launchReading src)) m) m :=
  .of_parts h.covered
    (launchWordsApart (c := R.started src start received) (r := w.launchReading src) h.own7 h.facts h.apart
      h.spared)
    (siteCode_launchesFit (c := R.started src start received) h.sites h.views
      (launchDenotes (w.launchReading src))) h.waits h.places h.counted
    (firstFramesMakeNoTail _ _ _) (siteCode_copiesUnnamed (c := R.started src start received) h.names plain h.places)

/-- No execution has a race, by induction on its steps: the start makes
no access, and a step from a machine with no race is faithful, so chapter 12's
statement gives the next machine none. -/
theorem racesExcluded (races : ChapterTwelveRaceFree)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (h : ContextPremises w src env start received) (plain : start.CallerPlain) :
    RaceFreeRuns (R.started src start received) env := by
  have separate : LaunchesSeparate (R.started src start received) env (R.judges src) (R.views src)
      (launchDenotes (w.launchReading src)) :=
    launchesSeparate (c := R.started src start received) (r := w.launchReading src) h.own7 h.facts h.apart
  have along : ∀ m n : Machine SourcePt, Reaches (R.started src start received) env m n →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) m → ¬ Race m.trace → ¬ Race n.trace := by
    intro m n reach
    induction reach with
    | refl m => intro _ free; exact free
    | step m m' n s hs _ ih =>
      intro past free
      have next := past.tail hs
      exact ih next (races (Started SiteCode) SourcePt R.OverlapPlace (R.started src start received) env (R.judges src)
        (viewsAt (R.started src start received) (R.views src) m')
        (denotesAt (R.started src start received) env (launchDenotes (w.launchReading src)) m') m'
        (separate m m' s past free hs) (LaunchViews.permittedChoice_viewsAt choice next)
        (siteCode_startArgsAreValues (R.code src)) next (h.faithful plain m m' s past free hs))
  intro m reach
  exact along _ m reach (.refl _) (start_raceFree _)

/-- In an execution that overlaps no members every ready strand is covered, by
part L8's statements. -/
theorem coveredInOrder (covered : StepStaysCovered) (accepts : R.Accepts src) (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) :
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
    (h : StatePremises (R := R) src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .operations := by
  intro m s why reach stuck
  obtain ⟨prior, ex⟩ := execution_of_reaches reach
  rcases memberKinds m with kind | kind
  · exact h.inOrder.stops free m prior ex kind (coveredInOrder covered accepts h free ex kind) s why stuck
  · exact h.overlapped free m prior ex kind s why stuck

/-- The trusted base's condition on the supplied definitions, stated over the
reader's layout, is chapter 9's over the witness's realization, which takes
its points from that layout. -/
theorem suppliedCodeConfined (w : Witness R)
    (h : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src)) :
    SuppliedCodeConfined (R.started src start received) (R.functions src) (w.realization src) := h

/-- The code realizes chapter 7's bodies: the conjuncts other chapters judge,
from the two views' agreement. -/
theorem codeRealizes (accepts : R.Accepts src) (h : OwnershipPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    RealizesProgram (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal :=
  letI := R.bodyTypes src
  viewsRealize (Started SiteCode) SourcePt R.BodyTy R.Clause (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
    (R.functions src) (R.nodeStates src) w.views w.nodeOf w.ownVal accepts.ownership accepts.calls h.views
    (h.realizes free)

/-- No member's next step waits, since the choice overlaps only what the
judgment permits (`membersNeverWait`). -/
theorem noMemberWaits
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (s : StrandId) :
    ¬ MemberWaits (R.started src start received) m s := by
  rcases reach.last with rfl | ⟨u, taken, before, step⟩
  · rintro ⟨_, st, _, _, _, _, _, found, member, _⟩
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    cases member
  · have faithful := h.faithful plain u m taken before (free u before) step
    exact membersNeverWait (Started SiteCode) SourcePt R.OverlapPlace (R.started src start received) env (R.judges src)
      (viewsAt (R.started src start received) (R.views src) m)
      (denotesAt (R.started src start received) env (launchDenotes (w.launchReading src)) m) m
      (LaunchViews.permittedChoice_viewsAt choice reach) reach faithful.sites faithful.stayLocal s

/-- Chapter 12's judgments reject nothing of the source the code is of. -/
theorem sourceJudged (accepts : R.Accepts src) :
    sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [] := accepts.contexts

/-- SHARE-2: each atomic statement of an accepted source begins outside every
other, on an object with a handle that has not ended. -/
theorem statementsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (h : ContextPremises w src env start received) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source) :
    StatementsAreDefined (P := SourcePt) (R.started src start received) env := fun free _ _ _ reach stuck =>
  StatementStops.statementStops_never (R := w.realized src env start received)
    (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts once)
    (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
    (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals reach stuck

/-- SHARE-2 and SHARE-3: each guard of an accepted source only reads, and
reads one-word cells only before the statement's point. -/
theorem guardsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (h : ContextPremises w src env start received) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source) :
    GuardsAreDefined (P := SourcePt) (R.started src start received) env := fun free _ _ _ reach stuck =>
  StatementStops.guardStops_never (R := w.realized src env start received)
    (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts once)
    (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
    (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals (own.headers free)
    own.transfers own.named
    (SiteCode.rowAt_guardReads (c := R.code src) (sourceJudged accepts) texts) reach stuck

/-- No strand is stuck for a reason of chapter 12's: at a join or for what the
code is, for what acceptance judges (`siteCode_contextStops`), and where an
atomic statement begins or at its guard, for that and what the bodies and
their states say. No member waits, by the choice. -/
theorem contextStopsExcluded (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .contexts := by
  intro m s why reach stuck owner
  rcases siteCode_contextStops (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts
      once reach (noMemberWaits choice h plain free reach s) stuck owner with statement | guard
  · exact statementsDefined accepts own h texts once free m s why reach stuck statement
  · exact guardsDefined accepts own h texts once free m s why reach stuck guard

/-- Each read of the code gives a value of its place's kind: the ownership
premises give what chapter 7's statement of one event's reads asks. -/
theorem readsOfRuns (eventReads : EventReadsTyped) (accepts : R.Accepts src) (h : ChapterPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    ReadsTyped (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.types.runs :=
  readsTyped_of (R := w.realized src env start received) eventReads partBoundariesHold
    (fun m reach => (reached_of_realizes (R := w.realized src env start received)
      (codeRealizes accepts h.ownership free) (h.ownership.holds free) h.ownership.constants
      (h.ownership.handles free) (h.ownership.quiet free) (h.ownership.walks free) (h.ownership.starts free)
      h.ownership.waits (h.ownership.contents free) (h.ownership.types free) h.ownership.literals m reach).1)
    (h.ownership.attempts free) (h.ownership.headers free) h.ownership.transfers h.ownership.named
    (h.rows.references free)

/-- No strand is stuck: each reason's part excludes it. -/
theorem stuckExcluded (owned : OwnershipStepsProgress) (progress : CallStepsProgress)
    (covered : StepStaysCovered) (eventReads : EventReadsTyped) (typedRows : TypedRowsEnd)
    (formedRows : FormedRowsEnd) (accepts : R.Accepts src)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (supplied : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src))
    (h : ChapterPremises w src env start received) (plain : start.CallerPlain)
    (free : RaceFreeRuns (R.started src start received) env) :
    ∀ m : Machine SourcePt, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      ∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why) := by
  have own : StopsExcluded (R.started src start received) env .ownership :=
    owned (Started SiteCode) SourcePt R.BodyTy (w.realized src env start received) (codeRealizes accepts h.ownership free)
      (h.ownership.holds free) h.ownership.constants free (h.ownership.attempts free) (h.ownership.headers free)
      h.ownership.transfers h.ownership.named h.ownership.states h.ownership.results
      (h.ownership.handles free) (h.ownership.quiet free)
      (h.ownership.walks free) (h.ownership.starts free) (h.ownership.edges free)
      h.ownership.owners (h.ownership.copies free) h.ownership.waits (h.ownership.contents free)
      (h.ownership.types free) h.ownership.literals
  have ctx : StopsExcluded (R.started src start received) env .contexts :=
    contextStopsExcluded accepts h.ownership choice h.contexts plain h.rows.texts h.rows.once free
  have reads := readsOfRuns eventReads accepts h free
  intro m reach s why stuck
  cases owner : stuckOwner why with
  | none =>
    exact (siteCode_stops (c := R.started src start received) (sourceJudged accepts) h.contexts.sites (sitesFollow_of_formed h.contexts.sites)
      h.rows.texts h.rows.once reach (noMemberWaits choice h.contexts plain free reach s) stuck).1 owner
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
        (valuesWellTyped_of typedRows h.rows.typed reads (h.calls.realizes free) rfl)
        h.calls.cells.exact
        noRelease dests joined reach stuck (l6Stuck_of_owner owner)

/-- Where every ready strand of an execution is covered, as the source's
statements read it, so is every arrival. -/
theorem arrivalsAsStatements {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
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

theorem chaptersGiveSafety : ChaptersGiveSafety := by
  intro owned progress covered races eventReads typedRows formedRows R src permits env start base accepts ⟨w, h⟩
  have plain : start.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := base.entry.2.typed
    exact typed.callerPlain
  have choice : PermittedLaunches (R.started src start base.entry.2.formed) env (R.judges src) (R.views src)
      (Machine.start (R.started src start base.entry.2.formed)) := permittedLaunches_started base.choice
  have free := racesExcluded races choice h.contexts plain
  refine ⟨fun m reach s why => ?_, ?_, fun m reach => free m (reaches_started.mpr reach)⟩
  · have moves := stuckExcluded owned progress covered eventReads typedRows formedRows accepts choice base.supplied h plain free m
      (reaches_started.mpr reach) s why
    rwa [stepStrand_started] at moves
  intro ms ex none_ x hx
  have ex := (executionFrom_started (c := R.started src start base.entry.2.formed) ms).mp ex
  cases ms with
  | nil => exact (ex : False).elim
  | cons m prior =>
    exact arrivalsAsStatements ex (coveredInOrder covered accepts h.states free ex (none_ m List.mem_cons_self)) x hx

end Kernel
