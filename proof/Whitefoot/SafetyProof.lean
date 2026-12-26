import Whitefoot.SafetyPremises
import Whitefoot.SafetyMachine
import Whitefoot.RaceByEvents
import Whitefoot.StateProof.Described
import Whitefoot.ReadyArrivalsProof
import Whitefoot.SourceRowsProof
import Whitefoot.SourceLaunches
import Whitefoot.LaunchPlacesProof
import Whitefoot.ViewsProof.Realized
import Whitefoot.ConcurrencyProof.SourceStops

/-!
# The chapters give the safety statement (part L14)

`ChaptersGiveSafety` composes the chapters: for every reader, every program
it accepts and every environment the trusted base allows, if some witness
meets the chapters' premises, then no execution of the program is stuck,
every recorded fact holds and none has a race, whatever start of the entry
the trusted base makes.

It is the composition and not the safety statement, which is `NeverStuck`,
`FactsHold` and `RaceFree` at the reader that reads every view from the
records (#762). Two things stand between them.

1. That the construct table's rows meet `RealizesProgram` is proved of one
   program (`firstCase_realizes`) and not of every program (#1225). The
   relation itself admits no overlapped run, self-tail transfer, host call,
   host input or end of the execution (#1888), and no closing of a shared
   handle and no creation of a frozen object or a one-word cell (#1899). The
   witness takes only a program within the limit of `ViewPremises` (#1891).
2. The rows give no step for the forms `StopOwner.unmodeled` lists, with the
   item that owes each. Whole programs need two that #1848 owes. No row makes
   a tail transfer for `return musttail f(..)`. None calls a function whose
   definition the build or the host supplies:
   `Rows.lean` makes no host call, takes no host input, ends no execution and
   links no definition of `Prelude/Supplied.lean`, so the trusted base's
   conditions on both speak of no step of a program yet.

`research/investigations/spec-redesign/S5-PREMISES.md` lists what gives each
premise of `ChapterPremises`, and the item that owes it;
`S5-PREMISES/1882.md` and `S5-PREMISES/2067.md` beside it do so for chapter 12,
and `S5-PREMISES/1824.md` for what the entry receives.
-/

namespace Kernel

open ReadyArrivalsProof

/-- The composition, for every start of the entry the trusted base makes. The
four statements it takes first are the parts' own, each stated for every
code, so for the code that carries the start (`Started`). -/
def ChaptersGiveSafety : Prop :=
  OwnershipStepsProgress → CallStepsProgress → StepStaysCovered → ChapterTwelveRaceFree →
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
  .of_parts h.covered (siteCode_launchesFit (c := R.started src start received) h.sites h.views
      (launchDenotes (w.launchReading src))) h.waits h.places h.counted
    (firstFramesMakeNoTail _ _ _) (siteCode_copiesUnnamed (c := R.started src start received) h.names plain)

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
    launchesSeparate (c := R.started src start received) (r := w.launchReading src) h.views h.own7 h.facts h.apart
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

/-- The symbolic code describes the code: every execution has a newest
machine, which is of one of the three kinds. -/
theorem StatePremises.describes (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    Describes (R.setting src) (R.symbolic src) (R.started src start received) env (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of := by
  intro ms ex
  cases ms with
  | nil => exact (ex : False).elim
  | cons m prior =>
    rcases memberKinds m with kind | kind | kind
    · exact h.noMember.describes free m prior ex kind
    · exact h.inOrder.describes free m prior ex kind
    · exact h.overlapped.describes free m prior ex kind

/-- Where every ready strand is covered, no strand is stuck for a reason of an
operation's, a subscript's or a run's. -/
theorem StatePremises.stops (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (cov : CoveredRuns (R.setting src) (R.symbolic src) (R.started src start received) env (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of) :
    StopsExcluded (R.started src start received) env .operations := by
  intro m s why reach stuck
  obtain ⟨prior, ex⟩ := execution_of_reaches reach
  rcases memberKinds m with kind | kind | kind
  · exact h.noMember.stops free m prior ex kind (cov _ ex) s why stuck
  · exact h.inOrder.stops free m prior ex kind (cov _ ex) s why stuck
  · exact h.overlapped.stops free m prior ex kind (cov _ ex) s why stuck

/-- Every ready strand is covered, by part L8's statements. -/
theorem runsCovered (covered : StepStaysCovered) (accepts : R.Accepts src) (h : StatePremises (R := R) src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    CoveredRuns (R.setting src) (R.symbolic src) (R.started src start received) env (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of :=
  describedRunsCovered (R.setting src) (R.symbolic src) (R.started src start received) env (R.derives src) (R.history src)
    (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
    covered h.laws h.sound accepts.headers (codeFormed_of h.ordered accepts.complete.2.2.2) (h.describes free)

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
  viewsRealize (Started SiteCode) SourcePt R.BodyTy R.Clause (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
    (R.functions src) (R.nodeStates src) w.views w.nodeOf w.ownVal accepts.ownership accepts.calls h.views
    (h.realizes free)

/-- No strand is stuck for a reason of chapter 12's: those that no open
premise excludes the code never gives (`siteCode_contextStops`). -/
theorem contextStopsExcluded (h : ContextPremises w src env start received)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .contexts := by
  intro m s why reach stuck owner
  rcases siteCode_contextStops (c := R.started src start received) h.sites texts reach stuck owner with join | statement | guard
  · exact h.joins free m s why reach stuck join
  · exact h.statements free m s why reach stuck statement
  · exact h.guards free m s why reach stuck guard

/-- No strand is stuck: each reason's part excludes it. -/
theorem stuckExcluded (owned : OwnershipStepsProgress) (progress : CallStepsProgress)
    (covered : StepStaysCovered) (accepts : R.Accepts src)
    (supplied : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src))
    (h : ChapterPremises w src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    ∀ m : Machine SourcePt, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      ∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why) := by
  have own : StopsExcluded (R.started src start received) env .ownership :=
    owned (Started SiteCode) SourcePt R.BodyTy (w.realized src env start received) (codeRealizes accepts h.ownership free)
      (h.ownership.holds free) h.ownership.constants free (h.ownership.attempts free) (h.ownership.headers free)
      h.ownership.transfers h.ownership.named h.ownership.states h.ownership.results
      (h.ownership.handles free) (h.ownership.walks free) (h.ownership.starts free) (h.ownership.edges free)
      h.ownership.owners (h.ownership.copies free) h.ownership.waits (h.ownership.contents free)
  have ctx : StopsExcluded (R.started src start received) env .contexts :=
    contextStopsExcluded h.contexts h.rows.texts free
  intro m reach s why stuck
  cases owner : stuckOwner why with
  | none => exact (siteCode_stops (c := R.started src start received) h.contexts.sites h.rows.texts reach stuck).1 owner
  | some o =>
    cases o with
    | form => exact h.rows.form m s why reach stuck owner
    | typing => exact h.rows.typing free m s why reach stuck owner
    | unmodeled => exact h.rows.modeled m s why reach stuck owner
    | ownership => exact own m s why reach stuck owner
    | contexts => exact ctx m s why reach stuck owner
    | operations =>
      exact h.states.stops free (runsCovered covered accepts h.states free) m s why reach stuck owner
    | calls =>
      have noRelease : ReturnsLeaveNoReleaseWork (R.started src start received) env := fun m s reach =>
        ⟨fun e => own m s _ reach e ownership_owns.1, fun e => own m s _ reach e ownership_owns.2.1,
          fun e => own m s _ reach e ownership_owns.2.2.1⟩
      have dests : DestinationsExist (R.started src start received) env := fun m s why reach e eq =>
        own m s why reach e (by rw [eq]; exact ownership_owns.2.2.2)
      have joined : ChildrenJoinedBeforeLeave (R.started src start received) env := fun m s reach =>
        ⟨fun e => ctx m s _ reach e contexts_own.1, fun e => ctx m s _ reach e contexts_own.2⟩
      exact progress R.BodyTy R.Clause (Started SiteCode) SourcePt (R.functions src) (R.started src start received) (w.realization src) env
        m s why accepts.calls (h.calls.realizes free) h.calls.structural h.calls.members
        (suppliedCodeConfined w supplied) (h.calls.values free) h.calls.exact
        noRelease dests joined reach stuck (l6Stuck_of_owner owner)

theorem chaptersGiveSafety : ChaptersGiveSafety := by
  intro owned progress covered races R src permits env start base accepts ⟨w, h⟩
  have plain : start.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := base.entry.2.typed
    exact typed.callerPlain
  have free := racesExcluded races (permittedLaunches_started base.choice) h.contexts plain
  refine ⟨fun m reach s why => ?_, ?_, fun m reach => free m (reaches_started.mpr reach)⟩
  · have moves := stuckExcluded owned progress covered accepts base.supplied h free m (reaches_started.mpr reach) s why
    rwa [stepStrand_started] at moves
  intro ms ex x hx
  exact covered_arrivals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (runsCovered covered accepts h.states free) ms
    ((executionFrom_started (c := R.started src start base.entry.2.formed) ms).mp ex) x hx

end Kernel
