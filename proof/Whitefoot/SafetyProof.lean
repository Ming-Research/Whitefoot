import Whitefoot.SafetyPremises
import Whitefoot.SafetyMachine
import Whitefoot.RaceByEvents
import Whitefoot.StateProof.Described
import Whitefoot.ReadyArrivalsProof
import Whitefoot.SourceRowsProof
import Whitefoot.ViewsProof.Realized
import Whitefoot.ConcurrencyProof.MembersNeverWait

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
premise of `ChapterPremises`, and the item that owes it.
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

/-- No execution has a race, by induction on its steps: the start makes
no access, and a step from a machine with no race is faithful, so chapter 12's
statement gives the next machine none. -/
theorem racesExcluded (races : ChapterTwelveRaceFree) (choice : PermittedChoice (R.judges src) (R.views src) env)
    (h : ContextPremises w src env start received) : RaceFreeRuns (R.started src start received) env := by
  have along : ∀ m n : Machine SourcePt, Reaches (R.started src start received) env m n →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) m → ¬ Race m.trace → ¬ Race n.trace := by
    intro m n reach
    induction reach with
    | refl m => intro _ free; exact free
    | step m m' n s hs _ ih =>
      intro past free
      have next := past.tail hs
      exact ih next (races (Started SiteCode) SourcePt R.OverlapPlace (R.started src start received) env (R.judges src) (R.views src) w.denotes
        m' h.separation choice (siteCode_startArgsAreValues (R.code src)) next (h.faithful m m' s past free hs))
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
    covered h.laws h.sound accepts.headers (codeFormed_of h.ordered accepts.complete.2.2.2.1) (h.describes free)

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

/-- No strand is stuck for a reason of chapter 12's: only a member whose next
step waits would be, and `membersNeverWait` excludes it, the start having no
member and every later machine being faithful. -/
theorem contextStopsExcluded (choice : PermittedChoice (R.judges src) (R.views src) env)
    (h : ContextPremises w src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    StopsExcluded (R.started src start received) env .contexts := by
  intro m s why reach stuck owner
  have waits := h.stops free m s why reach stuck owner
  rcases reach.last with rfl | ⟨x, from_, before, last⟩
  · obtain ⟨_, st, _, _, _, _, _, get, member, _⟩ := waits
    have only : st = { id := [], frames := [{ point := Code.entry (R.started src start received), act := (Code.entryStart (P := SourcePt) (R.started src start received)).act, origin := [] }] } :=
      List.mem_singleton.mp (List.mem_of_find?_eq_some get)
    subst only
    have no : false = true := member
    cases no
  · have faithful := h.faithful x m from_ before (free x before) last
    exact membersNeverWait (Started SiteCode) SourcePt R.OverlapPlace (R.started src start received) env (R.judges src) (R.views src)
      w.denotes m choice reach faithful.sites faithful.stayLocal s waits

/-- No strand is stuck: each reason's part excludes it. -/
theorem stuckExcluded (owned : OwnershipStepsProgress) (progress : CallStepsProgress)
    (covered : StepStaysCovered) (accepts : R.Accepts src)
    (supplied : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src))
    (choice : PermittedChoice (R.judges src) (R.views src) env)
    (h : ChapterPremises w src env start received) (free : RaceFreeRuns (R.started src start received) env) :
    ∀ m : Machine SourcePt, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      ∀ s why, stepStrand (R.started src start received) env m s ≠ .stop (.stuck why) := by
  have own : StopsExcluded (R.started src start received) env .ownership :=
    owned (Started SiteCode) SourcePt R.BodyTy (w.realized src env start received) (codeRealizes accepts h.ownership free)
      (h.ownership.holds free) h.ownership.constants free (h.ownership.attempts free) (h.ownership.headers free)
      h.ownership.transfers h.ownership.named h.ownership.states h.ownership.results
      (h.ownership.handles free) (h.ownership.walks free) (h.ownership.starts free) (h.ownership.edges free)
      h.ownership.owners h.ownership.waits (h.ownership.contents free)
  have ctx : StopsExcluded (R.started src start received) env .contexts := contextStopsExcluded choice h.contexts free
  intro m reach s why stuck
  cases owner : stuckOwner why with
  | none => exact h.rows.named m s why reach stuck owner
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
  have free := racesExcluded races base.choice h.contexts
  refine ⟨fun m reach s why => ?_, ?_, fun m reach => free m (reaches_started.mpr reach)⟩
  · have moves := stuckExcluded owned progress covered accepts base.supplied base.choice h free m (reaches_started.mpr reach) s why
    rwa [stepStrand_started] at moves
  intro ms ex x hx
  exact covered_arrivals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (runsCovered covered accepts h.states free) ms
    ((executionFrom_started (c := R.started src start base.entry.2.formed) ms).mp ex) x hx

end Kernel
