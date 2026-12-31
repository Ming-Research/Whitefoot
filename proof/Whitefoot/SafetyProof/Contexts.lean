module

public import Whitefoot.ConcurrencyProof.SourceWaits
public import Whitefoot.ConcurrencyProof.CopyLayer
public import Whitefoot.ConcurrencyProof.SourceCopyProgress
public import Whitefoot.FormedRows
public import Whitefoot.SafetyProof.Ownership
public import Whitefoot.SafetyPremises.Launched
public import Whitefoot.ConcurrencyProof.PlainPoints

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- A choice permitted at each launch of an execution from `start` is
permitted at each launch of the code that carries `start`. -/
theorem permittedLaunches_started {views : SourcePt → SiteView R.OverlapPlace} {J : Judges R.OverlapPlace}
    (choice : PermittedLaunches (R.code src) env J views (R.startOf src start)) :
    PermittedLaunches (R.started src start received) env J views (Machine.start (R.started src start received)) :=
  fun m st f members cells next reach site taken =>
    choice m st f members cells next ((reaches_started (c := R.started src start received)).mp reach) site taken

/-- Use the same launch reading for physical coverage and the statement of a copy access. -/
theorem ContextPremises.redirectInputs (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received))) :
    CallProof.RedirectInputs (R.started src start received) env (R.judges src) (w.launchReading src) := by
    letI := R.bodyTypes src
    have positions := launchWordsApart (c := R.started src start received) (r := w.launchReading src)
      h.own7 h.facts h.apart h.spared
    have fits := siteCode_launchesFit (c := R.started src start received) h.sites h.views
      (launchDenotes (w.launchReading src)) h.cells positions
    have copies := siteCode_copiesUnnamed (c := R.started src start received) h.names plain h.places
    have waits := WaitsAreInTheView.of_parts (R.started src start received) env (R.judges src) (R.views src)
      (siteCode_membersWaitAsTold (c := R.started src start received) (ty := R.typing src)
        ⟨accepts.contexts, h.sites, texts, h.permitted.membersStayInRegion, h.callsWait⟩ h.tellsWaits) h.words
    exact ⟨fits, waits, copies, choice, h.launchCells⟩

/-- Every machine one step from one whose trace has no race is faithful to
the views read at its launches, where the caller keeps no binding under a name
of a member's copy. -/
theorem ContextPremises.faithful (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received))) :
    AfterRaceFree (R.started src start received) env fun m =>
      StepsFaithful (R.started src start received) env (R.judges src) (viewsAt (R.started src start received) (R.views src) m)
        (denotesAt (R.started src start received) env
          (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m) m :=
  by
    letI := R.bodyTypes src
    have positions := launchWordsApart (c := R.started src start received) (r := w.launchReading src)
      h.own7 h.facts h.apart h.spared
    have D := h.redirectInputs plain accepts texts choice
    have tails := firstFramesMakeNoTail (R.started src start received) env (R.views src)
    have covered := D.covered_of_local (prog := R.functions src) (r := w.realization src)
      h.places h.counted tails (siteCode_startArgsAreValues (R.code src))
      (fun m f launch => (h.facts m f launch).grounds (h.apart m f launch)
        (own7_at_launch (c := R.started src start received) (r := w.launchReading src) h.own7 m f launch))
      h.spared h.members
    let den := CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))
    have words : LaunchWordsApart (R.started src start received) env (R.judges src) (R.views src) den :=
      fun m n s past free step => Physical.words (positions m n s past free step)
    have cells : CellsStandForThemselves (R.started src start received) env (R.views src) den :=
      fun m n s past free step => CallProof.physical_cells (h.cells m n s past free step)
    exact .of_parts covered words (siteCode_launchesFit h.sites h.views den cells words)
      D.waits h.places h.counted tails D.copies

#print axioms ContextPremises.faithful

/-- Use the actual launch and the actual writing turn for both readings
of a numbered copy, including at a site chosen from a shorter list. -/
theorem ContextPremises.copyLayer (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (free : RaceFreeRuns (R.started src start received) env)
    {last m n : Machine SourcePt} {b : MemberSite SourcePt} {z : StrandId}
    {k : MemberKey} {source : StepSource} {e : Event} {a : Access} {i : Nat}
    (turn : JoinCopies.IntervalStep (R.started src start received) env last b z k m n source)
    (mem : e ∈ stepEvents m n) (kind : e.kind = .access a)
    (root : a.place.root = (copyPlace (z, 0) i).root) :
    CallProof.LayerRecord (R.started src start received) env (w.launchReading src)
      n b.before m b.frame z e.strand k a := by
  letI := R.bodyTypes src
  have D := h.redirectInputs plain accepts texts choice
  have noRace := free m turn.before
  have endpoint := D.endpoint m n source turn.before noRace turn.step
  have cut := CallProof.traceCut turn.before noRace turn.step
  have facts := h.faithful plain accepts texts choice m n source turn.before noRace turn.step
  refine turn.layer (prog := R.functions src) (r := w.realization src) free ?_ mem kind root
  intro ms t run _ end_
  rw [← end_] at endpoint cut facts
  have L := h.members ms (t+1) run endpoint _ _ cut
  have I : CallProof.MemberInputs (R.started src start received) env (w.realization src)
      (R.judges src) (w.launchReading src) ms (t+1) :=
    ⟨siteCode_startArgsAreValues (R.code src), facts.stayLocal, L.states, facts.counted, D,
      fun m f launch => (h.facts m f launch).grounds (h.apart m f launch)
        (own7_at_launch (c := R.started src start received) (r := w.launchReading src) h.own7 m f launch),
      h.spared, L.joint⟩
  exact I.result L.row cut endpoint facts.firstFrame
    (I.copy_step L.row endpoint L.reserved L.callCopies L.otherCopies) L.other L.calls

#print axioms ContextPremises.copyLayer

/-- No execution has a race, by induction on its steps: the start makes
no access, and a step from a machine with no race is faithful, so chapter 12's
statement gives the next machine none. -/
theorem racesExcluded (races : ChapterTwelveRaceFree)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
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
        (denotesAt (R.started src start received) env
          (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m') m'
        (Physical.separate (separate m m' s past free hs)) (LaunchViews.permittedChoice_viewsAt choice next)
        (siteCode_startArgsAreValues (R.code src)) next (h.faithful plain accepts texts choice m m' s past free hs))
  intro m reach
  exact along _ m reach (.refl _) (start_raceFree _)

/-- No member's next step waits, since the choice overlaps only what the
judgment permits (`membersNeverWait`). -/
theorem noMemberWaits
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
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
  · have faithful := h.faithful plain accepts texts choice u m taken before (free u before) step
    exact membersNeverWait (Started SiteCode) SourcePt R.OverlapPlace (R.started src start received) env (R.judges src)
      (viewsAt (R.started src start received) (R.views src) m)
      (denotesAt (R.started src start received) env
          (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m) m
      (LaunchViews.permittedChoice_viewsAt choice reach) reach faithful.sites faithful.stayLocal s

/-- Chapter 12's judgments reject nothing of the source the code is of. -/
theorem sourceJudged (accepts : R.Accepts src) :
    sourceRejections (R.code src).base.params (R.code src).base.source (R.typing src) = [] := accepts.contexts

/-- An execution of an accepted source that launches no parallel group runs no
member. -/
theorem memberFree (accepts : R.Accepts src) (sites : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (never : LaunchesNone (R.started src start received) env) : (w.realized src env start received).MemberFree :=
  ⟨fun _ reach => plainPoints (c := R.started src start received) (sourceJudged accepts) sites
    (sitesFollow_of_formed sites) texts once reach fun u _ => PlainPoints.launchFree_of_none never u, never⟩

/-- SHARE-2: each atomic statement of an accepted source begins outside every
other, on an object with a handle that has not ended. `launched` gives it where a
parallel group is launched, as it does for the guards. -/
theorem statementsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (h : ContextPremises w src env start received) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (launched : ¬ LaunchesNone (R.started src start received) env → LaunchedRunFacts w src env start received) :
    StatementsAreDefined (P := SourcePt) (R.started src start received) env := fun free m s why reach stuck => by
  by_cases never : LaunchesNone (R.started src start received) env
  · exact StatementStops.statementStops_never (R := w.realized src env start received)
      (memberFree accepts h.sites texts once never)
      (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts once)
      (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
      (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals reach stuck
  · exact (launched never).statements free m s why reach stuck

/-- SHARE-2 and SHARE-3: each guard of an accepted source only reads, and
reads one-word cells only before the statement's point. -/
theorem guardsDefined (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (h : ContextPremises w src env start received) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (launched : ¬ LaunchesNone (R.started src start received) env → LaunchedRunFacts w src env start received) :
    GuardsAreDefined (P := SourcePt) (R.started src start received) env := fun free m s why reach stuck => by
  by_cases never : LaunchesNone (R.started src start received) env
  · exact StatementStops.guardStops_never (R := w.realized src env start received)
      (memberFree accepts h.sites texts once never)
      (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts once)
      (codeRealizes accepts own free) (own.holds free) own.constants (own.handles free) (own.quiet free)
      (own.walks free) (own.starts free) own.waits (own.contents free) (own.types free) own.literals (own.headers free)
      own.named
      (SiteCode.rowAt_guardReads (c := R.code src) (sourceJudged accepts) texts) reach stuck
  · exact (launched never).guards free m s why reach stuck

/-- No join of an overlap site misses a member's copy, once each step in
an active member's subtree has its source writes. The other inputs are
those the safety theorem already has. No reduction is assumed to succeed. -/
theorem ContextPremises.copyStops (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (source : RaceFreeRuns (R.started src start received) env →
      ∀ last b z k m n turn, JoinCopies.IntervalStep (R.started src start received) env last b z k m n turn →
      Lineage.Active m z → z <+: turn.concerns → ∀ x : CellPart, x.In b.cells →
      ∀ e f, x.family = .op e f → JoinCopies.SourceWrites x z m n) :
    NoneStuckFor (P := SourcePt) (R.started src start received) env ["a member's copy holds no value"] := by
  letI := R.bodyTypes src
  refine JoinCopies.sourceProgress (J := R.judges src) (views := R.views src)
    (den := fun m => denotesAt (R.started src start received) env
      (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m)
    (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites
      (sitesFollow_of_formed h.sites) texts once)
    choice (h.faithful plain accepts texts choice) ?_
  intro free _ last _ _ _ _ b z k m n turn step active under x part e f op
  have endpoint := (h.redirectInputs plain accepts texts choice).endpoint m n turn step.before
    (free m step.before) step.step
  exact step.sourceWrites endpoint part (source free last b z k m n turn step active under x part e f op)

#print axioms ContextPremises.copyStops

/-- No strand is stuck for a reason of chapter 12's: at a join or for what the
code is, for what acceptance judges (`siteCode_contextStops`), and where an
atomic statement begins or at its guard, for that and what the bodies and
their states say, and where a site's members are reduced, for what its cells
hold (`ReductionsAreDefined`). No member waits, by the choice. -/
theorem contextStopsExcluded (accepts : R.Accepts src) (own : OwnershipPremises w src env start received)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (h : ContextPremises w src env start received) (plain : start.CallerPlain)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (free : RaceFreeRuns (R.started src start received) env)
    (launched : ¬ LaunchesNone (R.started src start received) env → LaunchedRunFacts w src env start received) :
    StopsExcluded (R.started src start received) env .contexts := by
  intro m s why reach stuck owner
  rcases siteCode_contextStops (c := R.started src start received) (sourceJudged accepts) h.sites (sitesFollow_of_formed h.sites) texts
      once reach (noMemberWaits accepts texts choice h plain free reach s) stuck owner with statement | guard | reduce
  · exact statementsDefined accepts own h texts once launched free m s why reach stuck statement
  · exact guardsDefined accepts own h texts once launched free m s why reach stuck guard
  · exact h.reduces free m s why reach stuck reduce

end Kernel
