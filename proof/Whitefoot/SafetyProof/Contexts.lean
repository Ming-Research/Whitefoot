module

public import Whitefoot.FormedRows.Atomic
public import Whitefoot.ConcurrencyProof.SourceWaits
public import Whitefoot.FormedRows
public import Whitefoot.SafetyProof.OwnershipContents
public import Whitefoot.SafetyPremises.Launched
public import Whitefoot.ConcurrencyProof.PlainPoints
public import Whitefoot.ConcurrencyProof.StatementStops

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
    have fits := siteCode_launchesFit (c := R.started src start received) h.sites h.views
      (launchDenotes (w.launchReading src)) h.cells positions
    have copies := siteCode_copiesUnnamed (c := R.started src start received) h.names plain h.places
    have tails := firstFramesMakeNoTail (R.started src start received) env (R.views src)
    have waits := WaitsAreInTheView.of_parts (R.started src start received) env (R.judges src) (R.views src)
      (siteCode_membersWaitAsTold (c := R.started src start received) (ty := R.typing src)
        ⟨accepts.contexts, h.sites, texts, h.permitted.membersStayInRegion, h.callsWait⟩ h.tellsWaits) h.words
    have D : CallProof.RedirectInputs (R.started src start received) env (R.judges src) (w.launchReading src) :=
      ⟨fits, waits, copies, choice, h.launchCells⟩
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
      waits h.places h.counted tails copies

#print axioms ContextPremises.faithful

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

private theorem collectAnswers {f : Nat → Option Bool} {xs : List Nat}
    (total : ∀ i ∈ xs, ∃ b, f i = some b) : ∃ bs, xs.mapM f = some bs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := total x List.mem_cons_self
    obtain ⟨bs, hbs⟩ := ih fun i mem => total i (List.mem_cons_of_mem _ mem)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

private theorem only_head {xs ys : List Nat} {i : Nat} (one : xs.length ≤ 1) (mem : i ∈ xs) :
    i = (xs ++ ys).headD 0 := by
  cases xs with
  | nil => cases mem
  | cons j rest =>
    cases rest with
    | nil => exact List.mem_singleton.mp mem
    | cons a as =>
      simp only [List.length_cons] at one
      omega

/-- The selected bit describes the selected handle. Every other ordinal
names a settling state, independently of its handle's write authority. -/
theorem atomicChoice_complete {prm : RowParams} {source : Source} {pt : SourcePt} {n : Nat}
    (pos : 0 < n) (ty : SourceTyping)
    (settles : ∀ i < n, prm.settles source pt i = some (ty.settles pt.fn pt.pos i))
    (bits : ∀ i < n, ∃ b, prm.readOnlyTarget source pt i = some b)
    (one : ((List.range n).filter fun i => !ty.settles pt.fn pt.pos i).length ≤ 1) :
    ∃ k ro, atomicChoice prm source pt n = .ok (k, ro) ∧ k < n ∧
      prm.readOnlyTarget source pt k = some ro ∧ ∀ i < n, i ≠ k → ty.settles pt.fn pt.pos i = true := by
  match n with
  | 0 => omega
  | 1 =>
    obtain ⟨b, hb⟩ := bits 0 (by decide)
    exact ⟨0, b, by simp [atomicChoice, hb], by decide, hb, fun i hi ne => by omega⟩
  | n + 2 =>
    obtain ⟨ss, hs⟩ := collectAnswers (xs := List.range (n + 2)) (f := prm.settles source pt)
      fun i mem => ⟨_, settles i (List.mem_range.mp mem)⟩
    obtain ⟨rs, hr⟩ := collectAnswers (xs := List.range (n + 2)) (f := prm.readOnlyTarget source pt)
      fun i mem => bits i (List.mem_range.mp mem)
    have same : ((List.range (n + 2)).filter fun i => ss[i]? == some false) =
        ((List.range (n + 2)).filter fun i => !ty.settles pt.fn pt.pos i) := by
      refine List.filter_congr fun i mem => ?_
      have lt := List.mem_range.mp mem
      have atI := SourceTails.mapM_get hs i
      rw [List.getElem?_range lt] at atI
      change ss[i]? = prm.settles source pt i at atI
      rw [atI, settles i lt]
      cases ty.settles pt.fn pt.pos i <;> rfl
    let changing := (List.range (n + 2)).filter fun i => !ty.settles pt.fn pt.pos i
    let k := (changing ++ (List.range (n + 2)).filter fun i => rs[i]? == some false).headD 0
    have choice : atomicChoice prm source pt (n + 2) = .ok (k, rs[k]? == some true) := by
      simp only [atomicChoice, hs, hr, same]
      split
      · rename_i two
        rw [two] at one
        simp at one
      · rfl
    have lt := FormedRows.chosen choice
    obtain ⟨b, hb⟩ := bits k lt
    have atK := SourceTails.mapM_get hr k
    rw [List.getElem?_range lt] at atK
    change rs[k]? = prm.readOnlyTarget source pt k at atK
    refine ⟨k, _, choice, lt, ?_, ?_⟩
    · rw [atK, hb]
      cases b <;> rfl
    intro i hi ne
    cases eq : ty.settles pt.fn pt.pos i with
    | true => rfl
    | false =>
      have mem : i ∈ changing := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [eq]⟩
      exact (ne (only_head one mem)).elim

private theorem selected_or_beside {os : List ObjId} {k : Nat} {o : ObjId}
    (selected : os[k]? = some o) (i : ObjId) :
    i ∈ os ↔ i = o ∨ i ∈ os.eraseIdx k := by
  induction os generalizing k with
  | nil => simp at selected
  | cons a rest ih =>
    cases k with
    | zero =>
      have eq : a = o := Option.some.inj selected
      subst a
      exact List.mem_cons
    | succ k =>
      change i ∈ a :: rest ↔ i = o ∨ i ∈ a :: rest.eraseIdx k
      rw [List.mem_cons, List.mem_cons, ih (k := k) selected, or_left_comm]

/-- The row erases one ordinal, then the machine coalesces identities.
Every named object is held once and has an event at the shared effect. -/
theorem atomicChoice_holds {os : List ObjId} {k : Nat} {o : ObjId}
    (selected : os[k]? = some o) (header : Atomic) :
    let h := { header with beside := os.eraseIdx k }
    (h.held o).Nodup ∧ (∀ i, i ∈ h.held o ↔ i ∈ os) ∧
      ∀ i ∈ os, ∃ point, EvKind.atomicEffect i point ∈ h.effects o := by
  intro h
  have same : ∀ i, i ∈ h.held o ↔ i ∈ os :=
    fun i => (Atomic.mem_held (h := h) (o := o) (i := i)).trans (selected_or_beside selected i).symm
  exact ⟨h.held_nodup o, same, fun i mem => Atomic.effect_mem ((same i).mpr mem)⟩

/-- A successful guard emits the target point, the other objects without
another point, and the guard accesses in the same machine transition. -/
theorem atomicGuard_effect {P : Type} (m : Machine P) (st : Strand P) (o : ObjId) (h : Atomic)
    (seen : List (Held × Nat)) (next : P) (reads : List Access)
    (doneWords : h.words[seen.length]? = none)
    (free : ((h.held o).any fun i => m.strands.any fun x =>
      x.id != st.id && x.holding.contains i) = false)
    (passed : evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] = .ok (true, reads)) :
    atomicStep m st o h seen next =
      .next ((m.emit st.id ((EvKind.atomicEffect o true ::
        (freshObjects [o] h.beside).map (EvKind.atomicEffect · false)) ++
          reads.map EvKind.access)).setStrand
        (Strand.goto { st with mode := .run, holding := h.held o, readOnly := h.readOnly } next))
        [.shared] := by
  simp only [atomicStep, doneWords, free, Bool.false_eq_true, ite_false, passed, Atomic.effects]

/-- On successful completion the control clears the holding list and
appends exactly one end per distinct object named by the row. -/
theorem atomicChoice_ends {P : Type} {os : List ObjId} {k : Nat} {o : ObjId}
    (selected : os[k]? = some o) (header : Atomic) (m after : Machine P) (st : Strand P)
    (held : st.holding = ({ header with beside := os.eraseIdx k } : Atomic).held o)
    (pend : List Pending) (finished : completeStatement m st.id st.holding = .ok (after, pend))
    (env : Env) (f : Frame P) (callers : List (Frame P)) (next : P)
    (accs : List Access) (eff : List Effect) :
    applyControl env m st f callers (.atomicEnd next) accs eff =
      .next (after.setStrand { st with
          holding := [], readOnly := false
          frames := { f with point := next } :: callers, pending := pend ++ st.pending })
        (eff ++ st.holding.map Effect.handleEnd) ∧
    (st.holding.map Effect.handleEnd).Nodup ∧
    ∀ i, Effect.handleEnd i ∈ st.holding.map Effect.handleEnd ↔ i ∈ os := by
  refine ⟨by simp only [applyControl, finished], ?_⟩
  rw [held]
  obtain ⟨distinct, same, _⟩ := atomicChoice_holds selected header
  constructor
  · exact List.pairwise_map.mpr (distinct.imp fun ne eq => ne (Effect.handleEnd.inj eq))
  · intro i
    rw [← same i]
    simp

/-- Symbolic declarations retain written order and multiplicity. In
particular a duplicate object still gets two state roots on the edge. -/
theorem stateBinds_order {σ : StateSetting} (sp : SourceStateParams σ) (rd : ActReads σ)
    (nm : Nat → String → String) {ts : List ((Tree × String × String) × Nat)} {acts : List (Act σ)}
    (read : stateBinds sp rd nm ts = some acts) :
    (acts.filterMap fun
      | .declare x root _ _ => some (x, root)
      | _ => none) = ts.map (·.1.2) := by
  induction ts generalizing acts with
  | nil =>
    simp only [stateBinds, Option.some.injEq] at read
    subst acts
    rfl
  | cons t rest ih =>
    rcases t with ⟨⟨target, x, binder⟩, i⟩
    simp only [stateBinds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨_, _, _, _, _, _, tail, ht, rfl⟩ := read
    exact congrArg ((x, binder) :: ·) (ih ht)

/-- The old failure is impossible even for an incomplete reader. -/
theorem atomicChoice_noBesideError (prm : RowParams) (source : Source) (pt : SourcePt) (n : Nat) :
    atomicChoice prm source pt n ≠
      .error "an atomic statement that may write a settled state beside its target" := by
  intro err
  unfold atomicChoice at err
  dsimp only at err
  repeat' split at err
  all_goals first | (cases err; done) | exact absurd (Except.error.inj err) (by decide +kernel)

/-- U214 cannot occur at a reached step, even before excluding waiting
members. This uses only the source judgments and the row reader laws. -/
theorem noSettledBesideStop (accepts : R.Accepts src) (sites : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {m : Machine SourcePt} (reach : Reaches (R.code src) env (R.startOf src start) m)
    (formed : start.Formed) (s : StrandId) :
    stepStrand (R.code src) env m s ≠
      .stop (.stuck "an atomic statement that may write a settled state beside its target") := by
  intro stuck
  let c := R.started src start formed
  have rows := siteCode_rowsSettle (c := c) (sourceJudged accepts) sites (sitesFollow_of_formed sites) texts once
  have run : Reaches c env (Machine.start c) m := (reaches_started (c := c)).mpr reach
  change stepStrand c.code env m s = _ at stuck
  rw [← stepStrand_started c] at stuck
  exact (SourceStops.fine rows run (fun eq => absurd eq (by decide +kernel)) stuck).1 (by decide +kernel)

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
      (own.walks free) (own.starts free) own.waits (own.contents accepts free) (own.types free) own.literals reach stuck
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
      (own.walks free) (own.starts free) own.waits (own.contents accepts free) (own.types free) own.literals (own.headers free)
      own.named
      (SiteCode.rowAt_guardReads (c := R.code src) (sourceJudged accepts) texts) reach stuck
  · exact (launched never).guards free m s why reach stuck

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
