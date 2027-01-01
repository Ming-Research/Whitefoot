module

public import Whitefoot.SourceSitesFormed
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SafetyProof.RaceInputs
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.LaunchPrefix
public import Whitefoot.SafetyProof.SequentialArrivals
public import Whitefoot.SafetyProof.FirstLayers

/-! # Race freedom at the end of an execution prefix

A launch used in a denotation precedes the destination strictly, even
when it is the very step into that destination. Site fit and waits also
inspect the destination. The count there comes from arrival, before the
facts of any outgoing launch are needed. -/

@[expose] public section


namespace Kernel.PrefixInduction
open ReadyArrivalsProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
    {J : Judges Q} {r : LaunchReading SourcePt Q T} {u m : Machine SourcePt}

/-- The part of a predecessor's evidence that can be read at a site. -/
def AtLaunch (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (u : Machine SourcePt) : Prop :=
  ∀ f, LaunchingAt c env u f →
    LaunchGroundsAt J r u f ∧ WritesSpareWordsAt r u f

/-- The grounds of any reading, from the judge's answers, the comparison of
places a call widens and OWN-7's judgment, each at this machine. -/
theorem atLaunch_of (own : SeparatesAsOwn7 c.code J r)
    (h : ∀ f, LaunchingAt c env u f →
      LaunchFactsHoldAt J r u f ∧ WidenedApartHoldsAt J r u f ∧ WritesSpareWordsAt r u f) :
    AtLaunch c env J r u :=
  fun f launch =>
    have ⟨facts, widened, spared⟩ := h f launch
    ⟨facts.grounds widened (own7_at_launch own u f launch), spared⟩

theorem Before.atLaunch (past : Before c env (AtLaunch c env J r) m)
    {o n f} (launch : Launched c env m o n u f) :
    LaunchGroundsAt J r u f ∧ WritesSpareWordsAt r u f := by
  obtain ⟨st, entries, cells, next, v, site, step, rest⟩ := launch.passed
  exact past u v (.strand st.id) launch.reached step rest f
    ⟨launch.reached, launch.raceFree, st, entries, cells, next, site⟩

/-- The concrete source reading compares the two members with their own
offsets. The launch can be about to take permission. -/
theorem sourceLaunch {history : Machine SourcePt → Ledger} {Ty K : Type} [DecidableEq Ty] [TypeSys Ty] [ContractReads K]
    {prog : Prog Ty K} {real : Realization Ty SourcePt} {ms : Nat → Machine SourcePt} {n : Nat}
    (none : NoneTaken (ms n))
    (inputs : ∀ f, LaunchingAt c env (ms n) f → LaunchFrame.Inputs c env prog real ms n f history)
    (words : ∀ f, LaunchingAt c env (ms n) f → WritesSpareWordsAt (siteReading c env history) (ms n) f) :
    AtLaunch c env c.code.judges (siteReading c env history) (ms n) :=
  atLaunch_of (siteCode_separatesAsOwn7 c env history) fun f h =>
    ⟨LaunchFrame.facts none h (inputs f h), siteCode_widenedApartAt ((inputs f h).parametersAt none h), words f h⟩

/-- Independent source conditions. No field assumes order, the count or
answers for launches throughout an execution. The waits take the count at
the machines before the one they are read at, which an induction on the steps
has there. -/
structure SiteInputs (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop where
  choice : PermittedLaunches c env J r.views (Machine.start c)
  formed : SitesFormed c.code
  views : ViewsHaveTheirMembers c.code J r.views
  cells : CellsStandForThemselves c env r.views (launchDenotes r)
  waits : ∀ u m src, Reaches c env (Machine.start c) u → ¬ Race u.trace → stepAt c env u src = some m →
    Before c env HandlesCountedIn m → WaitsInViewIn c J (viewsAt c r.views m) env m
  places : RowsNameTheirPlaces (P := SourcePt) c env
  names : ReaderNames c.code.base.params c.code.base.source
  plain : c.start.CallerPlain

def Ordered (m : Machine SourcePt) : Prop := ¬ Race m.trace ∧ HandlesInOrder m

/-- The destination is inspected for cells, waits and row locality. Only
strict predecessors supply the judgments at launches. -/
theorem raceInputsFromLaunches {src : StepSource}
    (choice : PermittedLaunches c env J r.views (Machine.start c))
    (formed : SitesFormed c.code) (views : ViewsHaveTheirMembers c.code J r.views)
    (names : ReaderNames c.code.base.params c.code.base.source) (plain : c.start.CallerPlain)
    (cells : CellsStandIn c env r.views (launchDenotes r) m)
    (waits : WaitsInViewIn c J (viewsAt c r.views m) env m)
    (rows : RowsStayLocalIn c env m)
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views m)
      (denotesAt c env (launchDenotes r) m) m) c env m)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (free : ¬ Race u.trace) (past : Before c env (AtLaunch c env J r) m)
    (covered : CoveredThrough c env (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m) :
    JointInduction.RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m := by
  have sound := launchesSeparateAt (m := m) (r := r) fun l => (past.atLaunch l).1
  have positions := launchWordsApartAt (m := m) (r := r)
    (fun l => (past.atLaunch l).1) (fun l => (past.atLaunch l).2)
  have fits := siteCode_launchesFitAt formed views (launchDenotes r)
    cells positions
  have tails := firstFramesMakeNoTail c env r.views u m src reach free edge
  have copies := siteCode_copiesUnnamedIn (c := c) names plain rows
  exact ⟨sound, LaunchViews.permittedChoice_viewsAt choice (reach.tail edge),
    siteCode_startArgsAreValues c.code, covered, positions, ⟨fits, waits⟩, rows, layered, tails, copies⟩

theorem SiteInputs.step (h : SiteInputs c env J r) {src : StepSource}
    (layered : RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views m)
      (denotesAt c env (launchDenotes r) m) m) c env m)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (previous : Ordered u) (past : Before c env (AtLaunch c env J r) m)
    (covered : CoveredThrough c env (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m)
    (counts : Before c env HandlesCountedIn m) (now : HandlesCountedIn m) : Ordered m := by
  have inputs := raceInputsFromLaunches h.choice h.formed h.views h.names h.plain
    (h.cells u m src reach previous.1 edge) (h.waits u m src reach previous.1 edge counts)
    (h.places u m src reach previous.1 edge) layered reach edge previous.1 past covered
  exact inputs.step reach edge previous.1 previous.2 counts now

/-- The conclusion retained from an earlier history. -/
structure Prior (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop where
  none : NoneTaken m
  counted : HandlesCountedIn m
  ordered : Ordered m
  launch : AtLaunch c env J r m

/-- Before the first overlap no strict predecessor has a taken
member. At the edge itself the newly launched members have yet to run. -/
theorem coveredAtFirstEdge {V : Views Q} {den : Denotes Q} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env NoneTaken m) : CoveredThrough c env V den m := by
  have now : CoveredIn V den m :=
    LaunchAccesses.coveredAfterNone reach edge (past u m src reach edge (.refl _))
  refine ⟨now, Before.inclusive (K := CoveredIn V den) ?_ now⟩
  intro a b s start step path i e x y k _ _ _ mem yes _
  have no := (past a b s start step path).2 (y, k) mem
  exact Bool.noConfusion (no.symm.trans yes)

/-- Assemble the race inputs for the actual edge. The predecessor has
not taken permission. Its destination may have done so, and row locality there
gives the layers of its steps' routes. -/
theorem raceInputsAtEdge {src : StepSource}
    (choice : PermittedLaunches c env J r.views (Machine.start c))
    (formed : SitesFormed c.code) (views : ViewsHaveTheirMembers c.code J r.views)
    (names : ReaderNames c.code.base.params c.code.base.source) (plain : c.start.CallerPlain)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m)
    (cells : CellsStandIn c env r.views (launchDenotes r) m)
    (waits : WaitsInViewIn c J (viewsAt c r.views m) env m)
    (rows : RowsStayLocalIn c env m) :
    JointInduction.RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m := by
  exact raceInputsFromLaunches choice formed views names plain cells waits rows
    (layeredOfNone (fun _ _ _ a b d => (past _ _ _ a b d).none) rows _ _) reach edge (past u m src reach edge (.refl _)).ordered.1
    (fun _ _ _ a b d => (past _ _ _ a b d).launch)
    (coveredAtFirstEdge reach edge fun _ _ _ a b d => (past _ _ _ a b d).none)

/-- The reader instance of the joint race stage. Project only race
freedom and launch grounds at strict predecessors. Counts and handle
order are used by the subsequent application of RaceInputs.step. -/
theorem readerRaceInputs {R : Reader} {src : SourceProgram} {permits : HostPermits} {start : EntryStart}
    (w : Witness R) (base : R.TrustedBase permits src env start)
    {source : StepSource} {xs : List (Machine SourcePt)} :
    let c := R.started src start base.entry.2.formed
    let r := w.launchReading src
    let J := R.judges src
    R.sites src = sitesOf (R.params src) (R.source src) →
    ViewsHaveTheirMembers c.code J r.views → ReaderNames (R.params src) (R.source src) →
    Execution c env (m :: u :: xs) → stepAt c env u source = some m → NoneTaken m →
    Before c env (fun z => ¬ Race z.trace ∧ AtLaunch c env J r z) m →
    CellsStandIn c env r.views (launchDenotes r) m →
    WaitsInViewIn c J (viewsAt c r.views m) env m → RowsStayLocalIn c env m →
    JointInduction.RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m :=
  fun sites views names ex step none past cells waits rows => by
    let c := R.started src start base.entry.2.formed
    have formed : SitesFormed (R.code src) := by
      change SitesFormed ⟨(R.code src).base, R.sites src⟩
      rw [sites]
      exact sitesFormed_of_sitesOf (R.code src).base
    obtain ⟨_, _, typed, _⟩ := base.entry.2.typed
    obtain ⟨_, prev⟩ : (∃ s, stepAt c env u s = some m) ∧ Execution c env (u :: xs) := ex
    obtain ⟨ms, run, eq, _⟩ := indexed prev
    have reach : Reaches c env (Machine.start c) u := eq ▸ run.started (Nat.le_refl _)
    exact raceInputsFromLaunches (r := w.launchReading src) (permittedLaunches_started base.choice)
      formed views names typed.callerPlain cells waits rows
      (layeredOfNone (fun a b s first go way => none.before first (.step a b m s go way)) rows _ _) reach step
      (past u m source reach step (.refl _)).1
      (fun _ _ _ a b d => (past _ _ _ a b d).2) (coveredAtFirstEdge reach step fun a b s hr hs rest =>
        none.before hr (.step a b m s hs rest))

/-- Order the incoming edge from an untaken prefix and exclude a waiting
member at its destination, even when this edge first takes permission. -/
theorem orderedAtEdge {src : StepSource}
    (choice : PermittedLaunches c env J r.views (Machine.start c))
    (formed : SitesFormed c.code) (views : ViewsHaveTheirMembers c.code J r.views)
    (names : ReaderNames c.code.base.params c.code.base.source) (plain : c.start.CallerPlain)
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m)
    (cells : CellsStandIn c env r.views (launchDenotes r) m)
    (waits : WaitsInViewIn c J (viewsAt c r.views m) env m)
    (rows : RowsStayLocalIn c env m) (now : HandlesCountedIn m) :
    Ordered m ∧ ∀ s, ¬ MemberWaits c m s := by
  have old := past u m src reach edge (.refl _)
  have inputs := raceInputsAtEdge choice formed views names plain reach edge past cells waits rows
  exact ⟨inputs.step reach edge old.ordered.1 old.ordered.2
      (fun _ _ _ a b d => (past _ _ _ a b d).counted) now,
    membersNeverWait (Started SiteCode) SourcePt Q c env J (viewsAt c r.views m)
      (denotesAt c env (launchDenotes r) m) m inputs.choice (reach.tail edge) inputs.sites inputs.localRows⟩

/-- The last edge may itself take permission. Only the count at its
destination has to be supplied in addition to the earlier results. -/
theorem SiteInputs.advance (h : SiteInputs c env J r) {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m) (now : HandlesCountedIn m) : Ordered m := by
  have free := (past u m src reach edge (.refl _)).ordered.1
  exact (orderedAtEdge h.choice h.formed h.views h.names h.plain reach edge past
    (h.cells u m src reach free edge)
    (h.waits u m src reach free edge fun _ _ _ a b d => (past _ _ _ a b d).counted)
    (h.places u m src reach free edge) now).1

/-- Use the exact incoming edge of the supplied history. -/
theorem SiteInputs.arrival (h : SiteInputs c env J r) {xs : List (Machine SourcePt)}
    (run : Execution c env (m :: xs)) (past : Before c env (Prior c env J r) m)
    (now : HandlesCountedIn m) : Ordered m := by
  cases xs with
  | nil =>
    have start : m = Machine.start c := run
    subst m
    exact ⟨start_raceFree _, handlesInOrder_start c⟩
  | cons a ys =>
    obtain ⟨⟨src, edge⟩, priorRun⟩ : (∃ src, stepAt c env a src = some m) ∧
        Execution c env (a :: ys) := run
    obtain ⟨ms, path, eq, _⟩ := indexed priorRun
    exact h.advance (eq ▸ path.started (Nat.le_refl _)) edge past now

/-- The caller retains any further history-dependent evidence in X.
Arrival precedes the current launch judgments, which feed later steps. -/
theorem SiteInputs.prefixesOrdered (h : SiteInputs c env J r)
    (X : Machine SourcePt → List (Machine SourcePt) → Prop)
    (arrive : ∀ z ys, Execution c env (z :: ys) → NoneTaken z →
      Before c env (Histories c env (fun a zs => X a zs ∧ Prior c env J r a)) z →
      X z ys ∧ HandlesCountedIn z)
    (launch : ∀ z ys, Execution c env (z :: ys) → NoneTaken z → X z ys → Ordered z →
      AtLaunch c env J r z)
    {xs : List (Machine SourcePt)} (run : Execution c env (m :: xs)) (none : NoneTaken m) :
    X m xs ∧ Prior c env J r m := by
  refine prefixes (fun a zs => X a zs ∧ Prior c env J r a) ?_ run none
  intro z ys ex inOrder past
  obtain ⟨x, counted⟩ := arrive z ys ex inOrder past
  have ordered := h.arrival ex (past.project fun _ _ _ result => result.2) counted
  exact ⟨x, inOrder, counted, ordered, launch z ys ex inOrder x ordered⟩

/-- The abstract reader keeps its own judges, targets and views. The count
is the one its ownership proof gives on arrival, an end by the host included. -/
theorem readerArrival {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {xs : List (Machine SourcePt)}
    (h : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (run : Execution (R.started src start received) env (m :: xs))
    (past : Before (R.started src start received) env
      (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) m)
    (arrived : (w.realized src env start received).run.Arrival m) : Ordered m :=
  h.arrival run past arrived.counted

/-- Where launches run in order, the readings of the machine reached and of its
strict predecessors give the counts, and the launch answers of those
predecessors give the order. Each piece of evidence may use the results before
its machine. No later machine is asked for, nor a launch at `m` itself. -/
theorem readerInOrder {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {D B : Type} [Code D B] {xs : List (Machine SourcePt)}
    (h : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (supplied : ∀ z, PassesThrough (R.started src start received) env m z →
      Before (R.started src start received) env
        (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) z →
      SequentialArrivals.Supplied D B (w.realized src env start received) z)
    (launch : Before (R.started src start received) env (fun z =>
      Before (R.started src start received) env
        (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) z →
      Ordered z → AtLaunch (R.started src start received) env (R.judges src) (w.launchReading src) z) m)
    (run : Execution (R.started src start received) env (m :: xs)) (none : NoneTaken m) :
    Before (R.started src start received) env
      (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) m ∧
    HandlesCountedIn m ∧ Ordered m := by
  have past : Before (R.started src start received) env
      (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) m := by
    intro u v s reach edge rest
    obtain ⟨ys, toU⟩ := execution_of_reaches reach
    refine prefixes (fun a _ => ∀ b t, stepAt (R.started src start received) env a t = some b →
      Reaches (R.started src start received) env b m →
      Prior (R.started src start received) env (R.judges src) (w.launchReading src) a) ?_ toU
      (none.before reach (.step u v m s edge rest)) v s edge rest
    intro z zs ex inOrder earlier b t next onward
    obtain ⟨ms, path, eq, _⟩ := indexed ex
    have reached : Reaches (R.started src start received) env (Machine.start (R.started src start received)) z :=
      eq ▸ path.started (Nat.le_refl _)
    have before : Before (R.started src start received) env
        (Prior (R.started src start received) env (R.judges src) (w.launchReading src)) z := by
      intro x y q first go way
      obtain ⟨ws, toX⟩ := execution_of_reaches first
      exact earlier x y q first go way ws toX y q go (way.trans (.step z b m t next onward))
    have counted := (supplied z ⟨reached, .step z b m t next onward⟩ before).counted
    have ordered := h.arrival ex before counted
    exact ⟨inOrder, counted, ordered, launch z b t reached next onward before ordered⟩
  obtain ⟨ms, path, eq, _⟩ := indexed run
  have counted := (supplied m ⟨eq ▸ path.started (Nat.le_refl _), .refl m⟩ past).counted
  exact ⟨past, counted, h.arrival run past counted⟩

#print axioms sourceLaunch
#print axioms SiteInputs.prefixesOrdered
#print axioms readerRaceInputs
#print axioms readerArrival
#print axioms readerInOrder

end Kernel.PrefixInduction
