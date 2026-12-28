import Whitefoot.SafetyProof.Contexts
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.ConcurrencyProof.LaunchAccesses
import Whitefoot.LaunchPrefix
import Whitefoot.SafetyProof.SequentialArrivals

/-! # Race freedom at the end of an execution prefix

A launch used in a denotation precedes the destination strictly, even
when it is the very step into that destination. Site fit and waits also
inspect the destination. The count there comes from arrival, before the
facts of any outgoing launch are needed. -/

namespace Kernel.PrefixInduction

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
theorem sourceLaunch {Ty K : Type} [DecidableEq Ty] [TypeSys Ty] [ContractReads K]
    {prog : Prog Ty K} {real : Realization Ty SourcePt} {ms : Nat → Machine SourcePt} {n : Nat}
    (none : NoneTaken (ms n))
    (inputs : ∀ f, LaunchingAt c env (ms n) f → LaunchFrame.Inputs c env prog real ms n f)
    (words : ∀ f, LaunchingAt c env (ms n) f → WritesSpareWordsAt (siteReading c env) (ms n) f) :
    AtLaunch c env c.code.judges (siteReading c env) (ms n) :=
  atLaunch_of (siteCode_separatesAsOwn7 c env) fun f h =>
    ⟨LaunchFrame.facts none h (inputs f h), siteCode_widenedApart c env _ f h, words f h⟩

/-- Independent source conditions. No field assumes order, the count or
answers for launches throughout an execution. -/
structure SiteInputs (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop where
  choice : PermittedLaunches c env J r.views (Machine.start c)
  formed : SitesFormed c.code
  views : ViewsHaveTheirMembers c.code J r.views
  cells : CellsStandForThemselves c env r.views (launchDenotes r)
  waits : WaitsAreInTheView c env J r.views
  places : RowsNameTheirPlaces (P := SourcePt) c env
  names : ReaderNames c.code.base.params c.code.base.source
  plain : c.start.CallerPlain

def Ordered (m : Machine SourcePt) : Prop := ¬ Race m.trace ∧ HandlesInOrder m

theorem SiteInputs.step (h : SiteInputs c env J r) {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (previous : Ordered u) (past : Before c env (AtLaunch c env J r) m)
    (covered : CoveredIn (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m)
    (counts : Before c env HandlesCountedIn m) (now : HandlesCountedIn m) : Ordered m := by
  have sound := launchesSeparateAt (m := m) (r := r) fun l => (past.atLaunch l).1
  have positions := launchWordsApartAt (m := m) (r := r)
    (fun l => (past.atLaunch l).1) (fun l => (past.atLaunch l).2)
  have fits := siteCode_launchesFitAt h.formed h.views (launchDenotes r)
    (h.cells u m src reach previous.1 edge) positions
  have waits := h.waits u m src reach previous.1 edge
  have rows := h.places u m src reach previous.1 edge
  have tails := firstFramesMakeNoTail c env r.views u m src reach previous.1 edge
  have copies := siteCode_copiesUnnamed (c := c) h.names h.plain h.places u m src reach previous.1 edge
  exact orderStep reach edge previous.1 previous.2 sound
    (LaunchViews.permittedChoice_viewsAt h.choice (reach.tail edge)) (siteCode_startArgsAreValues c.code)
    covered positions ⟨fits, waits⟩ rows tails copies counts now

/-- The conclusion retained from an earlier history. -/
structure Prior (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop where
  none : NoneTaken m
  counted : HandlesCountedIn m
  ordered : Ordered m
  launch : AtLaunch c env J r m

/-- The last edge may itself take permission. Only the count at its
destination has to be supplied in addition to the earlier results. -/
theorem SiteInputs.advance (h : SiteInputs c env J r) {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (edge : stepAt c env u src = some m)
    (past : Before c env (Prior c env J r) m) (now : HandlesCountedIn m) : Ordered m := by
  have old := past u m src reach edge (.refl _)
  exact h.step reach edge old.ordered
    (fun _ _ _ a b d => (past _ _ _ a b d).launch)
    (LaunchAccesses.coveredAfterNone reach edge old.none)
    (fun _ _ _ a b d => (past _ _ _ a b d).counted) now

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
    (arrived : (w.realized src env start received).Arrival m) : Ordered m :=
  h.arrival run past arrived.counted

/-- Where launches run in order, a lawful reading of each execution gives
every count, and only the launch judgments stay with the caller. -/
theorem readerInOrder {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {D B : Type} [Code D B] {xs : List (Machine SourcePt)}
    (h : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (supplied : ∀ z, Reaches (R.started src start received) env (Machine.start (R.started src start received)) z →
      NoneTaken z → SequentialArrivals.Supplied D B (w.realized src env start received) z)
    (launch : ∀ z ys, Execution (R.started src start received) env (z :: ys) → NoneTaken z → Ordered z →
      AtLaunch (R.started src start received) env (R.judges src) (w.launchReading src) z)
    (run : Execution (R.started src start received) env (m :: xs)) (none : NoneTaken m) :
    Prior (R.started src start received) env (R.judges src) (w.launchReading src) m := by
  refine (h.prefixesOrdered (fun _ _ => True) ?_ (fun z ys ex no _ => launch z ys ex no) run none).2
  intro z ys ex no _
  obtain ⟨ms, path, eq, _⟩ := indexed ex
  exact ⟨trivial, (supplied z (eq ▸ path.started (Nat.le_refl _)) no).counted⟩

#print axioms sourceLaunch
#print axioms SiteInputs.prefixesOrdered
#print axioms readerArrival
#print axioms readerInOrder

end Kernel.PrefixInduction
