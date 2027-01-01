module

public import Whitefoot.SafetyProof.LaunchOrder

/-! # Counts and launch evidence on each history, including after a join -/

@[expose] public section


namespace Kernel.PrefixInduction
open ReadyArrivalsProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T}

abbrev TraceProperty := Machine SourcePt → List (Machine SourcePt) → Prop

/-- The outer bound justifies requests on *other* histories. The inner
induction peels one actual turn, preserving the exact earlier list. -/
theorem walkHistories (X : TraceProperty)
    (initial : Before c env (Histories c env X) (Machine.start c) → X (Machine.start c) [])
    (next : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m →
      X u xs → Before c env (Histories c env X) m → X m (u :: xs))
    {m : Machine SourcePt} {xs} (run : Execution c env (m :: xs)) : X m xs := by
  suffices ∀ bound (z : Machine SourcePt) ys, Execution c env (z :: ys) →
      z.taken < bound → X z ys from this _ m xs run (Nat.lt_succ_self _)
  intro bound
  induction bound with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ bound shorter =>
    have past (z : Machine SourcePt) (limit : z.taken < bound + 1) :
        Before c env (Histories c env X) z := by
      intro a b s reach step rest ys ex
      have lt := StrandSteps.taken_lt reach step
      have le := StrandSteps.taken_le (reach.tail step) rest
      exact shorter a ys ex (by omega)
    intro z ys
    induction ys generalizing z with
    | nil =>
      intro ex limit
      have eq : z = Machine.start c := ex
      subst z
      exact initial (past _ limit)
    | cons u xs ih =>
      intro ex limit
      obtain ⟨⟨s, step⟩, prev⟩ : (∃ s, stepAt c env u s = some z) ∧ Execution c env (u :: xs) := ex
      obtain ⟨ms, path, eq, _⟩ := indexed prev
      have reach : Reaches c env (Machine.start c) u := eq ▸ path.started (Nat.le_refl _)
      exact next u xs s z prev step (ih u prev (Nat.lt_trans (StrandSteps.taken_lt reach step) limit))
        (past z limit)

/-- The two facts needed at a later launch are obtained separately. -/
structure Grounds (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T) : Prop where
  own : SeparatesAsOwn7 c.code J r
  apart : WidenedApartHolds c env J r
  words : WritesSpareWords c env r

def LaunchAt (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop :=
  ∀ f, LaunchingAt c env m f → LaunchFactsHoldAt J r m f

theorem Grounds.atSite (g : Grounds c env J r) {m} (facts : LaunchAt c env J r m) :
    AtLaunch c env J r m :=
  atLaunch_of g.own fun f launch => ⟨facts f launch, g.apart m f launch, g.words m f launch⟩

structure Finished (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop where
  count : HandlesCountedIn m
  order : Ordered m
  facts : LaunchAt c env J r m

/-- X is the evidence specific to this history. Its producer has a count
and order before deriving the current answers and outgoing rows. -/
structure OrderedRules (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (X : TraceProperty) : Prop where
  count : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
    Before c env (Histories c env (fun u ys => X u ys ∧ Prior c env J r u)) m → HandlesCountedIn m
  finish : ∀ m xs, Execution c env (m :: xs) → NoneTaken m →
    Before c env (Histories c env (fun u ys => X u ys ∧ Prior c env J r u)) m →
    HandlesCountedIn m → Ordered m → X m xs
  launch : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → X m xs → Ordered m → LaunchAt c env J r m

variable {X : TraceProperty}

/-- Inputs at the incoming edge of this particular ordered history.
None are required at destinations after permission was taken. -/
structure EdgeFacts (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (m : Machine SourcePt) : Prop where
  cells : CellsStandIn c env r.views (launchDenotes r) m
  waits : WaitsInViewIn c J (viewsAt c r.views m) env m
  rows : RowsStayLocalIn c env m

structure OrderedSites (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (X : TraceProperty) : Prop where
  choice : PermittedLaunches c env J r.views (Machine.start c)
  formed : SitesFormed c.code
  views : ViewsHaveTheirMembers c.code J r.views
  names : ReaderNames c.code.base.params c.code.base.source
  plain : c.start.CallerPlain
  edge : ∀ m u src xs, Execution c env (m :: u :: xs) → stepAt c env u src = some m → NoneTaken m →
    Before c env (Histories c env (fun a ys => X a ys ∧ Prior c env J r a)) m →
    EdgeFacts c env J r m
  own : SeparatesAsOwn7 c.code J r
  apart : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → X m xs → Ordered m →
    ∀ f, LaunchingAt c env m f → WidenedApartHoldsAt J r m f
  words : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → X m xs → Ordered m →
    ∀ f, LaunchingAt c env m f → WritesSpareWordsAt r m f

theorem SiteInputs.orderedSites (h : SiteInputs c env J r) (g : Grounds c env J r) :
    OrderedSites c env J r X := by
  refine ⟨h.choice, h.formed, h.views, h.names, h.plain, ?_, g.own,
    fun m _ _ _ _ _ => g.apart m, fun m _ _ _ _ _ => g.words m⟩
  intro m u src xs ex step _ past
  obtain ⟨_, prev⟩ : (∃ s, stepAt c env u s = some m) ∧ Execution c env (u :: xs) := ex
  obtain ⟨ms, run, eq, _⟩ := indexed prev
  have reach : Reaches c env (Machine.start c) u := eq ▸ run.started (Nat.le_refl _)
  have free := (past u m src reach step (.refl _) xs prev).2.ordered.1
  exact ⟨h.cells u m src reach free step,
    h.waits u m src reach free step (past.project fun _ _ _ a => a.2.counted), h.places u m src reach free step⟩

/-- The nine arguments of JointSteps.race at this edge. Only the final
ordering step consumes the count. Launches precede m strictly. -/
theorem OrderedSites.race (h : OrderedSites c env J r X) {m u src xs}
    (ex : Execution c env (m :: u :: xs)) (step : stepAt c env u src = some m) (none : NoneTaken m)
    (past : Before c env (Histories c env (fun a ys => X a ys ∧ Prior c env J r a)) m)
    : JointInduction.RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m := by
  have here := h.edge m u src xs ex step none past
  obtain ⟨_, prev⟩ : (∃ s, stepAt c env u s = some m) ∧ Execution c env (u :: xs) := ex
  obtain ⟨ms, run, eq, _⟩ := indexed prev
  have reach : Reaches c env (Machine.start c) u := eq ▸ run.started (Nat.le_refl _)
  exact raceInputsAtEdge h.choice h.formed h.views h.names h.plain reach step
    (past.project (K := Prior c env J r) fun _ _ _ a => a.2) here.cells here.waits here.rows

theorem OrderedSites.arrival (h : OrderedSites c env J r X) {m xs}
    (run : Execution c env (m :: xs)) (none : NoneTaken m)
    (past : Before c env (Histories c env (fun a ys => X a ys ∧ Prior c env J r a)) m)
    (count : HandlesCountedIn m) : Ordered m ∧ ∀ s, ¬ MemberWaits c m s := by
  cases xs with
  | nil =>
    have eq : m = Machine.start c := run
    subst m
    refine ⟨⟨start_raceFree _, handlesInOrder_start c⟩, ?_⟩
    rintro s ⟨_, st, _, _, _, _, _, found, member, _⟩
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    cases member
  | cons u ys =>
    have incoming : (∃ s, stepAt c env u s = some m) ∧ Execution c env (u :: ys) := run
    obtain ⟨⟨s, step⟩, prev⟩ := incoming
    obtain ⟨ms, path, eq, _⟩ := indexed prev
    have reach : Reaches c env (Machine.start c) u := eq ▸ path.started (Nat.le_refl _)
    have old := (past u m s reach step (.refl _) ys prev).2
    have inputs := h.race run step none past
    exact ⟨inputs.step reach step old.ordered.1 old.ordered.2
        (past.project fun _ _ _ a => a.2.counted) count,
      membersNeverWait (Started SiteCode) SourcePt Q c env J (viewsAt c r.views m)
        (denotesAt c env (launchDenotes r) m) m inputs.choice (reach.tail step) inputs.sites inputs.localRows⟩

theorem orderedHistoryWithWaits (h : OrderedSites c env J r X)
    (rules : OrderedRules c env J r X) {m xs} (ex : Execution c env (m :: xs)) (none : NoneTaken m) :
    X m xs ∧ Finished c env J r m ∧ ∀ s, ¬ MemberWaits c m s := by
  refine prefixes (fun u ys => X u ys ∧ Finished c env J r u ∧ ∀ s, ¬ MemberWaits c u s) ?_ ex none
  intro z ys run clean past
  have before : Before c env (Histories c env (fun u zs => X u zs ∧ Prior c env J r u)) z := by
    intro u v s reach edge path zs priorRun
    obtain ⟨priorX, done, _⟩ := past u v s reach edge path zs priorRun
    have none : NoneTaken u := fun x mem => clean x (members_of_reaches reach (.step u v z s edge path) mem)
    exact ⟨priorX, none, done.count, done.order, atLaunch_of h.own fun f launch =>
      ⟨done.facts f launch, h.apart u zs priorRun none priorX done.order f launch,
        h.words u zs priorRun none priorX done.order f launch⟩⟩
  have count := rules.count z ys run clean before
  obtain ⟨order, waits⟩ := h.arrival run clean before count
  have now := rules.finish z ys run clean before count order
  exact ⟨now, ⟨count, order, rules.launch z ys run clean now order⟩, waits⟩

theorem orderedHistory (h : OrderedSites c env J r X)
    (rules : OrderedRules c env J r X) {m xs} (ex : Execution c env (m :: xs)) (none : NoneTaken m) :
    X m xs ∧ Finished c env J r m := by
  obtain ⟨now, finished, _⟩ := orderedHistoryWithWaits h rules ex none
  exact ⟨now, finished⟩

/-- The count covers the first taken edge too. Only an already overlapping
source needs additional access coverage, and only a machine after another that
took permission needs the layers of its steps' routes: `layeredOfNone` gives
them before. No callback receives RaceFreeRuns. -/
structure TakenRules (c : Started SiteCode) (env : Env) (J : Judges Q) (r : LaunchReading SourcePt Q T)
    (X : TraceProperty) (K : Machine SourcePt → Prop := fun _ => True) : Prop where
  count : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m → ¬ NoneTaken m →
    (NoneTaken u → X u xs) → Finished c env J r u → Before c env (Finished c env J r) m → HandlesCountedIn m
  cover : ∀ u xs s m, Execution c env (u :: xs) → stepAt c env u s = some m → ¬ NoneTaken u →
    Before c env (Finished c env J r) m → HandlesCountedIn m →
    Before c env K m → CoveredIn (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m
  layered : ∀ m xs, Execution c env (m :: xs) → ¬ Before c env NoneTaken m →
    Before c env (Finished c env J r) m → HandlesCountedIn m →
    RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views m)
      (denotesAt c env (launchDenotes r) m) m) c env m
  launch : ∀ m xs, Execution c env (m :: xs) → ¬ NoneTaken m →
    Before c env (Finished c env J r) m → HandlesCountedIn m → Ordered m → LaunchAt c env J r m

/-- Extend the same induction with evidence required at strict predecessors.
The incoming cover is available even on the first overlapping turn. -/
theorem fullHistoryWith {K : Machine SourcePt → Prop} (h : SiteInputs c env J r) (g : Grounds c env J r)
    (rules : OrderedRules c env J r X) (taken : TakenRules c env J r X K)
    (start : K (Machine.start c))
    (keep : ∀ u z s, Reaches c env (Machine.start c) u → stepAt c env u s = some z →
      Before c env (Finished c env J r) z → Before c env K z → Finished c env J r z →
      CoveredIn (viewsAt c r.views z) (denotesAt c env (launchDenotes r) z) z →
      RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views z)
        (denotesAt c env (launchDenotes r) z) z) c env z → K z)
    {m xs} (ex : Execution c env (m :: xs)) : Finished c env J r m ∧ K m := by
  refine walkHistories (fun z _ => Finished c env J r z ∧ K z) ?_ ?_ ex
  · intro _
    exact ⟨(orderedHistory (h.orderedSites g) rules (m := Machine.start c) (xs := []) rfl
      (by intro x mem; cases mem)).2, start⟩
  intro u ys s z prev edge old past
  have run : Execution c env (z :: u :: ys) :=
    show (∃ t, stepAt c env u t = some z) ∧ Execution c env (u :: ys) from ⟨⟨s, edge⟩, prev⟩
  obtain ⟨ms, path, eq, _⟩ := indexed prev
  have reach : Reaches c env (Machine.start c) u := eq ▸ path.started (Nat.le_refl _)
  have before := past.project (K := Finished c env J r) fun _ _ _ result => result.1
  have earlier := past.project (K := K) fun _ _ _ result => result.2
  by_cases clean : NoneTaken z
  · have done := (orderedHistory (h.orderedSites g) rules run clean).2
    have none : NoneTaken u := fun x mem =>
      clean x (members_of_reaches reach (.step u z z s edge (.refl _)) mem)
    have prior : Before c env NoneTaken z := fun a b src first go way x mem =>
      clean x (members_of_reaches first (.step a b z src go way) mem)
    exact ⟨done, keep u z s reach edge before earlier done (LaunchAccesses.coveredAfterNone reach edge none)
      (layeredOfNone prior (h.places u z s reach old.1.order.1 edge) _ _)⟩
  have count := taken.count u ys s z prev edge clean
    (fun none => (orderedHistory (h.orderedSites g) rules prev none).1) old.1 before
  have cover : CoveredIn (viewsAt c r.views z) (denotesAt c env (launchDenotes r) z) z := by
    by_cases none : NoneTaken u
    · exact LaunchAccesses.coveredAfterNone reach edge none
    exact taken.cover u ys s z prev edge none before count earlier
  have layers : RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c r.views z)
      (denotesAt c env (launchDenotes r) z) z) c env z := by
    by_cases none : Before c env NoneTaken z
    · exact layeredOfNone none (h.places u z s reach old.1.order.1 edge) _ _
    exact taken.layered z _ run none before count
  have order := h.step layers reach edge old.1.order
    (fun _ _ _ a b d => g.atSite (before _ _ _ a b d).facts) cover
    (fun _ _ _ a b d => (before _ _ _ a b d).count) count
  have done : Finished c env J r z := ⟨count, order, taken.launch z _ run clean before count order⟩
  exact ⟨done, keep u z s reach edge before earlier done cover layers⟩

theorem fullHistory (h : SiteInputs c env J r) (g : Grounds c env J r)
    (rules : OrderedRules c env J r X) (taken : TakenRules c env J r X)
    {m xs} (ex : Execution c env (m :: xs)) : Finished c env J r m :=
  (fullHistoryWith h g rules taken trivial (by intros; trivial) ex).1

end Kernel.PrefixInduction
