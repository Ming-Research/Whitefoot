import Whitefoot.StatementCover
import Fixtures.MemberStores
import Whitefoot.CallProof.AccessTurns
import Whitefoot.SourceLaunches
import Whitefoot.Determinism
import Fixtures.MemberOrigins
import Whitefoot.ConcurrencyProof.ReleasePrefix

/-! # Comparing recorded accesses on paths to a common endpoint -/

namespace Probe.AccessComparison

open Kernel Probe.Concurrency Probe.ConcurrencyCounterexamples Probe.MemberOrigins

/-- A program access can be recognized at the endpoint even when the
selected path through its launch has a different last step. -/
example {C P : Type} [Code C P] {c : C} {env : Env} {u v : Machine P} {i : Nat}
    (reach : Reaches c env (Machine.start c) u) (later : Reaches c env u v)
    (seen : i < u.trace.size) (program : u.objectReleaseAt i = false) :
    v.objectReleaseAt i = false := by
  rw [← ChildEvents.releaseAt_reaches reach later seen, program]

-- The handle transfer consumes a binding. The queued cleanup consumes
-- the word itself. At the preceding cut that index does not yet exist.
#guard (afterSteps wordCleanup takeAll (wordRace.dropLast)).any fun before =>
  (afterSteps wordCleanup takeAll wordRace).any fun after =>
    let j := before.trace.size
    !before.objectReleaseAt j && after.objectReleaseAt j &&
    before.trace.toList.zipIdx.any fun (e, i) =>
      e.kind == .access ⟨.consume, v ([], 0) "h", false, false⟩ &&
      !before.objectReleaseAt i && !after.objectReleaseAt i

end Probe.AccessComparison

namespace Probe.AccessComparison

open Kernel Kernel.CallProof

/-- The launch chosen by the endpoint reading and the requested
run agree on the starter even before the child makes an access. -/
example {c : Started SiteCode} {env : Env} {xs : Nat → Machine SourcePt} {p j : Nat}
    {s : Strand SourcePt} {f g : Frame SourcePt} {m : Machine SourcePt}
    {as : List (SourcePt × List (String × Held))} {cs : List Cell} {r : SourcePt}
    {y : StrandId} {k : MemberKey} (I : Kernel.AccessComparison.Inputs c env)
    (run : RunTo c env xs p) (mem : (y, k) ∈ (xs p).members)
    (L : MemberLaunch c env xs p j s f as cs r y k)
    (selected : Launched c env (xs p) k.origin k.site m g) :
    m.strand? s.id = some s ∧ f = g ∧ (xs j).counts k.origin = m.counts k.origin ∧
      Kernel.AccessComparison.Meet c env (xs j) m := by
  obtain ⟨st, entries, cells, next, v, site, first, rest⟩ := selected.passed
  obtain ⟨ys, q, l, z, done, lt, start, after⟩ := path_through selected.reached first rest
  have present : (y, k) ∈ (ys q).members := by rw [done]; exact mem
  obtain ⟨u, t, h, bs, ds, b, R⟩ := member_launched z present L.begins.taken
  have site' : AtSite c (ys l) st g entries cells next := by rw [start]; exact site
  have first' : stepAt c env (ys l) (.strand st.id) = some (ys (l + 1)) := by rw [start, after]; exact first
  obtain ⟨rfl, rfl⟩ := launch_index z lt site' first' R selected.origin (by rw [start]; exact selected.count)
  obtain ⟨actor, frame, count, _, _, meet⟩ :=
    Kernel.AccessComparison.compareLaunches I (siteCode_sitesAnyStore c.code) run z done.symm L R
      (by rw [start]; exact selected.raceFree)
  rw [← start]
  exact ⟨by rw [actor]; exact R.site.1, frame, count, meet⟩

/-- Two numbered runs need not number the writing turn alike. The
event index, even inside a longer block, identifies its input root. -/
example {C P : Type} [Code C P] {c : C} {env : Env}
    (values : StartArgsAreValues c) (guards : GuardsNameNoWord c)
    (rows : RowsNameTheirPlaces c env.unordered)
    {xs ys : Nat → Machine P} {p q t u i : Nat} {e : Event} {a : Access}
    (x : RunTo c env xs p) (y : RunTo c env ys q) (same : xs p = ys q)
    {m : Machine P} {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (last : stepAt c env m s = some (xs p))
    (tx : t < p) (uy : u < q) (ex : AtTurn xs t i e) (ey : AtTurn ys u i e)
    (kind : e.kind = .access a) :
    (xs t).store.root? a.place.root = (ys u).store.root? a.place.root := by
  exact (compareAccessTurns values guards rows x y same reach free last tx uy ex ey kind).root

end Probe.AccessComparison

namespace ArgumentRuns.AccessComparison

open Kernel
open Probe (Pt v statusOwned)
open OwnFixture (full u)
open MemberStores (root same)

def tagged (n : Nat) : Owned := .agg false 1 (.full (full [u n]) .nil)

def leaf := root.below ([0] ++ Layout.slotPath 0)

def twice (done : Row Pt) : Row Pt :=
  .write leaf (.owned (u 2)) (.write leaf (.owned (u 3)) done)

/-- The sibling makes two silent turns, ending its call on the second.
The writer reads the reference and writes the same tagged payload twice. -/
def sibling : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
  [initial (tagged 1), fun _ => .finish (.overlap
    [((1, 0), bound [("r", .ref root)]), ((2, 0), [])] [] (0, 2)), exit],
  [into "r" fun _ => twice (.finish (.ret []))],
  [fun _ => call 3 [] (2, 1), leave],
  [fun _ => goTo (3, 1), leave]], none⟩

def twoWrites (x y : Machine Pt) : Bool :=
  let writes := (stepAccesses x y).filter (·.2.writes)
  writes.map (·.2.place) == [leaf, leaf] &&
    x.store.root? root.root == some (.owned (tagged 1)) &&
    y.store.root? root.root == some (.owned (tagged 3))

def schedules : Option Bool := do
  let run := fun (m : Machine Pt) s => stepAt sibling env m (.strand s)
  let init ← run (Machine.start sibling) []
  let launch ← run init []
  let x ← run launch [1]
  let middle ← run x [1]
  let y ← run middle [1]
  let a ← run x [0]
  let b ← run y [0]
  let mid ← run a [1]
  let last ← run mid [1]
  return stepEvents x middle == [] && stepEvents middle y == [] &&
    decide (x.store ≠ y.store) && x.trace == y.trace && a.trace == b.trace &&
    twoWrites x a && twoWrites y b && same last b

#guard schedules == some true

/-- The last block has two writes and ends the execution. -/
def finalBlock : Option Bool := do
  let code : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
    [initial (tagged 1), fun _ => twice (.finish (.ret [statusOwned 0]))]], none⟩
  let x ← stepAt code env (Machine.start code) (.strand [])
  let y ← stepAt code env x (.strand [])
  return twoWrites x y && y.ended.isSome && (stepAt code env y (.strand [])).isNone

#guard finalBlock == some true

end ArgumentRuns.AccessComparison

namespace Probe.LocalHistory

open Kernel Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {X : Type}
  {row : Machine SourcePt → StrandId → Option X}
  {now : StrandId → Option X} {m : Machine SourcePt}

/-- Retain the supplied statement or callee table along the numbered path. -/
def update (readRow : Machine SourcePt → StrandId → Option X)
    (u : Machine SourcePt) (tab : StrandId → Option X) : StepSource → StrandId → Option X
  | .strand s => stillExecuting tab ((readRow u s).or (tab s)) u s
  | _ => tab

def Log (c : Started SiteCode) (env : Env) (readRow : Machine SourcePt → StrandId → Option X)
    (ms : Nat → Machine SourcePt) (p : Nat) (tab : StrandId → Option X) : Prop :=
  ∃ tables : Nat → StrandId → Option X, tables 0 = (fun _ => none) ∧ tables p = tab ∧
    ∀ i, i < p → ∃ src, stepAt c env (ms i) src = some (ms (i + 1)) ∧
      tables (i + 1) = update readRow (ms i) (tables i) src

def Numbered (c : Started SiteCode) (env : Env) (readRow : Machine SourcePt → StrandId → Option X)
    (u : Machine SourcePt) (tab : StrandId → Option X) : Prop :=
  ∃ ms p, RunTo c env ms p ∧ ms p = u ∧ Log c env readRow ms p tab

theorem push {v : Machine SourcePt} (h : Numbered c env row m now) (src : StepSource)
    (edge : stepAt c env m src = some v) : Numbered c env row v (update row m now src) := by
  obtain ⟨ms, p, run, last, tables, base, done, log⟩ := h
  obtain ⟨ns, ran, final, keep⟩ := appendNumberedStep run last edge
  let next := fun i => if i ≤ p then tables i else update row m now src
  have old : ∀ i ≤ p, next i = tables i := fun i h => ite_eq_left h
  have top : next (p + 1) = update row m now src := ite_eq_right (by omega)
  refine ⟨ns, p + 1, ran, final, next, (old 0 (Nat.zero_le _)).trans base, top, ?_⟩
  intro i lt
  rw [keep i (by omega), old i (by omega)]
  by_cases h : i = p
  · subst i
    rw [top, done, last, final]
    exact ⟨src, edge, rfl⟩
  · rw [keep (i + 1) (by omega), old (i + 1) (by omega)]
    exact log i (by omega)

theorem number (h : FollowedRuns c env row (fun _ => True) (Machine.start c) (fun _ => none) m now) :
    Numbered c env row m now := by
  induction h with
  | refl =>
    exact ⟨fun _ => Machine.start c, 0, ⟨rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩,
      rfl, fun _ _ => none, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | step s _ _ edge ih => exact push ih (.strand s) edge
  | host src _ other edge ih =>
    cases src with
    | strand s => exact (other s rfl).elim
    | host s => exact push ih (.host s) edge
    | terminate => exact push ih .terminate edge

/-- Only the fixed launch needs a race-free predecessor. Both tables end
at the actual input machine, so the same step gives the same occurrence. -/
theorem localOccurrence {ms : Nat → Machine SourcePt} {p t n j : Nat}
    {s y : StrandId} {x : ActId} {a : Access} {k : MemberKey}
    {st g entries cells pc} (I : Kernel.AccessComparison.Inputs c env)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (L : MemberLaunch c env ms p j st g entries cells pc y k)
    (jt : j < t) (free : ¬ Race (ms j).trace)
    (h : FollowedRuns c env row (fun _ => True) (Machine.start c) (fun _ => none) (ms t) now) :
    ∃ ns q l, RunTo c env ns (q + 1) ∧ Log c env row ns q now ∧
      ns q = ms t ∧ ns (q + 1) = ms (t + 1) ∧ MadeAt ns q n s x a ∧
      (∃ es ds r, MemberLaunch c env ns q l st g es ds r y k) ∧
      Kernel.AccessComparison.Meet c env (ns l) (ms j) := by
  obtain ⟨us, q, u, last, log⟩ := number h
  have member := members_of_reaches (run.started L.begins.lt)
    (run.reaches jt (Nat.le_of_lt lt)) L.begins.listed
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨ns, ran, final, keep⟩ := appendNumberedStep u last step
  have same := (keep q (Nat.le_refl q)).trans last
  have pre := ran.before (Nat.le_succ q)
  obtain ⟨l, z, f, es, ds, r, R⟩ := member_launched pre (y := y) (key := k)
    (by rw [same]; exact member) L.begins.taken
  obtain ⟨rfl, rfl, _, _, _, meet⟩ := Kernel.AccessComparison.compareLaunches I
    (siteCode_sitesAnyStore c.code) pre (run.before (Nat.le_of_lt lt)) same R (L.within jt) free
  refine ⟨ns, q, l, ran, ?_, same, final, ?_, ⟨es, ds, r, R⟩, meet⟩
  · obtain ⟨tables, base, done, edges⟩ := log
    refine ⟨tables, base, done, fun i hi => ?_⟩
    rw [keep i (Nat.le_of_lt hi), keep (i + 1) hi]
    exact edges i hi
  · exact ⟨by rw [same, final]; exact made.listed, by rw [same]; exact made.actor⟩

/-- The same event cut survives another turn of this strand, even
when the interval since the cut already contains multiple accesses. -/
theorem moreOnLastStrand {before : Array Event} {src : StepSource} {v : Machine SourcePt}
    (run : Reaches c env (Machine.start c) m) (cut : TraceCut m before src.concerns)
    (edge : stepAt c env m src = some v) : TraceCut v before src.concerns := by
  have pre := prefix_of_reaches run (.step _ _ _ _ edge (.refl _))
  refine ⟨cut.free, cut.initial.trans pre, ?_⟩
  intro i e a low seen kind
  by_cases old : i < m.trace.size
  · exact cut.suffix i e a low ((getElem?_of_prefix pre old).symm.trans seen) kind
  · obtain ⟨_, listed⟩ := event_access (StrandTrace.mem_events (Nat.le_of_not_gt old) seen) kind
    exact (cause run edge listed).1.symm

#print axioms localOccurrence
#print axioms moreOnLastStrand

end Probe.LocalHistory
