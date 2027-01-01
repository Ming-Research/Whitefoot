import Whitefoot.CallProof.WrapperInput
import Fixtures.AskedOffsets
import Fixtures.MemberProbe.Programs
import Fixtures.PendingProgram
import Whitefoot.CallProof.SourceNaming
import Whitefoot.CallProof.MemberFrozen
import Whitefoot.SiteLaunches

/-! # A call beside a mark in each iteration [PAR-1, PAR-4] -/

namespace MemberProbe.CopyCases

open Kernel DerivedSites

def mixed : Program :=
  { name := "an element passed to a call beside a nested mark"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 0_u64;"] ++ times 2 ["    put(s: &a[i], v: i);", "    set s = 7_u64;"] ++
      ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 7)]
    among := [([2], 1, .loop), ([2, 0, 0], 2, .run)] }

theorem callAt_source {c : SiteCode} {g : Frame SourcePt} {xs i hi flag}
    (source : SourceMember c g xs i hi flag) : callAt c g.point i = some flag := by
  cases source with
  | iteration site here loop => simp [callAt, here, loop]
  | statement site here form f fn k pi info =>
    simp [callAt, here, form, fn, List.getElem?_eq_getElem k, info]

open Kernel.CallProof

/-- Keep the actual launch stores and the access indices. Run only
strand steps, as both programs are pure. -/
structure Turn where
  pre : Machine SourcePt
  post : Machine SourcePt
  who : StrandId

def traceWith (c : Started SiteCode) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Machine SourcePt → Option (List Turn)
  | 0, _ => none
  | n + 1, m => do
    let choices := strandSteps c env.unordered m
    let some (y, u) := choices[pick n choices.length]? | return []
    return ⟨m, u, y⟩ :: (← traceWith c env pick n u)

def traceOf (c : Started SiteCode) := traceWith c taking

def starts (steps : List Turn) (y : StrandId) (k : MemberKey) : Option (Turn × Frame SourcePt) := do
  let t ← steps.find? fun t => t.post.members.contains (y, k) && !t.pre.members.contains (y, k)
  let f ← (← t.pre.strand? t.who).frames.head?
  return (t, f)

/-- Follow the member alone until the statement of the listed access. -/
def alone (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) :
    Nat → Machine SourcePt → List (Option Nat) → Machine SourcePt × List (Option Nat)
  | 0, m, seen => (m, seen)
  | n + 1, m, seen =>
    if standsAt y q.fn q.here m then (m, seen)
    else match stepBy c env.solo m y with
      | none => (m, seen)
      | some u => alone c env y q n u (seenAt y q.fn q.offsets u seen)

-- These paths have either no offsets or one read of i.
def offsetOK (c : Started SiteCode) (env : Env) (start : Machine SourcePt)
    (y : StrandId) (q : SitePlace) (i : Nat) : Bool :=
  let r := alone c env y q 24 start (seenAt y q.fn q.offsets start [])
  standsAt y q.fn q.here r.1 && q.offsets.all SiteOffset.isRead &&
    r.2 == q.offsets.map (fun _ => some i)

def reachesWrite (c : Started SiteCode) (env : Env) (pre start : Machine SourcePt)
    (g : Frame SourcePt) (y : StrandId) (q : SitePlace) (i : Nat) (a : Access) : Bool :=
  let path := q.place.duringCall
  !inAtomicBody c.code.base.source g.point && q.current.isNone && offsetOK c env start y q i &&
    path.heldAt siteCells (fun _ => i) (launchStore pre g) g.act &&
    (concretize siteCells (fun _ => i) (launchStore pre g) g.act path).any fun sel =>
      sel.reach.any fun d =>
        (d.renamed (swapOwner g.act (homeIn g.point.inside g.act))).covers a.place

def checkedWrite (c : Started SiteCode) (env : Env) (m pre start : Machine SourcePt)
    (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (a : Access) : Bool :=
  a.writes && !a.place.root.immutableB &&
    (m.members.all fun pair => !(pair.2.origin == k.origin && pair.2.site == k.site) ||
      !ownRootB pair.1 a.place.root) &&
    ((c.code.launchView g.point).member k.index).accesses.any fun u =>
      !u.own && u.use.writes && u.place.any fun q =>
        [0, 1].any fun i => reachesWrite c env pre start g y q i a

/-- `checkedWrite` at one entry of the member's listing, its place and the value
of its offset. -/
def checkedEntry (c : Started SiteCode) (env : Env) (m pre start : Machine SourcePt)
    (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (a : Access) (u : FootAccess SitePlace)
    (q : SitePlace) (i : Nat) : Bool :=
  a.writes && !a.place.root.immutableB &&
    (m.members.all fun pair => !(pair.2.origin == k.origin && pair.2.site == k.site) ||
      !ownRootB pair.1 a.place.root) &&
    (!u.own && u.use.writes && u.place == some q && reachesWrite c env pre start g y q i a)

theorem write_of_entry {c : Started SiteCode} {env : Env} {m pre start : Machine SourcePt}
    {g : Frame SourcePt} {y : StrandId} {k : MemberKey} {a : Access} {u : FootAccess SitePlace} {q : SitePlace} {i : Nat}
    (ok : checkedEntry c env m pre start g y k a u q i = true)
    (mem : u ∈ ((c.code.launchView g.point).member k.index).accesses) (value : i ∈ [0, 1]) :
    checkedWrite c env m pre start g y k a = true := by
  unfold checkedEntry at ok
  obtain ⟨front, entry⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨entry, hit⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨mode, placed⟩ := Bool.and_eq_true_iff.mp entry
  unfold checkedWrite
  refine Bool.and_eq_true_iff.mpr ⟨front, List.any_eq_true.mpr ⟨u, mem, ?_⟩⟩
  refine Bool.and_eq_true_iff.mpr ⟨mode, ?_⟩
  rw [eq_of_beq placed]
  exact List.any_eq_true.mpr ⟨i, value, hit⟩

section
variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {y s : StrandId} {k : MemberKey} {g : Frame SourcePt}
  {st : Strand SourcePt} {xs : List (SourcePt × List (String × Held))} {cs : List Cell}
  {next : SourcePt} {a : Access} {x : ActId}

theorem alone_seen {q : SitePlace} {start : Machine SourcePt} {initial : Ledger} :
    ∀ fuel m seen (L : Ledger), OffsetsSeen c env y q.fn q.offsets start initial m seen L →
      ∃ L', OffsetsSeen c env y q.fn q.offsets start initial (alone c env y q fuel m seen).1
        (alone c env y q fuel m seen).2 L'
  | 0, _, _, _, h => ⟨_, h⟩
  | fuel + 1, m, seen, _, h => by
    unfold alone
    split
    · exact ⟨_, h⟩
    · cases step : stepBy c env.solo m y with
      | none => exact ⟨_, h⟩
      | some u => exact alone_seen fuel u _ _ (.step h step)

theorem value_of_check {q : SitePlace} {i : Nat} (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (ok : offsetOK c env (ms (j + 1)) y q i = true) :
    SiteValue c env (ms j) g k.index q (fun _ => i) := by
  obtain ⟨b, _, starts_, post, pre, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  obtain ⟨_, _, taken, _, _, fresh, mem⟩ := starts_
  rw [pre] at fresh
  rw [post] at mem
  obtain ⟨_, frames⟩ := L.site.2.2.2.1
  have starts' : MemberStarts c env (ms j) g k.index y (ms (j + 1)) :=
    ⟨⟨st, L.site.1, by rw [frames]; rfl, L.begins.begins.step⟩, k, mem, fresh, taken, rfl⟩
  simp only [offsetOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨here, reads⟩, values⟩ := ok
  obtain ⟨L', trace⟩ := alone_seen (c := c) (env := env) (y := y) (q := q) (start := ms (j + 1))
    (initial := (ledgerAt c env (ms j)).step c.code (ms j)
      (.strand g.act.1) (ms (j + 1))) 24 _ _ _ .start
  refine ⟨?_, y, ms (j + 1), _, _, starts', L', trace, here, ?_⟩
  · intro l o get given
    have direct := List.all_eq_true.mp reads o (List.mem_of_getElem? get)
    cases o <;> simp [SiteOffset.isRead, SitePlace.localOffset] at direct given
  · intro l o get _
    rw [memberOffset, ite_eq_left (List.all_eq_true.mp reads o (List.mem_of_getElem? get)), values, List.getElem?_map, get]
    rfl

/-- Interpret the check at the launch on this execution. The new
member supplies the offset run and the launch supplies the store. -/
theorem write_of_check (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (ok : checkedWrite c env (ms p) (ms j) (ms (j + 1)) g y k a = true) :
    ListedAt c.code.launchView (launchDenotes (siteReading c env)) (ms p) (ms j) g y k a := by
  simp only [checkedWrite, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨_, mutable⟩, outside⟩, uses⟩ := ok
  right
  constructor
  · intro z l mem origin site
    have no := List.all_eq_true.mp outside (z, l) mem
    simpa [origin, site, OwnRoot] using no
  rw [ite_eq_right (by simp [mutable])]
  obtain ⟨u, mem, yes⟩ := List.any_eq_true.mp uses
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at yes
  obtain ⟨⟨external, mode⟩, placed⟩ := yes
  refine ⟨u, mem, external, fun _ => mode, .inr (.inl ?_)⟩
  cases eq : u.place with
  | none => simp [eq] at placed
  | some q =>
    rw [eq] at placed
    obtain ⟨i, _, hit⟩ := List.any_eq_true.mp (show [0, 1].any
      (fun i => reachesWrite c env (ms j) (ms (j + 1)) g y q i a) = true from placed)
    simp only [reachesWrite, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hit
    obtain ⟨⟨⟨⟨outsideBody, plain⟩, value⟩, held⟩, selected⟩ := hit
    have store : (siteReading c env).store (ms j) g = launchStore (ms j) g := by
      change siteStore c.code.base.source _ (ms j) g = _
      simp [siteStore, outsideBody]
    cases h : concretize siteCells (fun _ => i) (launchStore (ms j) g) g.act q.place.duringCall with
    | none => simp [h] at selected
    | some sel =>
      rw [h] at selected
      obtain ⟨d, reach, covers⟩ := List.any_eq_true.mp (show sel.reach.any (fun d =>
        (d.renamed (swapOwner g.act (homeIn g.point.inside g.act))).covers a.place) = true from selected)
      refine ⟨q, d.renamed (swapOwner g.act (homeIn g.point.inside g.act)), rfl,
        ⟨⟨u, mem, eq⟩, q.loc, (fun _ => i), rfl, value_of_check run L value, ?_⟩, covers⟩
      rw [show q.loc = .path q.place by simp [SitePlace.loc, plain]]
      refine ⟨⟨?_, rfl⟩, sel, ?_, d, reach, rfl⟩
      · rw [store]; exact held
      · rw [store]; exact h

/-- So the very entry and offset that `nestedInputs` finds give the listing. -/
theorem listed_of_entry {u : FootAccess SitePlace} {q : SitePlace} {i : Nat} (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (mem : u ∈ ((c.code.launchView g.point).member k.index).accesses) (value : i ∈ [0, 1])
    (ok : checkedEntry c env (ms p) (ms j) (ms (j + 1)) g y k a u q i = true) :
    ListedAt c.code.launchView (launchDenotes (siteReading c env)) (ms p) (ms j) g y k a :=
  write_of_check run L (write_of_entry ok mem value)

#print axioms listed_of_entry

/-- Inspect every enclosing layer, including the iteration above a
call. In these programs the callee runs on the call member itself. -/
def checkEvent (c : Started SiteCode) (env : Env) (steps : List Turn) (m : Machine SourcePt)
    (actor : StrandId) (a : Access) (call : Bool) : Bool :=
  a.place.outsideCopies && steps.all fun t => t.post.members.all fun pair =>
    if pair.1.isPrefixOf actor && pair.2.taken && !t.pre.members.contains pair then
      match (t.pre.strand? t.who).bind (·.frames.head?) with
      | none => false
      | some g =>
        callAt c.code g.point pair.2.index == some (call && pair.1 == actor) &&
        (c.code.launchView g.point).permits c.code.judges &&
        checkedWrite c env m t.pre t.post g pair.1 pair.2 a
    else true

/-- The turns being tested are those of the execution under study. -/
def Recorded (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (p : Nat)
    (steps : List Turn) : Prop :=
  ∀ i, i < p → ∀ z, stepBy c env (ms i) z = some (ms (i + 1)) →
    (⟨ms i, ms (i + 1), z⟩ : Turn) ∈ steps

variable {steps : List Turn}

theorem checked_plain {actor call} (ok : checkEvent c env steps (ms p) actor a call = true) :
    ¬ CopyRoot a.place.root := by
  rintro ⟨act, i, root⟩
  have plain := (Bool.and_eq_true_iff.mp ok).1
  have startsWith : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  rw [Place.outsideCopies, root] at plain
  simp [startsWith] at plain

theorem event_at (run : RunTo c env ms p) (recorded : Recorded c env ms p steps)
    (L : MemberLaunch c env ms p j st g xs cs next y k) (under : y <+: s)
    {call : Bool} (ok : checkEvent c env steps (ms p) s a call = true) :
    callAt c.code g.point k.index = some (call && y == s) ∧
    checkedWrite c env (ms p) (ms j) (ms (j + 1)) g y k a = true := by
  have turn := recorded j L.begins.lt st.id L.begins.begins.step
  have test := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ turn) _ L.begins.listed
  obtain ⟨_, _, start, _, pre, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have fresh := start.2.2.2.2.2.1
  rw [pre] at fresh
  obtain ⟨_, frames⟩ := L.site.2.2.2.1
  have pref := List.isPrefixOf_iff_prefix.mpr under
  simp [pref, L.begins.taken, fresh, L.site.1, frames] at test
  exact ⟨test.1.1, test.2⟩

variable {K : Type} [TypeSys String] [ContractReads K] {prog : Prog String K} {r : Realization String SourcePt}

/-- A launch can give a member references to its caller's bindings
without giving it any of a function's saved reference parameters. -/
def noEntries (store : Store) (act : ActId) : Bool :=
  store.roots.all fun (root, _) => match root with
    | .binding owner name => owner != act || !name.startsWith "$in"
    | _ => true

omit [TypeSys String] in
private theorem no_saved {store : Store} {act : ActId}
    (empty : noEntries store act = true) (key : String) :
    store.root? (.binding act (entryName key)) = none := by
  cases h : store.root? (.binding act (entryName key)) with
  | none => rfl
  | some v =>
    have missing := List.all_eq_true.mp empty _ (StrandLocal.mem_of_root? h)
    have saved : (entryName key).startsWith "$in" = true := by
      change ("$in" ++ key).startsWith "$in" = true
      rw [String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [saved] at missing

omit [TypeSys String] in
/-- A binding in an older activation also excludes the function branch.
No equality between its owner and the launching frame is available. -/
theorem installed_not_function (L : MemberLaunch c env ms p j st g xs cs next y k)
    (name : String) (d : ActId)
    (bound : (bindArgs {} (y, 0) (xs[k.index]'L.index).2).root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding d name)))
    (installed : (ms (j + 1)).store.root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding d name)))
    (empty : noEntries (ms (j + 1)).store (y, 0) = true) :
    ¬ FunctionAt c env ms p (y, 0) :=
  fun h => h ⟨j, st.id, st, g, xs, cs, next, L.begins.lt, L.begins.begins, L.site,
    k.index, _, name, d, List.getElem?_eq_getElem L.index, congrArg (fun v => (v, 0)) L.id,
    bound, installed, no_saved empty⟩

#print axioms installed_not_function

omit [TypeSys String] in
theorem outer_input (w : MemberAt) (fn : String) (pos : SPos) (phase : Nat)
    (name : String) (owner : ActId) (outer : (name, owner) ∈ w.outer) :
    let pt := w.next { fn := fn, pos := pos, phase := phase }
    pt.callAct? = none ∧ ("%arg." ++ name, Held.ref (Place.binding owner name)) ∈ w.inputs :=
  ⟨w.next_called _, List.mem_map.mpr ⟨(name, owner), outer, rfl⟩⟩

omit [TypeSys String] in
/-- The loop step in SourceSites uses next with a plain point.
An outer input has the ordinary role even when its name also appears
in the argument list of a sibling call. -/
theorem iteration_input (w : MemberAt) (fn : String) (pos : SPos) (phase : Nat)
    (name : String) (owner : ActId) (outer : (name, owner) ∈ w.outer)
    (home : homeIn g.point.inside g.act name = owner) (bound : w.owner (y, 0) name = owner) :
    let pt := w.next { fn := fn, pos := pos, phase := phase }
    InputRole pt g (y, 0) owner name (swapOwner g.act (homeIn g.point.inside g.act)) ∧ pt.callAct? = none ∧
      ("%arg." ++ name, Held.ref (Place.binding owner name)) ∈ w.inputs := by
  refine ⟨.inr ⟨w, ?_, outer, home, bound, rfl⟩, outer_input w fn pos phase name owner outer⟩
  unfold MemberAt.next
  split <;> rfl

#print axioms iteration_input

omit [TypeSys String] in
/-- Construct the row evidence directly from the launch and operand,
without a Reading or a function row for the wrapper. -/
theorem wrapper_without_entries {Q : Type} {view : LaunchReading SourcePt Q String}
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (empty : noEntries (ms (j + 1)).store (y, 0) = true)
    (route : InstalledRoute c env r view ms j t g y k.index (xs[k.index]'L.index) cs a) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a :=
  L.wrapper_layer run jt lt ordinary (no_saved empty) route

#print axioms wrapper_without_entries

/-- Inspect the induction result before Reading.both. The saved-row
branch must already be unavailable here. -/
theorem wrapper_before_exit (F : Reading prog c r env ms p t n s x a)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (layer : InstalledLayer c r env ms j st g (y, 0) t n s x a) :
    ParentPath prog c r env ms p j t s x g a := by
  have start := L.begins.begins
  have no := F.all.member_body L
  rcases F.climb layer.1 below .self passed (F.over_base layer.1 (passed.under below))
      j st.id st g start L.begins.lt with ⟨function, _⟩ | ⟨supplied, _⟩ |
      ⟨supplied, _⟩ | ⟨_, path⟩
  · exact (layer.not_function start L.begins.lt function).elim
  · exact (no supplied).elim
  · exact (no supplied).elim
  · exact path

#print axioms wrapper_before_exit

/-- Test the first-store requirement independently of the name of
the formal chosen by a proposed realization. -/
theorem noEntries_requires_wrapper (F : Reading prog c r env ms p t n s x a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (empty : noEntries (ms (j + 1)).store (y, 0) = true) :
    PassedTo c env r ms p (y, 0) t a.place →
      InstalledLayer c r env ms j st g (y, 0) t n s x a := by
  intro passed
  rcases F.member ordinary L below passed with wrapper | ⟨row, _⟩
  · exact wrapper
  exfalso
  obtain ⟨q, _, _, _, _, _, _, _, qt, run, _, at_, en, he, _, cov⟩ :=
    row
  obtain ⟨_, _, E⟩ := F.all.entry (Nat.le_trans qt (Nat.le_of_lt F.lt)) run at_ he
  obtain ⟨_, selected, _⟩ := entry_root E passed.unfrozen cov
  simp [rootSel, no_saved empty en.root] at selected

#print axioms noEntries_requires_wrapper

/-- At the call write, use the induction's earlier writes and the
checked iteration, if present. The call's own listing is never an
input. The row reading follows from exclusion at this very access. -/
theorem apply_call (I : MemberInputs c env r c.code.judges (siteReading c env) ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env c.code.judges (siteReading c env) (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c c.code.launchView (ms p)) env (ms p))
    (facts : LaunchFactsHold c env c.code.judges (siteReading c env))
    (own7 : SeparatesAsOwn7 c.code c.code.judges (siteReading c env))
    (M : MixedInputs prog c env r c.code.judges (siteReading c env) ms p)
    (inputs : CallLocal prog c env r (siteReading c env) ms p) (returns : CallReturnsInside prog c env r ms p)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env (siteReading c env) ms p))
    (recorded : Recorded c env ms p steps)
    (ok : checkEvent c env steps (ms p) s a true = true)
    (L : MemberLaunch c env ms p j st g xs cs next y k)
    (early : j < t) (free : ¬ Race (ms j).trace) (actor : y = s)
    (fresh : FreshIn ms j t n y a) :
    Layers c env (siteReading c env) ms p t n s x a ∧
      ListedAt c.code.launchView (launchDenotes (siteReading c env)) (ms p) (ms j) g y k a := by
  have plain := checked_plain ok
  have below : y <+: s := actor ▸ List.prefix_refl _
  obtain ⟨checked, probe⟩ := event_at R.run recorded L below ok
  rw [beq_iff_eq.mpr actor, Bool.and_true] at checked
  simp only [checkedWrite, Bool.and_eq_true, Bool.not_eq_true'] at probe
  have mutable := probe.1.1.2
  have call := I.mutable_step R cut end_ tails (M.keeps cut end_.rows (M.run.launchFacts I.redirects.cells facts) own7) lt made named history mutable inputs returns
  have other : LayerStepAt false prog c env r (siteReading c env) ms p t n s x a := by
    intro i z f entries cells pc v l M _ _ under _ _ _ _
    have listed := write_of_check R.run M (event_at R.run recorded M under ok).2
    exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  obtain ⟨outside, finish⟩ := I.stepAtAccess R cut call (fun h => (plain h).elim) other lt made named history
  have reading : Reading prog c r env ms p t n s x a :=
    ⟨R, lt, made, named, fun i z st f A begins _ _ => outside i z st f A begins,
      fun u m pre v w d prior write program => (history u m pre v w d prior write program).1⟩
  have layers := finish reading
  obtain ⟨flag, form⟩ := sourceMemberAt L.site L.index
  have yes := Option.some.inj ((callAt_source form).symm.trans checked)
  subst flag
  refine ⟨layers, (call _ _ _ _ _ _ _ _ L early free below form plain fresh ?_).2 reading⟩
  intro i z f entries cells pc v l M it clean above _
  exact ⟨a, ov_covers_refl _, (layers _ _ _ _ _ _ _ _ M it clean (ov_prefix_trans above below)).ordinary plain⟩

/-- The assignment and call share j, g and the launch store. Extract
the earlier physical write from the same history the call step uses. -/
theorem earlier_assignment (run : RunTo c env ms p) (recorded : Recorded c env ms p steps)
    (history : EarlierWrites prog c r env ms p t n (Layers c env (siteReading c env) ms p))
    {v l u h w d} (L : MemberLaunch c env ms p j st g xs cs next y k)
    (W : MemberLaunch c env ms p j st g xs cs next v l)
    (call : callAt c.code g.point k.index = some true)
    (ok : checkEvent c env steps (ms p) v d false = true)
    (free : ¬ Race (ms j).trace) (ju : j < u) (ut : u < t)
    (prior : MadeAt ms u h v w d) (named : ¬ OwnRelease (ms u) v d) :
    SourceMember c.code g xs k.index L.index true ∧ SourceMember c.code g xs l.index W.index false ∧
    ListedAt c.code.launchView (launchDenotes (siteReading c env)) (ms p) (ms j) g v l d := by
  obtain ⟨flag, form⟩ := sourceMemberAt L.site L.index
  obtain ⟨other, assignment⟩ := sourceMemberAt W.site W.index
  obtain ⟨no, test⟩ := event_at run recorded W (List.prefix_refl _) ok
  have yes := Option.some.inj ((callAt_source form).symm.trans call)
  have off : other = false := Option.some.inj ((callAt_source assignment).symm.trans no)
  subst flag other
  simp only [checkedWrite, Bool.and_eq_true, Bool.not_eq_true'] at test
  exact ⟨form, assignment, (history u h (.inl ut) v w d prior test.1.1.1 named).2
    _ _ _ _ _ _ _ _ W ju free (List.prefix_refl _) |>.ordinary (checked_plain ok)⟩

#print axioms earlier_assignment
#print axioms apply_call
#print axioms write_of_check

end

def details (c : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) : String := Id.run do
  let mut lines := []
  for (y, k) in m.members do
    if let some (t, g) := starts steps y k then
      let view := c.code.launchView g.point
      let qs := (view.member k.index).accesses.filterMap fun u =>
        if u.use.writes then u.place else none
      let probes := qs.map fun q =>
        (q.here, q.offsets, [0, 1].map fun i => offsetOK c taking.unordered t.post y q i)
      lines := (y, g.point.pos, k.index, view.permits c.code.judges, probes) :: lines
  return reprStr lines

def writesOf (steps : List Turn) (root : Root) : List (StrandId × Access) :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).filter fun (_, a) =>
    a.kind == .write && a.place.root == root

def writes (m : Machine SourcePt) (who : StrandId) (root : Root) : Bool :=
  m.trace.toList.any fun e => e.strand == who && match e.kind with
    | .access a => a.kind == .write && a.place.root == root
    | _ => false

/-- The inner call gets the loop index from its starter and the array from the
enclosing function. One entry of its listing, with one value for the offset,
serves both uses of the write of the array: the launch lists it
(`checkedEntry`), and the input installed for the array is the operand it is at
(`InputOperand`). The result names each part that fails. -/
private def nestedInputs (code : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (a : Access) : List String := Id.run do
  let env := taking.unordered
  let some (turn, g) := starts steps y k | return ["launch"]
  let some st := turn.pre.strand? turn.who | return ["starter"]
  let .ok _ _ (.overlap members _ _) :=
    execRow st.reach (Code.rowAt code g.point g.act) turn.pre.store [] | return ["row"]
  let some (pt, args) := members[k.index]? | return ["member"]
  let some w := pt.inside | return ["role"]
  let top : ActId := ([], 0)
  let arr := binderName "a" [0]
  let idx := binderName "i" [2, 0]
  let child := (y, 0)
  let installed := fun (name : String) (home : ActId) =>
    let slot := Root.binding child ("%arg." ++ name)
    let value := some (Held.ref (Place.binding home name))
    w.outer.lookup name == some home && homeIn g.point.inside g.act name == home &&
    (bindArgs {} child args).root? slot == value && turn.post.store.root? slot == value
  -- What an entry's place selects for the offset `i`, where `name` is at `home`.
  let selection := fun (name : String) (home : ActId) (q : SitePlace) (i : Nat) =>
    let names := swapOwner g.act fun x => if x == name then home else homeIn g.point.inside g.act x
    (concretize siteCells (fun _ => i) (turn.pre.store.renamed names) g.act q.place.duringCall).map
      (MemberSelections.renamed names)
  let covers := fun (sel : Option Sel) => sel.any fun z => (z.accessed a.writes).any (·.covers a.place)
  let operand := fun (name : String) (home : ActId) (q : SitePlace) (i : Nat) =>
    installed name home && q.place.root == .binding name && covers (selection name home q i)
  let listed := fun (u : FootAccess SitePlace) (q : SitePlace) (i : Nat) =>
    checkedEntry code env m turn.pre turn.post g y k a u q i
  let entries := ((code.code.launchView g.point).member k.index).accesses
  let found := entries.zipIdx.flatMap fun (u, e) => match u.place with
    | none => []
    | some q => [0, 1].filterMap fun i => if listed u q i then some (e, u, q, i) else none
  let [(e, u, q, i)] := found | return [s!"{found.length} entries list the write"]
  let other := 1 - i
  let rest := entries.eraseIdx e
  let parts : List (String × Bool) := [
    ("a launch by the iteration", g.act != top && pt.callAct?.isNone && noEntries turn.post.store child),
    ("the offset of this iteration", (turn.pre.members.lookup k.origin).any (·.index == i)),
    ("the operand of the same entry", operand arr top q i),
    -- The starter for the array's home: no such input, and its store has no such array.
    ("the starter as home", !installed arr g.act && !covers (selection arr g.act q i)),
    -- The index's input is installed and the entry selects the element. Only the name differs.
    ("the index for the array", installed idx g.act && covers (selection idx g.act q i) && !operand idx g.act q i),
    -- The other offset selects an element, which is not the one written.
    ("the other element", (selection arr top q other).isSome && !covers (selection arr top q other) &&
      !operand arr top q other && !listed u q other),
    -- No other entry serves either use, and one of them has a place.
    ("another entry", rest.any (·.place.isSome) && rest.all fun v => v.place.all fun p =>
      [0, 1].all fun n => !listed v p n && !operand arr top p n)]
  return parts.filterMap fun (what, ok) => if ok then none else some what

/-- With both sites taken, the assignment writes its own copy and
the inner join writes its starter's copy. The call writes the array.
Only the outer join sends the mark to the original binding. -/
def checkLayers (code : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) : Bool :=
  let c := code.code
  let mark := Root.binding ([], 0) (binderName "s" [1])
  let arr := Root.binding ([], 0) (binderName "a" [0])
  -- The two declarations also launch from the root strand.
  let iterations := m.members.filter fun (_, k) =>
    k.origin.isEmpty && m.launches.any fun (key, pt) =>
      key == (k.origin, k.site) && (c.siteAt pt).any fun site =>
        site.form == .loop && site.first == [2]
  iterations.length == 2 && writes m [] mark && iterations.all fun (y, k) =>
    let children := m.members.filter fun (_, l) => l.origin == y
    let copy := (copyPlace (y, 0) 0).root
    isCall c m k == some false && k.taken && writes m y copy && !writes m y mark &&
      children.length == 2 && children.any (fun (_, l) => l.index == 0) &&
      children.any (fun (_, l) => l.index == 1) && children.all fun (z, l) =>
        let call := l.index == 0
        let target := if call then arr else (copyPlace (z, 0) 0).root
        l.taken && isCall c m l == some call && writes m z target &&
          !writes m z copy && !writes m z mark && ownRootB z target == !call &&
          ownRootB y target == !call &&
          (!call || (writesOf steps arr).any fun (actor, a) =>
            actor == z && checkEvent code taking.unordered steps m actor a true &&
              (nestedInputs code steps m actor l a).isEmpty)

#eval show IO Unit from do
  let errors := wrong mixed
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c : Started SiteCode := ⟨mixed.code, {}, EntryStart.formed_empty⟩
  for pick in picks do
    let some steps := traceOf c pick fuel (Machine.start c)
      | throw <| IO.userError "nested call ran out of steps"
    let some last := steps.getLast? | throw <| IO.userError "missing nested steps"
    let m := last.post
    unless checkLayers c steps m do
      let events := m.trace.toList.filterMap fun e => match e.kind with
        | .access a => if a.writes then some (e.strand, a.place.root) else none
        | _ => none
      let arr := Root.binding ([], 0) (binderName "a" [0])
      let parts := (writesOf steps arr).map fun (y, a) => (y, ((m.members.lookup y).map fun k =>
        nestedInputs c steps m y k a))
      throw <| IO.userError s!"unexpected nested writes {reprStr events} {reprStr parts} {details c steps m}"

/-- The assignment runs first in the last-strand schedule. It writes
a different binding from the one passed to put. -/
def afterLoop : Program :=
  { name := "a call after a taken loop beside an earlier assignment"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {",
      "  let s = 10_u64;", "  let dst = 0_u64;", "  let y = 0_u64;"] ++
      times 4 ["    set s = s +wrap i;"] ++
      ["  put(s: &dst, v: s);", "  set y = s;", "  return dst;", "}"])
    watch := [("s", [0], u64V 16), ("dst", [1], u64V 16), ("y", [2], u64V 16)]
    among := [([3], 1, .loop), ([4], 2, .run)] }

def earlierAssignment (code : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) : Bool := Id.run do
  let c := code.code
  let some (key, pt) := m.launches.find? (fun (_, pt) => pt.pos == [4]) | return false
  let group := m.members.filter fun (_, k) => (k.origin, k.site) == key
  let some (caller, ck) := group.find? (fun (_, k) => k.index == 0) | return false
  let some (writer, wk) := group.find? (fun (_, k) => k.index == 1) | return false
  let some (launch, _) := starts steps caller ck | return false
  let hits := steps.flatMap fun t => (stepAccesses t.pre t.post).filter fun (s, a) =>
    a.kind == .write && (s == caller || s == writer) &&
      (a.place.root == .binding ([], 0) (binderName "dst" [1]) ||
       a.place.root == .binding ([], 0) (binderName "y" [2]))
  let [(z, first), (w, second)] := hits | return false
  return z == writer && w == caller && launch.post.members.contains (writer, wk) &&
    !launch.pre.members.contains (writer, wk) && launchedAs c launch.pre taking ([3], 1, .loop) &&
    (c.launchView pt).permits c.judges &&
    checkEvent code taking.unordered steps m writer first false &&
    checkEvent code taking.unordered steps m caller second true &&
    -- Neither member lists the other's write, and the source form matters.
    !checkEvent code taking.unordered steps m writer second false &&
    !checkEvent code taking.unordered steps m caller first true &&
    !checkEvent code taking.unordered steps m writer first true

/-- Replay the row that entered this particular put. Vary only the
launch evidence for the earlier read, leaving the access fixed. -/
private def readsS (code : Started SiteCode) (before : List Turn) (launch : Turn)
    (caller : ActId) (y : StrandId) (k : MemberKey) (callee : ActId) : Bool := Id.run do
  let name := binderName "s" [0]
  let wrapper := (y, 0)
  let key := Root.binding wrapper ("%arg." ++ name)
  let some starter := launch.pre.strand? launch.who | return false
  let some g := starter.frames.head? | return false
  let .ok _ _ (.overlap entries _ _) :=
    execRow starter.reach (Code.rowAt code g.point g.act) launch.pre.store [] | return false
  let some (point, args) := entries[k.index]? | return false
  unless g.act == caller && point.callAct? == some caller do return false
  let sibling := before.flatMap fun t => (stepAccesses t.pre t.post).zipIdx.filterMap fun ((s, a), n) => do
    guard (s != y && a.kind == .read && a.place == Place.binding caller name)
    let other ← t.pre.members.lookup s
    guard (other.origin == k.origin && other.site == k.site && other.index == 1)
    let st ← t.pre.strand? s
    let f ← st.frames.head?
    let now ← rowStoreBefore code t.pre st f n
    -- The assignment has an installed input too. Installation alone
    -- does not identify the special call wrapper.
    let (entry, inputs) ← entries[other.index]?
    let act := (s, 0)
    let slot := Root.binding act ("%arg." ++ name)
    let .ok _ events _ := execRow st.reach (Code.rowAt code f.point f.act) t.pre.store [] | none
    return other.taken && s == g.origin ++ [(launch.pre.counts g.origin).started + other.index] &&
      st.actor == some act && f.act == act && f.point == entry &&
      entry.inside.isSome && entry.callAct?.isNone &&
      (bindArgs {} act inputs).root? slot == some (Held.ref a.place) &&
      launch.post.store.root? slot == some (Held.ref a.place) && noEntries launch.post.store act &&
      (RowEvent.accesses events)[n]? == some a && now.get? a.place == some (u64V 16) &&
      !WrapperInput.checks entry inputs launch.post.store act caller name f now a &&
      !WrapperInput.checks point args launch.post.store wrapper caller name f now a
  unless sibling == [true] do return false
  let hits := before.flatMap fun t => (stepAccesses t.pre t.post).zipIdx.filterMap fun ((s, a), n) => do
    guard (s == y && a.kind == .read && a.place == Place.binding caller name)
    let st ← t.pre.strand? s
    let f ← st.frames.head?
    let child ← (← t.post.strand? s).frames.head?
    let .ok _ evs (.call ..) := execRow st.reach (Code.rowAt code f.point f.act) t.pre.store []
      | none
    let now ← rowStoreBefore code t.pre st f n
    let matchesRead := fun (store : Store) =>
      WrapperInput.checks point args store wrapper caller name f now a
    let given := launch.post.store
    let wrong := Place.binding caller (binderName "dst" [1])
    return t.who == y && t.pre.members.lookup y == some k && k.index == 0 &&
      st.actor == some wrapper && f.act == wrapper && caller != wrapper &&
      f.point == point && f.point.pos == [4] && f.point.phase == 0 &&
      args.lookup ("%arg." ++ name) == some (Held.ref a.place) &&
      child.act == callee && child.point.fn == "put" &&
      (RowEvent.accesses evs)[n]? == some a && a.place.outsideCopies &&
      now.get? a.place == some (u64V 16) && noEntries t.pre.store wrapper &&
      matchesRead given && !matchesRead (given.setRoot key none) &&
      !matchesRead ((given.setRoot key none).setRoot (.binding wrapper (entryName name)) (some (.ref a.place))) &&
      !WrapperInput.checks point args given wrapper caller name f (now.setRoot key none) a &&
      !matchesRead (given.setRoot key (some (Held.ref wrong)))
  return hits == [true]

/-- Link the wrapper's argument read to the later write through
the saved reference parameter of the function it entered. -/
private def putEntries (code : Started SiteCode) (steps : List Turn) : Bool := Id.run do
  let dst := binderName "dst" [1]
  let place := Place.binding ([], 0) dst
  let hits := steps.zipIdx.flatMap fun (t, i) => (stepAccesses t.pre t.post).zipIdx.filterMap fun ((s, a), n) => do
    guard (a.kind == .write && a.place == place)
    let k ← t.pre.members.lookup s
    let (launch, g) ← starts steps s k
    guard (g.point.pos == [4])
    let st ← t.pre.strand? s
    let f ← st.frames.head?
    let now ← rowStoreBefore code t.pre st f n
    let .ok _ evs _ := execRow st.reach (Code.rowAt code f.point f.act) t.pre.store [] | none
    let wrapper := (s, 0)
    return k.taken && !races t.pre.trace && noEntries launch.post.store wrapper &&
      launch.post.store.root? (.binding wrapper ("%arg." ++ dst)) == some (Held.ref place) &&
      f.act != wrapper && f.point.fn == "put" && st.actor == some f.act &&
      (RowEvent.accesses evs)[n]? == some a && now.get? place == some (u64V 0) &&
      t.post.store.get? place == some (u64V 16) &&
      t.pre.store.root? (.binding f.act (entryName "s")) == some (Held.ref place) &&
      readsS code (steps.take i) launch g.act s k f.act
  return hits == [true]

#eval show IO Unit from do
  let errors := wrong afterLoop
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c : Started SiteCode := ⟨afterLoop.code, {}, EntryStart.formed_empty⟩
  let some steps := traceOf c (fun _ k => k - 1) fuel (Machine.start c)
    | throw <| IO.userError "loop then call ran out of steps"
  let some last := steps.getLast? | throw <| IO.userError "missing loop steps"
  unless earlierAssignment c steps last.post do
    throw <| IO.userError s!"expected a taken loop then covered assignment and call {details c steps last.post}"
  unless putEntries c steps do
    throw <| IO.userError s!"unexpected parameter roots at put {details c steps last.post}"

/-- This control checks every access below every member, including
callee locals and the steps that discard them. -/
def privateTrace (m : Machine SourcePt) : Bool :=
  m.members.all fun pair => m.trace.toList.all fun e =>
    match e.kind with
    | .access a => !pair.1.isPrefixOf e.strand || ownRootB pair.1 a.place.root
    | _ => true

theorem private_calls {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {view : LaunchReading SourcePt Q T} {ms p}
    (run : RunTo c env ms p) (checked : privateTrace (ms p) = true) :
    CallLocal prog c env r view ms p ∧ CallStep prog c env r view ms p := by
  have own : ∀ t n s x a, t < p → MadeAt ms t n s x a →
      ∀ j st g xs cs next y k, MemberLaunch c env ms p j st g xs cs next y k →
      y <+: s → OwnRoot y a.place.root := by
    intro t n s x a lt made j st g xs cs next y k L below
    have member := members_of_reaches (run.started L.begins.lt)
      (run.reaches L.begins.lt (Nat.le_refl _)) L.begins.listed
    obtain ⟨e, mem, kind, strand⟩ := made_event made
    have pre := prefix_of_reaches (run.started lt) (run.reaches lt (Nat.le_refl _))
    have seen := List.all_eq_true.mp (List.all_eq_true.mp checked (y, k) member)
      e (pre.subset (List.mem_of_mem_drop mem))
    have under := List.isPrefixOf_iff_prefix.mpr below
    simpa [kind, strand, under, OwnRoot] using seen
  constructor
  · intro t n s x a lt made _ _ _ j st g xs cs next y k L _ _ below _ _ _ _ outside
    exact False.elim (outside (own t n s x a lt made j st g xs cs next y k L below))
  · intro t n s x a lt made _ _ j st g xs cs next y k L _ _ below _ _ _ _
    have here := own t n s x a lt made j st g xs cs next y k L below
    exact ⟨⟨a, ov_covers_refl _, .inl here⟩, fun _ => .inl here⟩

#print axioms private_calls

def privatePair : Program :=
  { name := "two calls with private parameters"
    source := programOf ["fn keep(v: u64) -> result: unit pure {", "  let t = v;",
      "  return unit;", "}", "fn main() -> result: u64 pure {", "  keep(v: 1_u64);",
      "  keep(v: 2_u64);", "  return 0_u64;", "}"]
    watch := []
    among := [([0], 2, .run)] }

#eval show IO Unit from do
  let errors := wrong privatePair
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c := privatePair.code
  for pick in picks do
    let some (_, _, m) := along c taking.unordered pick (fun _ => true) ⟨[], []⟩ fuel true [] (Machine.start c)
      | throw <| IO.userError "private calls ran out of steps"
    let some (key, pt) := m.launches.find? (fun (_, pt) => pt.fn == "main" && pt.pos == [0])
      | throw <| IO.userError "missing call group"
    let group := m.members.filter fun (_, k) => (k.origin, k.site) == key
    let active := group.all fun (y, k) => k.taken && isCall c m k == some true &&
      m.trace.toList.any fun e => e.strand == y && match e.kind with
        | .access a => a.kind == .read
        | _ => false
    unless group.length == 2 && active && (c.launchView pt).permits c.judges && privateTrace m do
      throw <| IO.userError s!"private calls failed {reprStr (group.length, active,
        (c.launchView pt).permits c.judges, privateTrace m)}"

namespace Pending

def element (name : String) : RPlace String :=
  ⟨.refParam name, [.index arrayCell (.at 0)]⟩

def declares (start : Machine SourcePt) (y : StrandId) (name : String) (i : Nat)
    (q : SitePlace) : Bool :=
  q.place == element name && q.current.isNone && !q.offsets.isEmpty &&
    offsetOK code taking.unordered start y q i

def entriesFor (entries : List (FootAccess SitePlace)) : List SitePlace :=
  entries.filterMap fun u => if !u.own && u.use.cell?.isNone && u.use.writes then u.place else none

def pairOK (start : Machine SourcePt) (y z : StrandId) (i : Nat)
    (call assignment : List (FootAccess SitePlace)) : Bool :=
  (entriesFor call).any fun q => declares start y "a" i q &&
    (entriesFor assignment).any fun d => declares start z "b" i d &&
      rowSeparates program.source q d && decide (code.code.judges.separate q d = .proved)

section
variable {p j i : Nat} {y z : StrandId} {k l : MemberKey} {g : Frame SourcePt}
  {st : Strand SourcePt} {xs : List (SourcePt × List (String × Held))} {cs : List Cell}
  {next : SourcePt}

theorem entry_of_check {q : SitePlace} {name : String}
    (run : RunTo code taking.unordered schedule p)
    (L : MemberLaunch code taking.unordered schedule p j st g xs cs next y k)
    (mem : q ∈ entriesFor ((code.code.launchView g.point).member k.index).accesses)
    (checked : declares (schedule (j + 1)) y name i q = true) :
    (∃ a ∈ ((code.code.launchView g.point).member k.index).accesses,
      a.own = false ∧ a.use.cell? = none ∧ a.use.writes = true ∧ a.place = some q) ∧
    q.loc = .path (element name) ∧ SiteValue code taking.unordered (schedule j) g k.index q (fun _ => i) := by
  unfold entriesFor at mem
  obtain ⟨a, listed, place⟩ := List.mem_filterMap.mp mem
  split at place
  · rename_i test
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at test
    simp only [declares, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
    obtain ⟨⟨⟨path, current⟩, _⟩, offset⟩ := checked
    exact ⟨⟨a, listed, test.1.1, test.1.2, test.2, place⟩,
      by simp [SitePlace.loc, current, path], value_of_check run L offset⟩
  · cases place

/-- Neither side needs a target access to supply the comparison. The statement
is for any code, so that nothing unfolds the one at hand. -/
private theorem compared_sides {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
    {k l : Nat} {q d : SitePlace} {a b : Loc String} {u v : Valuation} (ne : k ≠ l)
    (left : (c.code.launchView g.point).Lists k q) (right : (c.code.launchView g.point).Lists l d)
    (sep : c.code.judges.separate q d = .proved) (qa : q.loc = a) (db : d.loc = b)
    (va : SiteValue c env m g k q u) (vb : SiteValue c env m g l d v) :
    (siteReading c env).Compared c.code.judges m g q d none a b u v :=
  ⟨k, l, ⟨ne, left, right, sep, congrArg some qa, congrArg some db⟩, va, vb⟩

theorem compared_of_check (run : RunTo code taking.unordered schedule p)
    (L : MemberLaunch code taking.unordered schedule p j st g xs cs next y k)
    (B : MemberLaunch code taking.unordered schedule p j st g xs cs next z l)
    (ne : k.index ≠ l.index)
    (ok : pairOK (schedule (j + 1)) y z i
      ((code.code.launchView g.point).member k.index).accesses
      ((code.code.launchView g.point).member l.index).accesses = true) :
    ∃ q d, rowSeparates program.source q d = true ∧
      (siteReading code taking.unordered).Compared code.code.judges (schedule j) g q d none
        (.path (element "a")) (.path (element "b")) (fun _ => i) (fun _ => i) := by
  unfold pairOK at ok
  obtain ⟨q, hq, yes⟩ := List.any_eq_true.mp ok
  obtain ⟨left, more⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨d, hd, both⟩ := List.any_eq_true.mp more
  obtain ⟨first, sep⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨right, row⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨⟨a, ha, _, _, _, pa⟩, qa, va⟩ := entry_of_check run L hq left
  obtain ⟨⟨b, hb, _, _, _, pb⟩, db, vb⟩ := entry_of_check run B hd right
  exact ⟨q, d, row, compared_sides ne ⟨a, ha, pa⟩ ⟨b, hb, pb⟩ (of_decide_eq_true sep) qa db va vb⟩

#print axioms compared_of_check

end

/-- At entry to put, compare the Chapter 9 reading in the member's
activation with the source reading at the home of the saved argument.
The selected element must be the one actually handed to put. -/
def entryGap (m : Machine SourcePt) (g : Frame SourcePt) (i : Nat) (slot : Place) : Bool :=
  let home := homeIn g.point.inside g.act (entryName "a")
  (rootSel m.store g.act (.refParam "a")).isNone &&
    (concretize siteCells (fun _ => i) m.store home (element "a")).any fun
      | .one q => q == slot
      | _ => false

section
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-- No choice of the captured index can repair a missing entry root.
The failure precedes any step of the assignment sibling. -/
theorem entryGap_not_standing {K : Type} {r : Realization String SourcePt}
    {m u : Machine SourcePt} {g : Frame SourcePt} {i n : Nat} {slot : Place}
    {callee : Boundary String K} {args : List CallArg} {act : ActId} {path : CodePath}
    (gap : entryGap m g i slot = true)
    (arg : callee.argument args "s" = some (.ref [path]))
    (resolved : (r.states "work" n).resolve path = some (.path (element "a"))) :
    ¬ PassedPathsStand r m g "work" n callee args u act := by
  have missing : rootSel m.store g.act (.refParam "a") = none :=
    Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp gap).1
  rintro ⟨⟨ch, passed, _⟩, _⟩
  obtain ⟨mem, _, selected, sel, _⟩ := passed "s" [path] arg
  rw [List.mem_singleton.mp mem, Realization.selectedSeen, OverlapAt.selected, resolved] at sel
  change concretize (r.states "work" n).tc (r.val m g) m.store g.act (element "a") = some selected at sel
  unfold concretize at sel
  rw [show (element "a").root = .refParam "a" from rfl, missing] at sel
  cases sel

/-- In particular, the execution premise of the mixed theorem fails
at this call even if the rest of the execution is race-free. -/
theorem entryGap_not_rows {K : Type} [TypeSys String] [ContractReads K]
    {prog : Prog String K} {r : Realization String SourcePt} {p j i n : Nat}
    {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {slot : Place}
    {f : Fn String K} {b : BodyView String} {site : CallSite} {callee : Boundary String K}
    {act : ActId} {path : CodePath} (lt : j < p)
    (start : BeginsAt code taking.unordered (schedule j) s st g (schedule (j + 1)) act)
    (node : AtNode prog r g.point "work" n f b)
    (call : (b.node n).callSite? = some site) (target : boundaryOf prog site.callee = some callee)
    (gap : entryGap (schedule j) g i slot = true)
    (arg : callee.argument site.args "s" = some (.ref [path]))
    (resolved : (r.states "work" n).resolve path = some (.path (element "a"))) :
    ¬ RowPremises prog code r taking.unordered schedule p := by
  intro R
  exact entryGap_not_standing gap arg resolved (R.passed _ _ _ _ _ _ _ _ _ _ _ _ start
    (R.run.reaches lt (Nat.le_refl _)) node call target)

#print axioms entryGap_not_rows
#print axioms entryGap_not_standing

end

/-- Reuse the caller's naming and the captured index when the
assignment has finished. Compare the resulting physical slot. -/
def selectedSlot (g : Frame SourcePt) (before now : Store) (i : Nat) (slot : Place) : Bool :=
  letI := SourceNaming.naming
  let loc := Loc.path (element "a")
  let val : Valuation := fun _ => i
  let targets : Nat × String → Option Sel := fun _ => none
  let viewed := g.recalled before now
  loc.heldAt siteCells val viewed g.act targets && loc.targetHeld siteCells val viewed g.act targets &&
    ((loc.select siteCells val viewed g.act targets).map g.seen).any fun
      | .one q => q == slot
      | _ => false

def entryOf (steps : List Turn) (now : Store) (y : StrandId) (act : ActId) (i : Nat) (slot : Place) : Bool := Id.run do
  let some beginCall := steps.find? (fun t => t.who == y && !waiting t.pre y && waiting t.post y)
    | return false
  let some caller := beginCall.pre.strand? y | return false
  let some g := caller.frames.head? | return false
  let some st := beginCall.post.strand? y | return false
  let some f := st.frames.head? | return false
  let some (.one actual) := rootSel beginCall.post.store f.act (.refParam "s") | return false
  return f.act == act && actual == slot && g.point.fn == "work" && entryGap beginCall.pre g i slot &&
    SourceNaming.home g.point g.act (entryName "a") == g.readAct && g.readAct != g.act &&
    selectedSlot g beginCall.pre.store beginCall.post.store i slot &&
    selectedSlot g beginCall.pre.store now i slot &&
    !selectedSlot g beginCall.pre.store now (1 - i) slot

def pendingAt (steps : List Turn) (t : Turn) : Bool := Id.run do
  let m := t.pre
  let some (y, k) := m.members.find? (fun (y, k) =>
    waiting m y && isCall code.code m k == some true &&
    m.members.any fun (z, l) => z == t.who && l.origin == k.origin && l.site == k.site && z != y)
    | return false
  let some (_, l) := m.members.find? (fun (z, _) => z == t.who) | return false
  let some (launch, g) := starts steps y k | return false
  let some caller := m.strand? y | return false
  let some f := caller.frames.head? | return false
  let some (.one slot) := rootSel m.store f.act (.refParam "s") | return false
  let some (_, a) := (stepAccesses m t.post).find? (fun (z, a) =>
    z == t.who && a.kind == .write && a.place.root == .binding ([], 0) (binderName "b" [1]))
    | return false
  let view := code.code.launchView g.point
  let call := (view.member k.index).accesses
  let assignment := (view.member l.index).accesses
  let some (outer, parent) := m.members.find? (fun (z, _) => z == k.origin) | return false
  let some (_, loop) := starts steps outer parent | return false
  let i := parent.index
  let paired := pairOK launch.post y t.who i
  return parent.taken && k.taken && l.taken && k.index != l.index &&
    (code.code.launchView loop.point).permits code.code.judges && view.permits code.code.judges &&
    entryOf steps t.post.store y f.act i slot &&
    slot.root == .binding ([], 0) (binderName "a" [0]) && waiting t.post y &&
    ((rootSel t.post.store f.act (.refParam "s")).any fun
      | .one q => q == slot
      | _ => false) &&
    !(t.post.trace.toList.any fun e => e.strand == y && match e.kind with
      | .access b => b.place.root == slot.root
      | _ => false) &&
    checkEvent code taking.unordered steps t.post t.who a false &&
    paired call assignment && !paired [] assignment && !paired assignment assignment

def turns : Nat → Machine SourcePt → List Turn
  | 0, _ => []
  | n + 1, m =>
    let y := pick m
    match stepBy code taking.unordered m y with
    | none => []
    | some u => ⟨m, u, y⟩ :: turns n u

#eval show IO Unit from do
  let errors := wrong program
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let steps := turns fuel (Machine.start code)
  let some last := steps.getLast? | throw <| IO.userError "no scheduled steps"
  unless last.post.ended.isSome && program.among.all (launchedAs code.code last.post taking) &&
      (steps.filter (pendingAt steps)).length == 2 do
    throw <| IO.userError s!"expected both pending calls {details code steps last.post}"

/-- Isolate name lookup with explicit sites. The outer caller has a
parameter of the same spelling with a third target. The body rebinds
a to b before either site. This is a machine control, independent of
whether the permission checker derives these sites. -/
def rebound : Program :=
  { name := "saved, current and outer a in a nested member"
    source := programOf (putFn ++ [
      "fn change(a: &Array<u64, 2>, b: &Array<u64, 2>, c: &Array<u64, 2>) -> result: unit writes(b), writes(c) {",
      "  set a = b;"] ++ times 2 ["    put(s: &a^[i], v: i);", "    set c^[i] = 7_u64;"] ++
      ["  return unit;", "}",
       "fn outer(a: &Array<u64, 2>, x: &Array<u64, 2>, y: &Array<u64, 2>) -> result: unit writes(a), writes(y) {",
       "  change(a: x, b: y, c: a);", "  return unit;", "}",
       "fn main() -> result: u64 pure {", array "x" 2, array "y" 2, array "z" 2,
       "  outer(a: &z, x: &x, y: &y);", "  return 0_u64;", "}"])
    watch := [("x", [0], cells [0, 0]), ("y", [1], cells [0, 1]), ("z", [2], cells [7, 7])]
    sites := some [{ fn := "change", first := [1], form := .loop },
      { fn := "change", first := [1, 0, 0], count := 2, outer := [.iteration [1]] }] }

/-- The conditions that fail at one call, by name. -/
def reboundFaults (m : Machine SourcePt) (g : Frame SourcePt) (slot : Place) : List String := Id.run do
  let some root := m.strand? [] | return ["root strand"]
  let some outer := root.frames.find? (fun f => f.point.fn == "outer") | return ["outer frame"]
  -- An ordered member's frame stands on the same strand, at a point of the same function.
  let some owner := root.frames.find? (fun f => f.point.fn == "change" && f.point.memberOf.isNone)
    | return ["function frame"]
  let home := SourceNaming.home g.point g.act
  let rename := swapOwner g.act home
  let saved := entryName "a"
  let x := Place.binding ([], 0) (binderName "x" [0])
  let y := Place.binding ([], 0) (binderName "y" [1])
  let z := Place.binding ([], 0) (binderName "z" [2])
  let viewed := m.store.renamed rename
  let some (.one atEntry) := rootSel viewed g.act (.refParam "a") | return ["saved reference"]
  let some (.ref current _) := viewed.root? (.binding g.act "a") | return ["current reference"]
  let some (.one wrong) := rootSel m.store outer.act (.refParam "a") | return ["outer reference"]
  let checks := [("saved owner", home saved == owner.act), ("one owner", g.readAct == owner.act),
    ("member's own a", home "a" == g.act),
    ("no saved copy", (m.store.root? (.binding g.act saved)).isNone),
    ("saved is x", atEntry.renamed rename == x), ("current is y", current.renamed rename == y),
    ("outer is z", wrong == z && wrong != x && x != y), ("slot is in y", slot.root == y.root),
    ("b selects the slot", [0, 1].any fun i =>
      ((concretize siteCells (fun _ => i) viewed g.act (element "b")).map (MemberSelections.renamed rename)).any fun
        | .one q => q == slot
        | _ => false)]
  return checks.filterMap fun (name, ok) => if ok then none else some name

def reboundCalls (c : Started SiteCode) (env : Env) : Nat → Machine SourcePt → Nat → List String
  | 0, _, _ => ["fuel"]
  | n + 1, m, count => Id.run do
    let some (s, u) := (strandSteps c env m).head?
      | return if m.ended.isSome && count == 2 then [] else [s!"ended after {count} calls"]
    if !waiting m s && waiting u s then
      let some caller := m.strand? s | return ["caller strand"]
      let some g := caller.frames.head? | return ["caller frame"]
      let some callee := u.strand? s | return ["callee strand"]
      let some f := callee.frames.head? | return ["callee frame"]
      let some (.one slot) := rootSel u.store f.act (.refParam "s") | return ["passed slot"]
      match reboundFaults m g slot with
      | [] => return reboundCalls c env n u (count + 1)
      | faults => return faults
    return reboundCalls c env n u count

#eval show IO Unit from do
  let c : Started SiteCode := ⟨rebound.code, {}, EntryStart.formed_empty⟩
  for (order, env) in [("ordered", ({} : Env).unordered), ("taken", taking.unordered)] do
    let faults := reboundCalls c env fuel (Machine.start c) 0
    unless faults.isEmpty do
      throw <| IO.userError s!"{order}: saved a, current a and outer a must name three distinct arrays {faults}"

end Pending

namespace Exterior

def code : Started SiteCode := ⟨mixed.code, {}, EntryStart.formed_empty⟩

def binder := binderName "a" [0]

def arrayPath : RPlace String := ⟨.binding binder, [.index arrayCell (.at 0)]⟩

def atIndex (start : Machine SourcePt) (y : StrandId) (i : Nat) (q : SitePlace) : Bool :=
  q.place == arrayPath && q.current.isNone && offsetOK code taking.unordered start y q i

abbrev reader : SoloReader code.code.base.source := memberReads code.code.base.params code.code.base.source

/-- What the judge answers of two places is true of the indices `i` and `j`, and
no answer comes from a row. -/
def answersTrue (i j : Nat) (q d : SitePlace) : Bool :=
  decide (q.offsets.length ≤ 1) && decide (d.offsets.length ≤ 1) && (code.code.same q d).isEmpty &&
    !rowSeparates code.code.base.source q d && queries.all fun x => told i j q d x || !siteAnswers reader none q d x

def across (start : Machine SourcePt) (g : Frame SourcePt) (y z : StrandId) (i j : Nat) : Bool :=
  let view := code.code.launchView g.point
  (Pending.entriesFor (view.member i).accesses).any fun q => atIndex start y i q &&
    (Pending.entriesFor (view.member j).accesses).any fun d => atIndex start z j d &&
      separatedBy (code.code.same q d) (siteAnswers reader none q d) q d && answersTrue i j q d

/-- The answers the judge has of the element at `i` and the one at `j`. -/
structure Answers (i j : Nat) (ans : Query String → Bool) : Prop where
  holds : ∀ x : Query String, x.isApart = false → ans x = true → ∀ (tc : TypeCells String) (st : Store) (act : ActId),
    x.holds tc (joinSides (fun _ => i) (fun _ => j)) st act = true
  rowless : ∀ x y, ans (.apart x y) = false
  judged : judgeLoc siteCells ans (.path ⟨.binding binder, [.index arrayCell (.at 0)]⟩)
    (.path ⟨.binding binder, [.index arrayCell (.at 1)]⟩) = .disjoint

/-- Check both sides at the common loop launch, including the actual
member that supplies each solo execution of the nested statement. -/
theorem compared {ms p j st g xs cs next y z k l}
    (run : RunTo code taking.unordered ms p)
    (L : MemberLaunch code taking.unordered ms p j st g xs cs next y k)
    (B : MemberLaunch code taking.unordered ms p j st g xs cs next z l)
    (ok : across (ms (j + 1)) g y z k.index l.index = true) :
    FrameStep.Allocated (ms j) ([], 0) ∧
    (¬ BegunFrom code taking.unordered ms p (y, 0) ([], 0)) ∧
    (¬ BegunFrom code taking.unordered ms p (z, 0) ([], 0)) ∧
    ∃ q d, q.loc = .path arrayPath ∧ d.loc = .path arrayPath ∧
      (code.code.launchView g.point).Lists k.index q ∧ (code.code.launchView g.point).Lists l.index d ∧
      SiteValue code taking.unordered (ms j) g k.index q (fun _ => k.index) ∧
      SiteValue code taking.unordered (ms j) g l.index d (fun _ => l.index) ∧
      Answers k.index l.index (siteAnswers reader none q d) := by
  have old : FrameStep.Allocated (ms j) ([], 0) := start_allocated run (Nat.le_of_lt L.begins.lt)
  refine ⟨old, fun h => begun_after run L.begins.begins L.begins.lt h old,
    fun h => begun_after run B.begins.begins B.begins.lt h old, ?_⟩
  simp only [across, List.any_eq_true, Bool.and_eq_true, atIndex, beq_iff_eq,
    Option.isNone_iff_eq_none, separatedBy] at ok
  obtain ⟨q, mq, ⟨⟨pq, cq⟩, vq⟩, d, md, ⟨⟨⟨pd, cd⟩, vd⟩, sep, _⟩, truth⟩ := ok
  have lq : q.loc = .path arrayPath := by simp [SitePlace.loc, cq, pq]
  have ld : d.loc = .path arrayPath := by simp [SitePlace.loc, cd, pd]
  refine ⟨q, d, lq, ld, ?_, ?_, value_of_check run L vq, value_of_check run B vd, ?_⟩
  rotate_left 2
  · unfold answersTrue at truth
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at truth
    obtain ⟨⟨⟨⟨small, small'⟩, same⟩, rowless⟩, all⟩ := truth
    rw [same, lq, ld] at sep
    refine ⟨fun x plain yes tc st act => ?_, fun _ _ => rowless, sep⟩
    have one := List.all_eq_true.mp all x (query_known small small' plain yes)
    rw [yes, Bool.not_true, Bool.or_false] at one
    exact told_holds (fun _ => rfl) (fun _ => rfl) one tc st act
  · obtain ⟨a, mem, ha⟩ := List.mem_filterMap.mp mq
    split at ha
    · exact ⟨a, mem, ha⟩
    · cases ha
  · obtain ⟨a, mem, ha⟩ := List.mem_filterMap.mp md
    split at ha
    · exact ⟨a, mem, ha⟩
    · cases ha

#print axioms compared

def callHome (steps : List Turn) (m : Machine SourcePt) (y : StrandId) : Bool :=
  m.members.any fun (s, k) => k.origin == y && isCall code.code m k == some true &&
    steps.any fun t => t.who == s && Pending.waiting t.post s && !Pending.waiting t.pre s &&
      (t.pre.strand? s).any fun st => st.frames.head?.any fun f =>
        SourceNaming.home f.point f.act binder == ([], 0) && f.act != ([], 0)

def twoIterations (steps : List Turn) (m : Machine SourcePt) : Bool := Id.run do
  let some (key, _) := m.launches.find? (fun (_, pt) =>
    (code.code.siteAt pt).any fun site => site.form == .loop && site.first == [2]) | return false
  let group := m.members.filter fun (_, k) => (k.origin, k.site) == key && k.taken
  let some (y, k) := group.find? (fun (_, k) => k.index == 0) | return false
  let some (z, l) := group.find? (fun (_, k) => k.index == 1) | return false
  let some (turn, g) := starts steps y k | return false
  return turn.post.members.contains (z, l) && !turn.pre.members.contains (z, l) &&
    g.act == ([], 0) && callHome steps m y && callHome steps m z &&
    across turn.post g y z k.index l.index && across turn.post g z y l.index k.index

#eval show IO Unit from do
  let some steps := traceOf code (fun _ _ => 0) fuel (Machine.start code)
    | throw <| IO.userError "missing loop execution"
  let some last := steps.getLast? | throw <| IO.userError "no loop turns"
  unless twoIterations steps last.post do
    throw <| IO.userError s!"external array comparison failed {details code steps last.post}"

end Exterior

end MemberProbe.CopyCases

namespace MemberProbe.ReturnSequence
open Kernel

/-- An inner member returns r to its parent and t to the original
starter. The middle reference names a departing local. The final
binding record has an empty target list and still carries its base. -/
private def sequenceOK : Bool := Id.run do
  let outer : ActId := ([], 0)
  let parent : ActId := ([0], 0)
  let child : ActId := ([0, 0], 0)
  let old := Held.ref (Place.binding outer "old")
  let dest := Place.binding outer "x"
  let base : RunBase := (Place.binding outer "array").run
  let empty := Held.range base []
  let entry := bindArgs (bindArgs (bindArgs {} outer [("t", old)]) parent
    [("r", old), ("s", old)]) child
    [("r", .ref dest), ("s", .ref (Place.binding child "local")), ("t", empty)]
  let owner := fun (key : String) => if key == "t" then outer else parent
  let row : Row Unit := Row.handBackEach child owner ["r", "s", "t"]
  let .ok final events (.ret []) := execRow {} row entry [] | return false
  let [.access r none, .access wr none, .refBind first [p] support,
       .access s none, .access t none, .access wt none, .refBind last [] rangeSupport] := events
    | return false
  let before := fun n => row.storeBefore {} () entry n
  let some pre := before 1 | return false
  let some skipped := before 2 | return false
  let some next := before 3 | return false
  let some write := before 4 | return false
  return [r, wr, s, t, wt] == [HandBack.read child "r", HandBack.write parent "r",
      HandBack.read child "s", HandBack.read child "t", HandBack.write outer "t"] &&
    first == .binding parent "r" && p == dest && support == ⟨none, []⟩ &&
    last == .binding outer "t" && rangeSupport == ⟨some base, []⟩ &&
    pre.root? first == some old && skipped.root? first == some (.ref dest) &&
    next.root? (.binding parent "s") == some old && write.root? last == some old &&
    final.root? first == some (.ref dest) && final.root? last == some empty &&
    final.root? (.binding parent "s") == some old

/-- A member that holds an owned value under a bound name leaves the
receiver's reference and records no write. -/
private def ownedKept : Bool := Id.run do
  let parent : ActId := ([0], 0)
  let child : ActId := ([0, 0], 0)
  let old := Held.ref (Place.binding ([], 0) "old")
  let entry := bindArgs (bindArgs {} parent [("r", old)]) child [("r", .owned (.int 64 false 1))]
  let row : Row Unit := Row.handBackEach child (fun _ => parent) ["r"]
  let .ok final [.access r none] (.ret []) := execRow {} row entry [] | return false
  return r == HandBack.read child "r" && final.root? (.binding parent "r") == some old

#guard ownedKept

#eval show IO Unit from do
  unless sequenceOK do throw (IO.userError "wrong handback access, binding record or prefix store")

end MemberProbe.ReturnSequence
