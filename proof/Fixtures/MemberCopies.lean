import Whitefoot.CallProof.WrapperInput
import Fixtures.MemberProbe.Programs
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

/-- Identify the statement from the actual member's launch and index.
An iteration containing a call is not itself a call member. -/
def callAt (c : SiteCode) (pt : SourcePt) (index : Nat) : Option Bool := do
  let site ← c.siteAt pt
  if site.form != .run then return false
  let f ← c.base.source.fn? site.fn
  let pos ← site.positions[index]?
  let info ← posInfo f pos
  return c.wholeCall site.fn info.stmt

def isCall (c : SiteCode) (m : Machine SourcePt) (k : MemberKey) : Option Bool := do
  let (_, pt) ← m.launches.find? (fun entry => entry.1 == (k.origin, k.site))
  callAt c pt k.index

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
  obtain ⟨_, selected, _⟩ := entry_root E cov
  simp [rootSel, no_saved empty en.root] at selected

#print axioms noEntries_requires_wrapper

/-- At the call write, use the induction's earlier writes and the
checked iteration, if present. The call's own listing is never an
input. The row reading follows from exclusion at this very access. -/
theorem apply_call (I : MemberInputs c env r c.code.judges (siteReading c env) ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env c.code.judges (siteReading c env) (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c c.code.launchView (ms p)) env (ms p))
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
  have call := I.mutable_step R cut end_ tails lt made named history mutable inputs returns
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
  let base : RunBase := ⟨Place.binding outer "array", false⟩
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

#eval show IO Unit from do
  unless sequenceOK do throw (IO.userError "wrong handback access, binding record or prefix store")

end MemberProbe.ReturnSequence
