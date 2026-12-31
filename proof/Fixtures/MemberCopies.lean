import Fixtures.MemberProbe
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

def traceOf (c : Started SiteCode) (pick : Nat → Nat → Nat) :
    Nat → Machine SourcePt → Option (List Turn)
  | 0, _ => none
  | n + 1, m => do
    let choices := strandSteps c taking.unordered m
    let some (y, u) := choices[pick n choices.length]? | return []
    return ⟨m, u, y⟩ :: (← traceOf c pick n u)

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
    (initial := (ledgerAt c env (ms j)).step c.code.base.params c.code.base.source (ms j)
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
    (inputs : CallLocal prog c env r (siteReading c env) ms p)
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
  have call := I.mutable_step R cut end_ tails (M.keeps I.redirects cut end_ facts own7) lt made named history mutable inputs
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
            actor == z && checkEvent code taking.unordered steps m actor a true)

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
      throw <| IO.userError s!"unexpected nested writes {reprStr events} {details c steps m}"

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

#eval show IO Unit from do
  let errors := wrong afterLoop
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c : Started SiteCode := ⟨afterLoop.code, {}, EntryStart.formed_empty⟩
  let some steps := traceOf c (fun _ k => k - 1) fuel (Machine.start c)
    | throw <| IO.userError "loop then call ran out of steps"
  let some last := steps.getLast? | throw <| IO.userError "missing loop steps"
  unless earlierAssignment c steps last.post do
    throw <| IO.userError s!"expected a taken loop then covered assignment and call {details c steps last.post}"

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

def program : Program :=
  { name := "a sibling writes between entry to put and its first access"
    source := programOf (putFn ++ [
      "fn work(a: &Array<u64, 2>, b: &Array<u64, 2>) -> result: unit writes(a), writes(b) {"] ++
      times 2 ["    put(s: &a^[i], v: i);", "    set b^[i] = 7_u64;"] ++
      ["  return unit;", "}", "fn main() -> result: u64 pure {", array "a" 2, array "b" 2,
       "  work(a: &a, b: &b);", "  return 0_u64;", "}"])
    watch := [("a", [0], cells [0, 1]), ("b", [1], cells [7, 7])]
    among := [([0], 1, .loop), ([0, 0, 0], 2, .run)] }

def code : Started SiteCode := ⟨program.code, {}, EntryStart.formed_empty⟩

def waiting (m : Machine SourcePt) (y : StrandId) : Bool :=
  (m.strand? y).any fun st => st.frames.head?.any fun f => f.point.fn == "put"

/-- Prefer a call member up to entry, then its assignment sibling. -/
def pick (m : Machine SourcePt) : StrandId :=
  let ready := (strandSteps code taking.unordered m).map Prod.fst
  let calls := m.members.filter fun (_, k) => isCall code.code m k == some true
  let beside := ready.find? fun z => m.members.any fun (w, l) => z == w && calls.any fun (y, k) =>
    k.origin == l.origin && k.site == l.site && y != z && waiting m y
  let enter := ready.find? fun y => !waiting m y && calls.any fun (z, _) => z == y
  beside.getD (enter.getD (ready.headD []))

def schedule : Nat → Machine SourcePt
  | 0 => Machine.start code
  | n + 1 =>
    let m := schedule n
    (stepBy code taking.unordered m (pick m)).getD m

theorem prefix_run {p : Nat}
    (active : ∀ i, i < p → (stepBy code taking.unordered (schedule i) (pick (schedule i))).isSome = true) :
    RunTo code taking.unordered schedule p := by
  refine ⟨rfl, fun i lt => ⟨.strand (pick (schedule i)), ?_⟩⟩
  obtain ⟨u, step⟩ := Option.isSome_iff_exists.mp (active i lt)
  simp only [stepAt, schedule, step, Option.getD_some]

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

/-- Neither side needs a target access to supply the comparison. -/
/-- For any code, so that nothing unfolds the one at hand. -/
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

def across (start : Machine SourcePt) (g : Frame SourcePt) (y z : StrandId) (i j : Nat) : Bool :=
  let view := code.code.launchView g.point
  let reader := memberReads code.code.base.params code.code.base.source
  (Pending.entriesFor (view.member i).accesses).any fun q => atIndex start y i q &&
    (Pending.entriesFor (view.member j).accesses).any fun d => atIndex start z j d &&
      separatedBy (code.code.same q d) (siteAnswers reader none q d) q d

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
      judgeLoc siteCells (siteAnswers (memberReads code.code.base.params code.code.base.source) none q d)
        (q.loc.mapSyms (siteSide (code.code.same q d) false))
        (d.loc.mapSyms (siteSide (code.code.same q d) true)) = .disjoint := by
  have old : FrameStep.Allocated (ms j) ([], 0) := start_allocated run (Nat.le_of_lt L.begins.lt)
  refine ⟨old, fun h => begun_after run L.begins.begins L.begins.lt h old,
    fun h => begun_after run B.begins.begins B.begins.lt h old, ?_⟩
  simp only [across, List.any_eq_true, Bool.and_eq_true, atIndex, beq_iff_eq,
    Option.isNone_iff_eq_none, separatedBy] at ok
  obtain ⟨q, mq, ⟨⟨pq, cq⟩, vq⟩, d, md, ⟨⟨pd, cd⟩, vd⟩, sep, _⟩ := ok
  refine ⟨q, d, by simp [SitePlace.loc, cq, pq], by simp [SitePlace.loc, cd, pd],
    ?_, ?_, value_of_check run L vq, value_of_check run B vd, sep⟩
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
