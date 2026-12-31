import Fixtures.MemberCopies
import Whitefoot.StatementCover
import Whitefoot.CallProof.Launches
import Whitefoot.Delivery
import Whitefoot.Render

/-! # A call that accumulates an outer cell beside another call [PAR-1, PAR-4]

Each iteration adds to `s` through `add` and writes its element through `put`.
[PAR-4] permits the loop, reading the body of `add`. The two calls access disjoint
places, so [PAR-1] permits them too, and `s` is no cell of theirs. With both sites
taken, `add` writes the copy of the iteration that launched it, through the
redirection that iteration has. No entry of the inner launch names the copy. The
entry of `add` covers the access once it is read as one of the cell. -/

namespace MemberProbe.InheritedCopies

open Kernel DerivedSites CopyCases

def addFn : List String :=
  ["fn add(p: &u64, v: u64) -> result: unit writes(p) {", "  set p^ = p^ +wrap v;", "  return unit;", "}"]

def nested : Program :=
  { name := "a call that adds to an outer sum beside a call that writes an element"
    source := programOf (addFn ++ putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 10_u64;"] ++ times 2 ["    add(p: &s, v: i);", "    put(s: &a[i], v: i);"] ++
      ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 11)]
    among := [([2], 1, .loop), ([2, 0, 0], 2, .run)] }

/-- Check the actor's redirection and the starter's entry at the same access. -/
def hits (starter actor : Strand SourcePt) (cell actual : Place) : Bool :=
  cell.outsideCopies && cell.redirectBy actor.reach.redirect == actual &&
    starter.redirect.any fun entry => entry.1.covers cell

def InheritedApart (m : Machine SourcePt) (st : Strand SourcePt) (s : StrandId) (p : Place) : Prop :=
  ∀ z, m.strand? s = some z → ∀ q : Place, q.outsideCopies = true →
    p = q.redirectBy z.reach.redirect → ∀ entry ∈ st.redirect, entry.1.covers q ≠ true

theorem hits_excludes_apart {m : Machine SourcePt} {s : StrandId} {starter actor : Strand SourcePt}
    {cell actual : Place} (look : m.strand? s = some actor) (hit : hits starter actor cell actual = true) :
    ¬ InheritedApart m starter s actual := by
  simp only [hits, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hit
  obtain ⟨⟨plain, eq⟩, entry, mem, covers⟩ := hit
  exact fun apart => apart actor look cell plain eq.symm entry mem covers

/-- A write of a taken whole-call member that lands in a copy the member does
not own: whether the redirection of the starter has the cell the write names,
whether the launch lists the place of the copy, whether it lists the cell, and
whether it lists the cell for the other member. -/
structure Inherited where
  starterHasCell : Bool
  listsCopy : Bool
  listsCell : Bool
  otherListsCell : Bool
  deriving Repr, BEq

structure Sample where
  seen : Inherited
  cell : Place
  iteration : StrandId
  actor : StrandId
  origin : StrandId
  access : Access
  viaStarter : Place
  deriving Repr

def Sample.actual (a : Sample) : Place := a.access.place

def Sample.writeAt (a : Sample) (dest : Place) : Event :=
  { strand := a.actor, origin := a.origin, kind := .access { a.access with place := dest } }

def inherited (c : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) : List Sample :=
  steps.flatMap fun t => (stepEvents t.pre t.post).flatMap fun e =>
    m.members.filterMap fun (y, k) => do
      let .access a := e.kind | none
      let s := e.strand
      guard (a.kind == .write && k.taken && y.isPrefixOf s && isCall c.code m k == some true)
      guard (!a.place.outsideCopies && !ownRootB y a.place.root)
      let (launch, g) ← starts steps y k
      let starter ← launch.pre.strand? launch.who
      let actor ← t.pre.strand? s
      let cell := t.pre.standsFor a.place
      let other ← m.members.find? fun (_, l) => l.origin == k.origin && l.site == k.site && l.index != k.index
      let lists := fun y k a => checkedWrite c taking.unordered m launch.pre launch.post g y k a
      let seen : Inherited :=
        { starterHasCell := hits starter actor cell a.place
          listsCopy := lists y k a
          listsCell := lists y k (t.pre.asCell a)
          otherListsCell := lists other.1 other.2 (t.pre.asCell a) }
      return ⟨seen, cell, launch.who, s, e.origin, a, cell.redirectBy starter.reach.redirect⟩

/-- Matching just the original would also accept exchanging the two copies. -/
def paired (a b : Sample) : Bool :=
  a.cell == b.cell && a.viaStarter == a.actual && b.viaStarter == b.actual &&
    !a.actual.overlaps b.actual && a.actual.overlaps a.viaStarter && b.actual.overlaps b.viaStarter &&
    a.viaStarter != b.actual && b.viaStarter != a.actual

/-- The writes of `inherited` on each schedule. -/
def observed (p : Program) : Except String (List (List Inherited)) := do
  unless (wrong p).isEmpty do throw (reprStr (wrong p))
  let c : Started SiteCode := ⟨p.code, {}, EntryStart.formed_empty⟩
  picks.mapM fun pick => do
    let some steps := traceOf c pick fuel (Machine.start c) | throw "out of steps"
    let some last := steps.getLast? | throw "no step"
    let samples := inherited c steps last.post
    if let [a, b] := samples then
      unless paired a b do throw (reprStr samples)
      unless a.iteration != b.iteration && a.actor != b.actor do throw "expected two iteration calls"
      let first := a.writeAt a.actual
      if conflict #[first, b.writeAt b.actual] 0 1 then throw "distinct copies conflict"
      unless conflict #[first, b.writeAt a.actual] 0 1 do throw "missed sibling writes to one copy"
    return samples.map Sample.seen

/-- Each of the two iterations makes one such write. -/
def expected : List (List Inherited) :=
  picks.map fun _ => List.replicate 2 { starterHasCell := true, listsCopy := false, listsCell := true, otherListsCell := false }

#eval show IO Unit from do
  match observed nested with
  | .error e => throw <| IO.userError e
  | .ok found => unless found == expected do throw <| IO.userError (reprStr found)

-- The control writes an array element beside a mark of the outer cell.
#eval show IO Unit from do
  match observed mixed with
  | .error e => throw <| IO.userError e
  | .ok found => unless found == (picks.map fun _ => []) do throw <| IO.userError (reprStr found)

/-! ## A cell local to the call, and the two sides of a join -/

def localSum : Program :=
  { name := "two calls each combining a local sum"
    source := programOf (["fn work(p: &u64) -> result: unit writes(p) {", "  let s = 0_u64;"] ++
      times 2 ["    set s = s +wrap i;"] ++
      ["  set p^ = s;", "  return unit;", "}", "fn main() -> result: u64 pure {",
       "  let x = 0_u64;", "  let y = 0_u64;", "  work(p: &x);", "  work(p: &y);", "  return x;", "}"])
    watch := [("x", [0], u64V 1), ("y", [1], u64V 1)]
    among := [([2], 2, .run), ([1], 1, .loop)] }

/-- The iteration owns its copy. Only the surrounding call owns the
original. With the statement removed, only that call still covers it. -/
def localWrites (c : SiteCode) (steps : List Turn) : List Bool :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).filterMap fun (z, a) => do
    guard (a.kind == .write && !a.place.outsideCopies)
    let k ← t.pre.members.lookup z
    let y := k.origin
    let outer ← t.pre.members.lookup y
    let p := t.pre.standsFor a.place
    let stands := fun q : SitePlace =>
      if q.place.root == .binding (binderName "s" [0]) then some p else none
    let check := fun w key => accessCoveredTest c stands t.pre w z key
    return k.taken && outer.taken && isCall c t.pre outer == some true &&
      ownRootB z a.place.root && !ownRootB z p.root && ownRootB y p.root &&
      check y outer none a && !check z k none a && check z k (t.pre.ownRow? z z) a

/-- At each inner mark join, read both child copies directly and
write the starter's own copy. They all stand for the same binding. -/
def markJoins (steps : List Turn) : List Bool :=
  steps.filterMap fun t => do
    let st ← t.pre.strand? t.who
    let .joining ids [cl] _ := st.mode | none
    guard (!t.who.isEmpty && st.pending.isEmpty)
    let target := cl.cell.redirectBy st.reach.redirect
    let events := stepAccesses t.pre t.post
    let reads := events.filterMap fun (s, a) =>
      if s == t.who && a.kind == .read then some a.place else none
    let writesHere := events.filterMap fun (s, a) =>
      if s == t.who && a.kind == .write then some a.place else none
    let copies := ids.map fun z => (cl.part 0).copy (z, 0)
    return ids.length == 2 && cl.cell == Place.binding ([], 0) (binderName "s" [1]) &&
      target == copyPlace (t.who, 0) 0 && t.pre.standsFor target == cl.cell &&
      reads == copies && !reads.contains target && writesHere == [target] &&
      copies.all fun p => t.pre.standsFor p == cl.cell

#eval show IO Unit from do
  let errors := wrong localSum
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  for pick in picks do
    let work : Started SiteCode := ⟨localSum.code, {}, EntryStart.formed_empty⟩
    let some sum := traceOf work pick fuel (Machine.start work) | throw <| IO.userError "local sum ran out of steps"
    let checks := localWrites localSum.code sum
    unless checks == List.replicate 4 true do throw <| IO.userError s!"local sum layers {reprStr checks}"
    let c : Started SiteCode := ⟨mixed.code, {}, EntryStart.formed_empty⟩
    let some marks := traceOf c pick fuel (Machine.start c) | throw <| IO.userError "mark joins ran out of steps"
    let some last := marks.getLast? | throw <| IO.userError "missing mixed launch"
    let calls := last.post.members.filterMap fun (y, k) => do
      guard (k.taken && isCall c.code last.post k == some true)
      let (_, g) ← starts marks y k
      let member := (c.code.launchView g.point).member k.index
      return !member.mayWait && ({ member with mayWait := true } : Member SitePlace).barred c.code.judges
    unless calls == [true, true] do throw <| IO.userError "mixed calls must exclude waiting"
    let joins := markJoins marks
    unless joins == [true, true] do throw <| IO.userError s!"inner mark joins {reprStr joins}"

/-- The same iteration writes its own copy twice at distinct statements. -/
def repeated : Program :=
  { name := "two contributions to one copy"
    source := programOf (["fn main() -> result: u64 pure {", "  let s = 0_u64;"] ++
      times 2 ["    set s = s +wrap i;", "    set s = s +wrap 1_u64;"] ++
      ["  return s;", "}"])
    watch := [("s", [0], u64V 3)]
    -- Taking the inner run would allocate two different copies.
    sites := some [{ fn := "main", first := [1], form := .loop }] }

def bothStatements (c : SiteCode) (steps : List Turn) (z : StrandId) : Bool :=
  let writes := steps.flatMap fun t => (stepAccesses t.pre t.post).filterMap fun (s, a) => do
    guard (s == z && a.kind == .write && !a.place.outsideCopies)
    let k ← t.pre.members.lookup z
    let pt ← t.pre.ownRow? z z
    let stands := fun q : SitePlace =>
      if q.place.root == .binding (binderName "s" [0]) then
        some (Place.binding ([], 0) (binderName "s" [0])) else none
    let check := fun at_ => accessCoveredTest c stands t.pre z z k at_ a
    return (a.place, pt, k.taken && check (some pt), check none)
  match writes with
  | [(p, first, ok, _), (q, second, again, missing)] =>
    p == q && first != second && ok && again && !missing
  | _ => false

#eval show IO Unit from do
  let errors := wrong repeated
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c : Started SiteCode := ⟨repeated.code, {}, EntryStart.formed_empty⟩
  for pick in picks do
    let some steps := traceOf c pick fuel (Machine.start c) | throw <| IO.userError "repeated ran out of steps"
    let some last := steps.getLast? | throw <| IO.userError "no repeated step"
    let children := last.post.members.map Prod.fst
    unless children.length == 2 && children.all (bothStatements c.code steps) do
      throw <| IO.userError s!"missing current statement check {reprStr children}"

private def sumLines (before : List String) (condition : String) : List String :=
  ["fn main() -> result: u64 pure {", "  let s = 0_u64;"] ++
    times 2 (before ++ ["    for (j in 0_u64..2_u64) {", "      if " ++ condition ++ " {",
      "        set s = s +wrap 1_u64;", "      }", "    }"]) ++ ["  return s;", "}"]

private def conditionalLines (test : Nat) := sumLines [] s!"j == {test}_u64"

private def guardedLines (reset : Bool) :=
  let before := if reset then ["    if i == 0_u64 {", "      set s = 7_u64;", "    }"] else []
  sumLines before "i == 0_u64"

/-- An inner reduction writes the outer copy even when neither inner
iteration contributes. Only the comparison with j changes. -/
def conditionalSum (test : Nat) : Program :=
  { name := s!"nested sum when j equals {test}"
    source := programOf (conditionalLines test)
    watch := [("s", [0], u64V (if test < 2 then 2 else 0))]
    among := [([1], 1, .loop), ([1, 0, 0], 1, .loop)] }

/-- Both branches are possible at the test. Only iteration zero contributes.
With the extra assignment the outer writes no longer all use one operation. -/
private def guardedSum (reset : Bool) : Program :=
  { name := s!"nested sum guarded by i, reset {reset}"
    source := programOf (guardedLines reset)
    watch := [("s", [0], u64V (if reset then 9 else 2))]
    among := [([1], 1, .loop), ([1, 0, if reset then 1 else 0], 1, .loop)] }

/-- A successful check ends at a machine without a solo successor.
Running out of fuel supplies no evidence. -/
private def skips (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) :
    Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m =>
    !standsAt y q.fn q.here m &&
      match stepBy c env.solo m y with
      | none => true
      | some u => skips c env y q n u

theorem skips_excludes_value {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {k : Nat} {q : SitePlace}
    (allStarts : ∀ y start, MemberStarts c env m g k y start → ∃ n, skips c env y q n start = true)
    (v : Valuation) : ¬ SiteValue c env m g k q v := by
  rintro ⟨_, y, start, u, seen, born, L, path, here, localRead⟩
  have closed : ∃ n, skips c env y q n u = true := by
    clear here localRead
    induction path with
    | start => exact allStarts y start born
    | step _ step ih =>
      obtain ⟨n, ok⟩ := ih
      cases n with
      | zero => cases ok
      | succ n =>
        rw [skips, step] at ok
        exact ⟨n, ((Bool.and_eq_true _ _).mp ok).2⟩
  obtain ⟨n, ok⟩ := closed
  cases n <;> simp [skips, here] at ok

#print axioms skips_excludes_value

/-- Check every possible birth, including another strand with the same
top point. The test intentionally needs no equality of whole machines. -/
private def skipsAll (c : Started SiteCode) (env : Env) (m : Machine SourcePt)
    (g : Frame SourcePt) (k : Nat) (q : SitePlace) (limit : Nat) : Bool :=
  (strandSteps c env m).all fun (s, start) =>
    if ((m.strand? s).bind fun st => st.frames.head?).map (·.point) = some g.point then
      start.members.all fun (y, key) =>
        if (y, key) ∉ m.members ∧ key.taken = true ∧ key.index = k then
          skips c env y q limit start
        else true
    else true

theorem no_value_of_skipsAll {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {k limit : Nat} {q : SitePlace}
    (ok : skipsAll c env m g k q limit = true) (v : Valuation) :
    ¬ SiteValue c env m g k q v := by
  refine skips_excludes_value ?_ v
  intro y start born
  obtain ⟨st, found, top, step⟩ := born.launch
  obtain ⟨key, mem, fresh, taken, index⟩ := born.member
  unfold skipsAll at ok
  have checked := List.all_eq_true.mp ok _ (mem_strandSteps step)
  simp only [found, Option.bind_some, top, Option.map_some, ↓reduceIte] at checked
  have child := List.all_eq_true.mp checked _ mem
  exact ⟨limit, by simpa [fresh, taken, index] using child⟩

#print axioms no_value_of_skipsAll

/-- Before the first step past the requested count, require exactly one
successor among all sources (including host and termination steps). -/
private def beforeLaunch (c : Started SiteCode) (env : Env) (o : StrandId) (n : Nat) :
    Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, _ => none
  | fuel + 1, m =>
    match nextMachines c env m with
    | [u] => if n < (u.counts o).sites then some m else beforeLaunch c env o n fuel u
    | _ => none

private theorem beforeLaunch_eq {c : Started SiteCode} {env : Env} {o : StrandId} {n fuel : Nat}
    {m a b post : Machine SourcePt} {src : StepSource}
    (path : Reaches c env m a) (step : stepAt c env a src = some post)
    (count : (a.counts o).sites = n) (passed : n < (post.counts o).sites)
    (ok : beforeLaunch c env o n fuel m = some b) : b = a := by
  induction path generalizing fuel with
  | refl a =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      have mem := mem_nextMachines step
      unfold beforeLaunch at ok
      split at ok
      · rename_i u single
        rw [single, List.mem_singleton] at mem
        subst u
        simpa [passed] using ok.symm
      · cases ok
  | step m u a s first rest ih =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      have mem := mem_nextMachines first
      unfold beforeLaunch at ok
      split at ok
      · rename_i v single
        rw [single, List.mem_singleton] at mem
        subst v
        have le := CallProof.sites_rise rest o
        rw [count] at le
        rw [ite_eq_right (Nat.not_lt.mpr le)] at ok
        exact ih step count ok
      · cases ok

/-- Even a launch chosen through a different history has this machine
and frame when the complete prefix check succeeds. -/
theorem launch_unique {c : Started SiteCode} {env : Env} {o : StrandId} {n fuel : Nat}
    {m a b pre : Machine SourcePt} {f g : Frame SourcePt}
    (ok : beforeLaunch c env o n fuel (Machine.start c) = some pre)
    (left : Launched c env m o n a f) (right : Launched c env m o n b g) :
    a = b ∧ f = g := by
  have fixed : ∀ x h, Launched c env m o n x h → pre = x := by
    intro x h launch
    obtain ⟨_, _, _, _, _, site, step, _⟩ := launch.passed
    refine beforeLaunch_eq launch.reached step launch.count ?_ ok
    rw [(LaunchViews.launch_recorded site step).sites, launch.origin, ite_eq_left rfl, launch.count]
    exact Nat.lt_succ_self _
  have eq := (fixed a f left).symm.trans (fixed b g right)
  subst b
  obtain ⟨_, _, _, _, _, site, _⟩ := left.passed
  obtain ⟨_, _, _, _, _, site', _⟩ := right.passed
  exact ⟨rfl, (LaunchViews.atSite_unique left.reached site site'
    (left.origin.trans right.origin.symm)).2⟩

#print axioms launch_unique

private def allSkipped (c : Started SiteCode) (env : Env) (pre : Machine SourcePt)
    (f : Frame SourcePt) (index : Nat) (a : Access) (entries : List (FootAccess SitePlace)) :=
  entries.all fun u =>
    if u.own = false ∧ (a.writes = true → u.use.writes = true) then
      match u.place with
      | none => false
      | some q => skipsAll c env pre f index q fuel
    else true

/-- For a mutable external access, rule out every eligible listing at
the statement. A word read needs a valuation even before the extra
joint selection required of a cell. -/
theorem skipped_listings {c : Started SiteCode} {env : Env} {endpoint pre m : Machine SourcePt}
    {f : Frame SourcePt} {y s : StrandId} {k : MemberKey} {pt : Option SourcePt} {a : Access}
    {bound : Nat}
    (prefixCheck : beforeLaunch c env k.origin k.site bound (Machine.start c) = some pre)
    (launch : Launched c env endpoint k.origin k.site pre f)
    (outside : ¬ OwnRoot y (m.standsFor a.place).root)
    (mutable : (m.standsFor a.place).root.immutableB = false)
    (skipped : ∀ x p, c.code.ctxOf? m y = some x → pt = some p →
      allSkipped c env pre f k.index (m.asCell a) (c.code.tells x p) = true) :
    ¬ StatementAccessCovered c.code (denotesAt c env (launchDenotes (siteReading c env)) endpoint)
      m y s k pt a := by
  intro covered
  obtain ⟨x, p, ctx, point, u, mem, _, how⟩ :=
    ((covered.resolve_left outside).2.listed mutable)
  have checks := skipped x p ctx point
  unfold allSkipped at checks
  have ok := List.all_eq_true.mp checks u mem
  rw [ite_eq_left (And.intro how.1 how.2.1)] at ok
  have absent : ∀ b g, Launched c env endpoint k.origin k.site b g →
      ∀ r, u.place = some r → ∀ v, ¬ SiteValue c env b g k.index r v := by
    intro b g selected r listed v
    obtain ⟨rfl, rfl⟩ := launch_unique prefixCheck launch selected
    rw [listed] at ok
    exact no_value_of_skipsAll (limit := fuel) ok v
  rcases how.2.2 with missing | ⟨r, _, listed, ⟨h, _, _, v, _, value, _⟩, _⟩ |
      ⟨_, r, _, listed, ⟨h, _, _, v, _, value, _⟩, _⟩
  · simp [missing] at ok
  · exact absent _ _ h.choose_spec r listed v value
  · exact absent _ _ h.choose_spec r listed v value

#print axioms skipped_listings

/-- Replay the statement tracking from entry for the actual actor of each
inner join. Keep the target read and write separate from child copy reads. -/
private def joinListings (c : Started SiteCode) (env : Env) (steps : List Turn) :=
  steps.zipIdx.filterMap fun (t, i) => do
    let st ← t.pre.strand? t.who
    let .joining _ (_ :: _) _ := st.mode | none
    let k ← t.pre.members.lookup t.who
    guard k.taken
    let (launch, f) ← starts steps t.who k
    let now := (steps.take i).foldl (fun (current : ExecutingStatements) u =>
      current.after t.who u.pre u.who) (fun _ => none)
    let pt ← now.next t.who t.pre t.who
    let x ← c.code.ctxOf? t.pre t.who
    let entries := c.code.tells x pt
    let observations := (memberStepAccesses t.pre t.post t.who).map fun a =>
      let original := t.pre.asCell a
      (a.kind, a.place, original.place, ownRootB t.who original.place.root,
        original.place.root.immutableB, allSkipped c env launch.pre f k.index original entries)
    return (t.who, k.index, pt.pos, entries.length, observations)

def joinWrites (c : Started SiteCode) (env : Env) (steps : List Turn) :
    List (Bool × Bool × List (SPos × Bool × Bool × Bool)) :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).filterMap fun (s, a) => do
    guard (a.kind == .write && !a.place.outsideCopies)
    let st ← t.pre.strand? s
    let .joining .. := st.mode | none
    let k ← t.pre.members.lookup s
    let (launch, g) ← starts steps s k
    let original := t.pre.asCell a
    let writes := ((c.code.launchView g.point).member k.index).accesses.filter fun u => !u.own && u.use.writes
    let positions := writes.filterMap fun u => do
      let q ← u.place
      let (last, _) := CopyCases.alone c env.unordered s q fuel launch.post []
      return (q.here, standsAt s q.fn q.here last, (stepBy c env.unordered.solo last s).isNone,
        skipsAll c env.unordered launch.pre g k.index q fuel)
    let exactCell := original.place == Place.binding ([], 0) (binderName "s" [0]) &&
      a.place == original.place.redirectBy st.redirect && k.taken && !races t.pre.trace &&
      writes.length == positions.length
    return (exactCell, checkedWrite c env.unordered t.post launch.pre launch.post g s k original, positions)

/-- The first pair ends at the first event that makes a prefix race. -/
private def racePairs (tr : Array Event) :=
  (List.range tr.size).flatMap fun j =>
    (List.range j).filterMap fun i => do
      guard (conflict tr i j && !hb tr i j)
      let some ⟨s, .access a, _, _⟩ := tr[i]? | none
      let some ⟨t, .access b, _, _⟩ := tr[j]? | none
      return ((i, s, a), (j, t, b))

private def firstRace (tr : Array Event) : IO String := do
  let some (a, b) := (racePairs tr).head? | do
    if races tr then throw <| IO.userError "race without an access pair"
    return "none"
  let shorter := tr.extract 0 b.1
  let through := tr.extract 0 (b.1 + 1)
  unless !races shorter && races through && conflict through a.1 b.1 &&
      !hb through a.1 b.1 && !hb through b.1 a.1 do
    throw <| IO.userError "inconsistent first racing prefix"
  return s!"{reprStr (a, b)}, clean through length {shorter.size}, race at length {through.size}"

/-- Retain the indices of ordering events and use each access's own pre-step
machine to recover the source binding, before any child activation is dropped. -/
private def sumEvents (steps : List Turn) : List String :=
  steps.flatMap fun t => (stepEvents t.pre t.post).zipIdx.filterMap fun (e, n) => do
    let tag := s!"{t.pre.trace.size + n} {reprStr e.strand}/{reprStr e.origin}"
    match e.kind with
    | .start child => return s!"{tag} starts {reprStr child}"
    | .join child => return s!"{tag} joins {reprStr child}"
    | .access a =>
      let p := t.pre.standsFor a.place
      guard (p == Place.binding ([], 0) (binderName "s" [0]))
      return s!"{tag} {reprStr a.kind} {reprStr a.place} as {reprStr p}"
    | _ => none

private def choices (c : SiteCode) (m : Machine SourcePt) :=
  m.launches.map fun (key, pt) =>
    let taken := m.members.filterMap fun (entry : StrandId × MemberKey) =>
      let (y, k) := entry
      if (k.origin, k.site) == key then some (y, k.index, k.taken) else none
    (key, pt.pos, pt.phase, (c.launchView pt).permits c.judges, taken)

/-- A launch key counts sites in an origin, including sites run in order.
Discover the inner keys again after choosing the outer mode. -/
private def loopKeys (c : SiteCode) (m : Machine SourcePt) (pos : SPos) :=
  m.launches.filterMap fun (key, pt) => do
    let site ← c.siteAt pt
    guard (site.fn == "main" && site.first == pos && site.form == .loop)
    return key

/-- Exercise the reduction of an actual inner site with alternative copy
contents. Distinguish opposite contributions from two untouched copies by
their values before the join, even though both leave the target unchanged. -/
private def reductionControls (t : Turn) : Bool := Id.run do
  let some st := t.pre.strand? t.who | return false
  let .joining [left, right] [cell] _ := st.mode | return false
  let .op .. := cell.family | return false
  let acts := [(left, 0), (right, 0)]
  let x := copyPlace (left, 0) 0
  let y := copyPlace (right, 0) 0
  let target := st.reached cell.cell
  let reads : List Access := [{ kind := .read, place := x }, { kind := .read, place := y }]
  let combined : List Access := [{ kind := .read, place := target }] ++
    reads ++ [{ kind := .write, place := target }]
  let check := fun (cl : Cell) (vx vy : Option Held) (expected : List Access) => Id.run do
    let store := (t.pre.store.setRoot x.root vx).setRoot y.root vy
    let input := { t.pre with store }
    let .ok out := reduceCells input t.who st.reach acts 0 [cl] | return false
    return store.get? x == vx && store.get? y == vy && (store.get? target).isSome &&
      out.store.get? target == store.get? target &&
      stepAccesses input out == expected.map (t.who, ·)
  let mark : Cell := { cell with family := .mark (.int 64 false 7) }
  return target == copyPlace (t.who, 0) 0 && x != y &&
    check cell (some (u64V 0)) (some (u64V 0)) combined &&
    check cell (some (u64V 1)) (some (u64V 18446744073709551615)) combined &&
    check mark none none reads

private def loopModes (p : Program) (c : Started SiteCode) (ref : Machine SourcePt)
    (pick : Nat → Nat → Nat) (schedule : Nat) : IO (List String) := do
  let [outer, inner] := p.among | throw <| IO.userError "expected two loop positions"
  let start := Machine.start c
  let some ordered := traceWith c {} pick fuel start | throw <| IO.userError "ordered trace exhausted"
  let some base := ordered.getLast? | throw <| IO.userError "empty ordered trace"
  let outerKeys := loopKeys c.code base.post outer.1
  let mut failures := []
  for takeOuter in [false, true] do
    let outerEnv : Env := { overlap := fun o i => takeOuter && outerKeys.contains (o, i) }
    let some prefixRun := traceWith c outerEnv pick fuel start | throw <| IO.userError "outer trace exhausted"
    let some before := prefixRun.getLast? | throw <| IO.userError "empty outer trace"
    let innerKeys := loopKeys c.code before.post inner.1
    for takeInner in [false, true] do
      let env : Env := {
        overlap := fun o i => outerEnv.overlap o i || (takeInner && innerKeys.contains (o, i)) }
      let some steps := traceWith c env pick fuel start | throw <| IO.userError "loop trace exhausted"
      let some stop := steps.getLast? | throw <| IO.userError "empty loop trace"
      let m := stop.post
      let ps := p.watching
      let seen := steps.foldl (fun vs t => last ps vs t.post) (last ps ps.none start)
      let correct := seen.values == p.watch.map (fun (_, _, v) => some v) && endsAlike (some ref) m
      let visits := fun (pos : SPos) (keys : List (StrandId × Nat)) (count : Nat) (take : Bool) =>
        let actual := loopKeys c.code m pos
        actual.length == count && actual.eraseDups.length == count &&
          actual.all fun key =>
            let indices := m.members.filterMap fun (entry : StrandId × MemberKey) =>
              let k := entry.2
              if (k.origin, k.site) == key && k.taken == take then some k.index else none
            List.contains keys key && indices.length == 2 && indices.contains 0 && indices.contains 1
      let launched := visits outer.1 outerKeys 1 takeOuter && visits inner.1 innerKeys 2 takeInner &&
        p.among.all (launchedAs c.code m env) && m.launches.all fun (key, pt) =>
          (!env.overlap key.1 key.2 || (c.code.launchView pt).permits c.code.judges) &&
            (c.code.siteAt pt).any fun site => site.form == .loop || !env.overlap key.1 key.2
      if takeOuter && takeInner && schedule == 0 then
        IO.println s!"{p.name} statement listings {reprStr (joinListings c env.unordered steps)}"
        if p.name == (conditionalSum 1).name && !steps.any reductionControls then
          failures := "inner reduction did not distinguish operation and mark accesses" :: failures
        for (o, n) in outerKeys do
          let pre := beforeLaunch c env.unordered o n fuel start
          IO.println s!"{p.name} unique prefix to {(reprStr (o, n))}: {pre.isSome}"
      let label := s!"{p.name} schedule {schedule}, outer {takeOuter}, inner {takeInner}"
      let report := s!"{label}, launched {launched}, ended {m.ended.isSome}, result {shown seen}, race {races m.trace}"
      IO.println s!"{report}, choices {reprStr (choices c.code m)}, joins {reprStr (joinWrites c env steps)}"
      unless launched && m.ended.isSome && correct && !races m.trace do
        failures := s!"{report}, first {reprStr (racePairs m.trace).head?}, events {reprStr (sumEvents steps)}" :: failures
  return failures

/-- Compare the same scalar access at its branch and at the launch
that will combine it. Keep the outer iteration's actual accumulation
classification and use only its path to the inner header. -/
private def compareGuards (reset : Bool) : Option (List (SPos × SPos × Bool × Bool × Bool × Bool × Bool)) := do
  let p := guardedSum reset
  let c := p.code
  let [outer, inner] := p.among | none
  let ctx ← c.memberCtx? "main" (outer.1 ++ [0])
  let site ← c.sites.find? (fun s => s.first == outer.1 && s.form == .loop)
  let ms ← site.members c.base.params p.source
  let view ← site.view p.source (ms.map (·.1))
  let acc := view.acc c.judges
  let entries := (view.member 0).accesses.filter fun a =>
    !a.own && a.place.any fun q => q.place.root == .binding (binderName "s" [0])
  let R := memberReads c.base.params p.source
  return entries.flatMap fun a => entries.filterMap fun b => do
    let x ← a.place
    let y ← b.place
    guard (a.use.writes && inner.1.isPrefixOf y.here)
    let atLaunch := { y with here := inner.1, path := ctx.pathAt inner.1 }
    let extra := { b with place := some atLaunch }
    return (x.here, y.here, accumulatingPair acc a.use b.use,
      siteNever R none x y, pairOk c.judges.separate acc a b,
      siteNever R none x atLaunch, pairOk c.judges.separate acc a extra)

/-- Change only the choice for the enclosing run, if one was launched. -/
private def orderedRun (p : Program) (c : Started SiteCode) (m : Machine SourcePt) : String := Id.run do
  let some (key, pt) := m.launches.find? (fun (_, pt) =>
    (c.code.siteAt pt).any fun site => site.form == .run && site.first == [0])
    | return "no enclosing run"
  let env : Env := { overlap := fun o i => (o, i) != key }
  let some steps := traceWith c env (fun _ _ => 0) fuel (Machine.start c) | return "out of steps"
  let some last := steps.getLast? | return "no steps"
  let some site := c.code.siteAt pt | return "no run site"
  let ordered := launchedAs c.code last.post env (site.first, site.count, site.form)
  let launches := p.among.map (launchedAs c.code last.post env)
  return s!"run {ordered}, loops {launches}, ended {last.post.ended.isSome}, choices {reprStr (choices c.code last.post)}, joins {reprStr (joinWrites c env steps)}, races {reprStr (racePairs last.post.trace)}"

#eval show IO Unit from do
  let mut failures : List String := []
  for reset in [false, true] do
    let some pairs := compareGuards reset | throw <| IO.userError "missing guard comparison"
    IO.println s!"guard pairs reset {reset}: {reprStr pairs}"
    unless !pairs.isEmpty && pairs.all (fun (_, _, acc, never, permitted, neverAt, combined) =>
        permitted && (acc || never) && !neverAt && combined == !reset) do
      failures := s!"unexpected guard comparison {reprStr pairs}" :: failures
  for lines in [conditionalLines 1, conditionalLines 2, guardedLines false, guardedLines true] do
    let bytes := linesBytes lines
    match judgeRecord .source bytes with
    | .derived tree _ =>
      unless canonical tree bytes && (giveFailures tree).isEmpty do
        failures := s!"record: {reprStr lines}, canonical form {rendering tree}, GIVE-1 {giveFailures tree}" :: failures
    | _ => failures := s!"record failed syntax: {reprStr lines}" :: failures
  for (p, copies) in [(conditionalSum 1, 2), (conditionalSum 2, 2),
      (guardedSum false, 2), (guardedSum true, 0)] do
    let errors := wrong p
    let c : Started SiteCode := ⟨p.code, {}, EntryStart.formed_empty⟩
    let some steps := traceOf c (fun _ _ => 0) fuel (Machine.start c) | throw <| IO.userError "missing nested sum"
    let seen := joinWrites c taking steps
    let some lastStep := steps.getLast? | throw <| IO.userError "no last turn"
    let some (_, ref) := reference p | throw <| IO.userError "no reference"
    for (pick, i) in picks.zipIdx do
      failures := (← loopModes p c ref pick i) ++ failures
    let m := lastStep.post
    let rows := steps.all fun t => staysLocal c taking.unordered t.pre
    let launches := p.among.map (launchedAs p.code m taking)
    let reads := steps.filterMap fun t => (t.pre.strand? t.who).bind fun st => do
      let .joining _ cs _ := st.mode | none
      return (t.who, cs.length, (stepAccesses t.pre t.post).map fun (_, a) => (a.writes, a.place))
    let sites := c.code.sites.map fun s =>
      (s.first, s.form, s.count, sitePermitted c.code.base.params p.source s,
        (s.cells c.code.base.params p.source).map fun cl => (cl.root, cl.how.key))
    let pair ← firstRace m.trace
    IO.println s!"{p.name} sites {reprStr sites}, choices {reprStr (choices c.code m)}, events {reprStr (sumEvents steps)}, first race {pair}"
    unless errors.isEmpty && !races m.trace && seen.length == copies &&
        seen.all (fun (cell, covered, _) => cell && covered) do
      failures := s!"{p.name} join writes {reprStr seen}, rows {rows}, launches {launches}, race {races m.trace}, end {endsAlike (some ref) m}, joins {reprStr reads}, errors {reprStr errors}, pairs {reprStr (racePairs m.trace)}, ordered run {orderedRun p c m}" :: failures
  unless failures.isEmpty do throw <| IO.userError (String.intercalate "\n" failures.reverse)

/-- Both children pass the anchor check. The capture chooses the
second child and the suffix its first field. -/
def targetChecks : Bool :=
  let act : ActId := ([], 0)
  let root := Place.binding act "pair"
  let anchor : RPlace String := ⟨.binding "pair", []⟩
  let atField := fun i => Loc.cover anchor (0, "cursor") [.field i] false
  let target : TargetMap := fun key =>
    if key == (0, "cursor") then some (.one (root.below [1])) else none
  let first := root.below [0, 0]
  let second := root.below [1, 0]
  let prefixOnly := concretizesB siteCells (fun _ => 0) {} act (atField 0)
  let selects := fun (l : Loc String) p =>
    (l.select siteCells (fun _ => 0) {} act target).any fun x => (x.accessed true).contains p
  prefixOnly first && prefixOnly second && selects (atField 0) second &&
    !selects (atField 0) first && !selects (atField 1) second &&
    selects (.path ⟨.binding "pair", [.field 1, .field 0]⟩) second

#guard targetChecks
#print axioms Kernel.CallProof.OperandMatch.summary
#print axioms Kernel.CallProof.MemberInputs.opened_initial

/-- The family follows a scalar, so its whole read and the part below
it must use copy one. The element key precedes the field in the source. -/
def familyChecks : Bool :=
  let child : ActId := ([2], 0)
  let base := Place.binding ([], 0) "rows"
  let scalar : Cell := { cell := Place.binding ([], 0) "s", family := .mark .unit }
  let rows : Cell := { cell := base, family := .mark .unit, elements := some { steps := [none, some 3] } }
  let copy := copyPlace child 1
  let empty := ({ acts := [child] } : Store).setRoot copy.root rows.initialCopy
  let part := base.below [2, 3]
  match familyReads [child] 0 [scalar, rows] with
  | [.access a] =>
    rows.initialCopy.isSome && empty.get? copy == rows.initialCopy &&
    (rows.joined empty [child] 1).isEmpty &&
    a.place == copy && a.place != copyPlace child 0 && a.place != copyPlace ([1], 0) 1 &&
    rows.places.above [] == base && rows.places.above [2, 0] == part &&
    rows.places.above [1, 0] != part && rows.places.below part == some [2, 0]
  | _ => false

#guard familyChecks
#print axioms Kernel.CallProof.JoinedCopy.original

/-- A reference to the starter's state is still not an opening by
the child. Counting its parameter as a binder would change the answer. -/
example (S : Store) (o : ObjId)
    (starter : S.root? (.binding ([], 0) "state") = some (.ref ⟨.state o, []⟩))
    (passed : S.root? (.binding ([0], 1) "arg") = some (.ref ⟨.state o, []⟩)) :
    OpensState ["state"] S ([], 0) o ∧ ¬ OpensState [] S ([0], 1) o ∧
    OpensState ["arg"] S ([0], 1) o :=
  ⟨⟨"state", by simp, [], starter⟩, by simp [OpensState], ⟨"arg", by simp, [], passed⟩⟩

#print axioms Kernel.CallProof.MemberEndpoint.copy_origin
#print axioms Kernel.CallProof.MemberInputs.copy_step

end MemberProbe.InheritedCopies

namespace MemberProbe.InheritedCopies
open Kernel Kernel.CallProof

/-- A covering entry on another tracking of the same machine cannot
supply a missing statement on this one. -/
example {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
    {view : LaunchReading SourcePt Q T} {start now : Machine SourcePt}
    {g : Frame SourcePt} {y s : StrandId} {k : MemberKey} {a : Access}
    {current : ExecutingStatements}
    (tracked : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) now current)
    (external : ¬ OwnRoot y (now.standsFor a.place).root)
    (missing : current.next y now s = none) :
    ¬ OriginalAt c env view start now g y s k a := by
  intro covered
  obtain ⟨_, _, _, point, _⟩ := (covered.resolve_left external).2 current tracked
  cases missing.symm.trans point

end MemberProbe.InheritedCopies

namespace MemberProbe.InheritedCopies
open Kernel DerivedSites CopyCases

/-- The iteration contributes before launching the call. The inherited
binding must carry that contribution through installation and the call. -/
private def updated : Program :=
  { name := "an inherited copy with a prior contribution"
    source := programOf (addFn ++ putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 10_u64;"] ++ times 2 ["    set s = s +wrap 3_u64;",
      "    add(p: &s, v: 4_u64);", "    put(s: &a[i], v: i);"] ++ ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 24)]
    sites := some [{ fn := "main", first := [2], form := .loop },
      { fn := "main", first := [2, 0, 1], count := 2 }] }

private def contributed (steps : List Turn) (a : Sample) : Bool := Id.run do
  let some launch := steps.find? (fun t => t.who == a.iteration &&
    (t.pre.strand? a.actor).isNone && (t.post.strand? a.actor).isSome) | return false
  let atValue := fun (m : Machine SourcePt) (n : Int) => m.store.get? a.actual == some (u64V n)
  return a.actual == copyPlace (a.iteration,0) 0 && a.viaStarter == a.actual &&
    atValue launch.pre 3 && atValue launch.post 3 &&
    steps.any fun t => t.who == a.actor && atValue t.pre 3 && atValue t.post 7

#eval show IO Unit from do
  let errors := wrong updated
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c : Started SiteCode := ⟨updated.code, {}, EntryStart.formed_empty⟩
  for pick in picks do
    let some steps := traceOf c pick fuel (Machine.start c) | throw <| IO.userError "no updated trace"
    let some last := steps.getLast? | throw <| IO.userError "empty updated trace"
    let samples := inherited c steps last.post
    unless samples.length == 2 && samples.all (contributed steps) do
      throw <| IO.userError s!"lost inherited contribution {reprStr samples}"

end MemberProbe.InheritedCopies
