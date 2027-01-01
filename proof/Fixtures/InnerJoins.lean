import Fixtures.InheritedCopies
import Whitefoot.CallProof.Launches
import Whitefoot.Delivery
import Whitefoot.JoinArrival
import Whitefoot.Render
import Whitefoot.SiteViewsFormed

/-! # The join of a site inside a member [PAR-1, PAR-4, WAIT-2]

A join of an operation reads and writes the original cell whether or not a member
of its site contributed, and a mark's reads the members' copies, which stand for the
cell. For the member the site lies in, that is an access of its
own, made wherever the member reaches the site, and not only under the condition
of the statement that contributes. Each program below names the sites derived for
it and is run with every choice of the outer and the inner sites under three
schedules. No execution may race, and each value must be the source's. -/

namespace MemberProbe.InnerJoins

open Kernel DerivedSites CopyCases

/-- The lines of a function that sums in `s`, which begins at `first`. -/
def summing (first : Nat) (body : List String) : List String :=
  ["fn main() -> result: u64 pure {", s!"  let s = {first}_u64;"] ++ times 2 body ++ ["  return s;", "}"]

/-- An inner loop of two iterations over `x`, inside another loop. -/
def inner (x : String) (body : List String) : List String :=
  [s!"    for ({x} in 0_u64..2_u64) \{"] ++ body ++ ["    }"]

/-- An addition of `n` to `s` where the condition holds, inside two loops. -/
def add (condition : String) (n : String := "1_u64") : List String :=
  [s!"      if {condition} \{", s!"        set s = s +wrap {n};", "      }"]

/-- `s` is given 7 in the outer iteration zero. -/
def reset : List String := ["    if i == 0_u64 {", "      set s = 7_u64;", "    }"]

structure Case where
  name : String
  lines : List String
  /-- Every site derived, in order. -/
  sites : List Listed
  watch : List Watched
  /-- How many joins of an inner site write the copy its member has of `s`. -/
  copies : Nat := 0

def Case.program (c : Case) : Program := { name := c.name, source := programOf c.lines, watch := c.watch }

def sum (n : Int) : List Watched := [("s", [0], u64V n)]
def outerLoop : Listed := ([1], 1, .loop)

/-- [OP-5] rejects this source, whose condition the range of `j` decides. It
probes the permission alone. The run of the declaration and the outer loop is kept,
and a join of either loop would conflict with the declaration's write. -/
def neverAdds : Case :=
  { name := "an inner sum with a condition that never holds",
    lines := summing 0 (inner "j" (add "j == 2_u64")), sites := [([0], 2, .run)], watch := sum 0 }

def addsOnce : Case :=
  { name := "an inner sum to which one of two iterations adds",
    lines := summing 0 (inner "j" (add "j == 1_u64")),
    sites := [outerLoop, ([1, 0, 0], 1, .loop)], watch := sum 2, copies := 2 }

/-- Only the outer iteration zero writes `s` by a statement, but the other one
would join the inner sites into it. -/
def resets : Case :=
  { name := "an inner sum beside another write of the cell",
    lines := summing 0 (reset ++ inner "j" (add "i == 0_u64")), sites := [outerLoop], watch := sum 9 }

def oneAdds : Case :=
  { name := "an inner sum to which one outer iteration adds",
    lines := summing 0 (inner "j" (add "i == 0_u64")),
    sites := [outerLoop, ([1, 0, 0], 1, .loop)], watch := sum 2, copies := 2 }

/-- Each outer iteration declares the cell its inner loop sums in. -/
def ownCell : Case :=
  { name := "an inner sum in a binding of the outer iteration",
    lines := ["fn main() -> result: u64 pure {", array "a" 2] ++
      times 2 ("    let s = 0_u64;" :: inner "j" ["      set s = s +wrap j;"] ++ ["    set a[i] = s;"]) ++
      ["  return 0_u64;", "}"],
    sites := [outerLoop, ([1, 0, 1], 1, .loop)], watch := [("a", [0], cells [1, 1])] }

/-- The whole inner loop is under the condition, so one outer iteration joins. -/
def branchHolds : Case :=
  { name := "an inner loop that one outer iteration reaches",
    lines := summing 0 (reset ++ ["    if i == 0_u64 {", "      for (j in 0_u64..2_u64) {",
      "        set s = s +wrap 1_u64;", "      }", "    }"]),
    sites := [outerLoop, ([1, 0, 1, 0, 0], 1, .loop)], watch := sum 9 }

def alone : Case :=
  { name := "a sum in no other site", lines := summing 0 ["    set s = s +wrap 1_u64;"],
    sites := [outerLoop], watch := sum 2 }

/-- The first statement of the run writes `s` in the outer iteration zero and the
loop, its second, adds in iteration one. -/
def besideWrite : Case :=
  { name := "a run of a write and an inner sum",
    lines := summing 0 (reset ++ inner "j" (add "i == 1_u64")), sites := [([1, 0, 0], 2, .run)], watch := sum 9 }

/-- The two loops of the run combine `s` by two rows. -/
def twoLoops : Case :=
  { name := "a run of two inner loops that combine by two rows",
    lines := summing 0 (inner "j" (add "i == 0_u64") ++
      inner "k" ["      if i == 1_u64 {", "        set s = s *wrap 3_u64;", "      }"]),
    sites := [([1, 0, 0], 2, .run)], watch := sum 18 }

def innerRun : Case :=
  { name := "an inner run that adds twice",
    lines := summing 0 ["    set s = s +wrap i;", "    set s = s +wrap 1_u64;"],
    sites := [outerLoop, ([1, 0, 0], 2, .run)], watch := sum 3, copies := 2 }

/-- The two conditional additions could be a run, whose join the write conflicts
with. -/
def resetRun : Case :=
  { name := "an inner run beside another write of the cell",
    lines := summing 0 (reset ++ ["    if i == 0_u64 {", "      set s = s +wrap 1_u64;", "    }",
      "    if i == 0_u64 {", "      set s = s +wrap 2_u64;", "    }"]),
    sites := [outerLoop], watch := sum 10 }

/-- The members inside outer iteration one mark nothing, so its join writes
nothing. -/
def marks : Case :=
  { name := "an inner mark that one outer iteration makes",
    lines := summing 1 (inner "j" ["      if i == 0_u64 {", "        set s = 7_u64;", "      }"]),
    sites := [outerLoop, ([1, 0, 0], 1, .loop)], watch := sum 7, copies := 1 }

/-- The outer iteration zero writes `s` by a statement and marks it inside. The
other iteration's inner join would read copies that stand for `s`. -/
def marksBeside : Case :=
  { name := "an inner mark beside another write of the cell",
    lines := summing 1 (["    if i == 0_u64 {", "      set s = 9_u64;", "    }"] ++
      inner "j" ["      if i == 0_u64 {", "        set s = 7_u64;", "      }"]),
    sites := [outerLoop], watch := sum 7 }

/-- What the inner members add comes to nothing, and the join still combines. -/
def cancels : Case :=
  { name := "inner contributions that cancel",
    lines := summing 3 (inner "j" ["      if j == 0_u64 {", "        set s = s +wrap 1_u64;", "      } else {",
      "        set s = s +wrap 18446744073709551615_u64;", "      }"]),
    sites := [outerLoop, ([1, 0, 0], 1, .loop)], watch := sum 3, copies := 2 }

def cases : List Case := [neverAdds, addsOnce, resets, oneAdds, ownCell, branchHolds, alone, besideWrite, twoLoops,
  innerRun, resetRun, marks, marksBeside, cancels]

/-- A successful check ends at a machine without a solo successor.
Running out of fuel supplies no evidence. -/
def skips (c : Started SiteCode) (env : Env) (y : StrandId) (q : SitePlace) :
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
def skipsAll (c : Started SiteCode) (env : Env) (m : Machine SourcePt)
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
def beforeLaunch (c : Started SiteCode) (env : Env) (o : StrandId) (n : Nat) :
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

def allSkipped (c : Started SiteCode) (env : Env) (pre : Machine SourcePt)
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

/-- Each write a member's join makes of a copy of `s`: whether the copy stands for the
source binding, whether an access its view lists covers the write, and for each
write the view lists of another member's storage where it stands, whether the
member alone reaches it, whether that member ends, and whether no start of the
member gives the place a value (`skipsAll`). -/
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
def racePairs (tr : Array Event) :=
  (List.range tr.size).flatMap fun j =>
    (List.range j).filterMap fun i => do
      guard (conflict tr i j && !hb tr i j)
      let some ⟨s, .access a, _, _⟩ := tr[i]? | none
      let some ⟨t, .access b, _, _⟩ := tr[j]? | none
      return ((i, s, a), (j, t, b))

/-- The first racing pair with its strands, kinds and places, after a check that
the trace before its second event has no race. -/
def firstRace (tr : Array Event) : String :=
  match (racePairs tr).head? with
  | none => "a race without a pair of accesses"
  | some (a, b) =>
    let before := tr.extract 0 b.1
    let through := tr.extract 0 (b.1 + 1)
    s!"first race {reprStr (a, b)}, clean before {!races before}, race through {races through}"

/-- The derived sites, the results and races of every choice and schedule, and the
cover of each write that an inner join makes of a member's copy. -/
def Case.wrong (c : Case) : List String := Id.run do
  let p := c.program
  let code := p.code
  let sites := code.sites.map fun s => (s.first, s.count, s.form)
  let mut bad := []
  let bytes := linesBytes c.lines
  match judgeRecord .source bytes with
  | .derived tree _ =>
    unless canonical tree bytes && (giveFailures tree).isEmpty do bad := bad ++ [s!"{c.name}: no canonical source"]
  | _ => bad := bad ++ [s!"{c.name}: no source"]
  unless sites == c.sites do bad := bad ++ [s!"{c.name}: sites {reprStr sites}"]
  -- With more than one supplied site, each layer is also run in order by itself.
  bad := bad ++ MemberProbe.wrong { p with sites := some code.sites }
  let started : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
  for (pick, i) in picks.zipIdx do
    let some steps := traceOf started pick fuel (Machine.start started) | return bad ++ [s!"{c.name}: out of steps"]
    let seen := joinWrites started taking steps
    unless seen.length == c.copies && seen.all (fun (cell, covered, _) => cell && covered) do
      bad := bad ++ [s!"{c.name}, schedule {i}: join writes {reprStr seen}"]
    if let some t := steps.getLast? then
      if races t.post.trace then bad := bad ++ [s!"{c.name}, schedule {i}: {firstRace t.post.trace}"]
  return bad

#eval show IO Unit from do
  let bad := cases.flatMap Case.wrong
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)

/-! ## The reading without the joins

The sites as they were granted before an inner join counted, for the programs
that lose a layer by it. Each layer is still permitted by what the statements
access, and with every layer overlapped the machine races. -/

def loopAt (first : SPos) (outer : List SoloMember := []) : SourceSite :=
  { fn := "main", first, form := .loop, outer }

def runAt (first : SPos) (count : Nat) (outer : List SoloMember := []) : SourceSite :=
  { fn := "main", first, count, outer }

/-- The site with no join recorded of those inside it. -/
def unjoined (s : SourceSite) : SourceSite := { s with inner := s.inner.map fun x => { x with joins := [] } }

/-- The sites granted one after another, whether or not they fit. -/
def Case.granted (c : Case) (bare : List SourceSite) : List SourceSite :=
  let p := c.program
  bare.foldl (grant p.code.base.params p.source) []

def iteration : SoloMember := .iteration [1]

/-- The layers of each program without the joins, the outermost first. -/
def layers : List (Case × List SourceSite) := [
  (neverAdds, let body := SoloMember.statement [0] [1]
    [runAt [0] 2, loopAt [1] [body], loopAt [1, 0, 0] [body, iteration]]),
  (resets, [loopAt [1], loopAt [1, 0, 1] [iteration]]),
  (besideWrite, [runAt [1, 0, 0] 2, loopAt [1, 0, 1] [.statement [1, 0, 0] [1, 0, 1]]]),
  (twoLoops, [runAt [1, 0, 0] 2, loopAt [1, 0, 0] [.statement [1, 0, 0] [1, 0, 0]],
    loopAt [1, 0, 1] [.statement [1, 0, 0] [1, 0, 1]]]),
  (resetRun, [loopAt [1], runAt [1, 0, 1] 2 [iteration]])]

def Case.unjoinedWrong (c : Case) (bare : List SourceSite) : List String := Id.run do
  let p := c.program
  let params := p.code.base.params
  let granted := c.granted bare
  let old := granted.map unjoined
  let mut bad := []
  unless old.all (sitePermitted params p.source) do bad := bad ++ [s!"{c.name}: a layer refused without the joins"]
  if granted.all (sitePermitted params p.source) then bad := bad ++ [s!"{c.name}: every layer permitted with the joins"]
  let started : Started SiteCode := ⟨⟨codeOf p.source, old⟩, {}, EntryStart.formed_empty⟩
  for (pick, i) in picks.zipIdx do
    let some steps := traceOf started pick fuel (Machine.start started) | return bad ++ [s!"{c.name}: out of steps"]
    let some t := steps.getLast? | return bad ++ [s!"{c.name}: no step"]
    unless races t.post.trace && t.post.members.all (·.2.taken) do
      bad := bad ++ [s!"{c.name}, schedule {i}: no race without the joins"]
  return bad

#eval show IO Unit from do
  let bad := layers.flatMap fun (c, bare) => c.unjoinedWrong bare
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)

/-- For a fixed launch, no listed write or read that could cover the access has a
value in any start of the member. `skipped_listings` says it of one statement's
accesses, this of any list, as the member's whole view. -/
theorem skipped_view {c : Started SiteCode} {env : Env} {endpoint pre : Machine SourcePt} {f : Frame SourcePt}
    {o : StrandId} {n index bound : Nat} {a : Access} {entries : List (FootAccess SitePlace)}
    (prefixCheck : beforeLaunch c env o n bound (Machine.start c) = some pre)
    (launch : Launched c env endpoint o n pre f) (skipped : allSkipped c env pre f index a entries = true)
    {u : FootAccess SitePlace} (mem : u ∈ entries) (external : u.own = false)
    (writes : a.writes = true → u.use.writes = true) :
    ∃ q, u.place = some q ∧ ∀ b g, Launched c env endpoint o n b g → ∀ v, ¬ SiteValue c env b g index q v := by
  unfold allSkipped at skipped
  have ok := List.all_eq_true.mp skipped u mem
  rw [ite_eq_left (And.intro external writes)] at ok
  cases place : u.place with
  | none => simp [place] at ok
  | some q =>
    rw [place] at ok
    refine ⟨q, rfl, fun b g other v => ?_⟩
    obtain ⟨rfl, rfl⟩ := launch_unique prefixCheck launch other
    exact no_value_of_skipsAll (limit := fuel) ok v

#print axioms skipped_view

/-- For each write that a join in a member makes of its copy: whether the whole
view leaves it uncovered at the launch the prefix check fixes. -/
def uncovered (c : Started SiteCode) (env : Env) (steps : List Turn) : List Bool :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).filterMap fun (s, a) => do
    guard (a.kind == .write && !a.place.outsideCopies)
    let .joining .. := (← t.pre.strand? s).mode | none
    let k ← t.pre.members.lookup s
    let (launch, g) ← starts steps s k
    let view := ((c.code.launchView g.point).member k.index).accesses
    return (beforeLaunch c env k.origin k.site fuel (Machine.start c)).isSome &&
      allSkipped c env launch.pre g k.index (t.pre.asCell a) view

/-- Without the joins the outer iteration that adds nothing has no access that
covers the write its inner join makes. With them each write is covered. -/
def coverOf (c : Case) (sites : List SourceSite) : Option (List Bool) := do
  let started : Started SiteCode := ⟨⟨codeOf c.program.source, sites⟩, {}, EntryStart.formed_empty⟩
  let steps ← traceOf started (fun _ _ => 0) fuel (Machine.start started)
  return uncovered started taking.unordered steps

#eval show IO Unit from do
  let sites := oneAdds.program.code.sites
  let old := coverOf oneAdds (sites.map unjoined)
  let now := coverOf oneAdds sites
  unless old == some [false, true] && now == some [false, false] do
    throw <| IO.userError s!"uncovered writes: without the joins {old}, with them {now}"

/-- For each read of a copy that a join in a member makes: whether the whole view
leaves it uncovered as a read of the cell the copy stands for. -/
def uncoveredReads (c : Started SiteCode) (env : Env) (steps : List Turn) : List Bool :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).filterMap fun (s, a) => do
    guard (a.kind == .read && !a.place.outsideCopies)
    let .joining .. := (← t.pre.strand? s).mode | none
    let k ← t.pre.members.lookup s
    let (launch, g) ← starts steps s k
    let view := ((c.code.launchView g.point).member k.index).accesses
    return (beforeLaunch c env k.origin k.site fuel (Machine.start c)).isSome &&
      allSkipped c env launch.pre g k.index (t.pre.asCell a) view

/-- A join reads the copy of each inner member, also of a mark that none of them
made. Each read stands for one of the cell and is covered as one. -/
def readsOf (c : Case) (sites : List SourceSite) : Option (List Bool) := do
  let started : Started SiteCode := ⟨⟨codeOf c.program.source, sites⟩, {}, EntryStart.formed_empty⟩
  let steps ← traceOf started (fun _ _ => 0) fuel (Machine.start started)
  return uncoveredReads started taking.unordered steps

/-- The site with no mark recorded of the joins inside it. -/
def unmarked (s : SourceSite) : SourceSite :=
  { s with inner := s.inner.map fun x => { x with joins := x.joins.filter (·.2.isSome) } }

#eval show IO Unit from do
  for c in [oneAdds, marks] do
    let reads := readsOf c c.program.code.sites
    unless reads.any fun l => 4 ≤ l.length && l.all (!·) do
      throw <| IO.userError s!"{c.name}: uncovered reads of the copies {reads}"
  let reads := readsOf marks (marks.program.code.sites.map unmarked)
  unless reads == some [false, false, true, true] do
    throw <| IO.userError s!"uncovered reads without the marks' joins {reads}"

-- Counted by the operations alone, the inner site of `marksBeside` is permitted too.
#eval show IO Unit from do
  let p := marksBeside.program
  let layers := marksBeside.granted [loopAt [1], loopAt [1, 0, 1] [iteration]]
  let permitted := fun (l : List SourceSite) => l.all (sitePermitted p.code.base.params p.source)
  unless permitted (layers.map unmarked) && !permitted layers do
    throw <| IO.userError "the join of a mark is not what bars the inner site"

/-! ## Alone, a taken member comes to each inner launch -/

/-- Whether strand `y`, run alone, comes to stand at a statement within `n` steps. -/
def comesTo (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (here : SPos) : Nat → Machine SourcePt → Bool
  | 0, u => standsAt y fn here u
  | n + 1, u => standsAt y fn here u || (stepBy c env.solo u y).any (comesTo c env y fn here n)

theorem comes_run {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {here : SPos} :
    ∀ {n : Nat} {u : Machine SourcePt}, comesTo c env y fn here n u = true →
      ∃ i w, CallProof.soloRun c env y i u = some w ∧ standsAt y fn here w = true
  | 0, u, ok => ⟨0, u, rfl, ok⟩
  | n + 1, u, ok => by
    rcases Bool.or_eq_true _ _ ▸ ok with now | later
    · exact ⟨0, u, rfl, now⟩
    · obtain ⟨v, step, ok⟩ := (Option.any_eq_true _ _).mp later
      obtain ⟨i, w, run, stands⟩ := comes_run ok
      exact ⟨i + 1, w, by rw [CallProof.soloRun, step]; exact run, stands⟩

/-- What the check below says of a member: the entry of the inner join has its value. -/
theorem comes_value {c : Started SiteCode} {env : Env} {m₀ start : Machine SourcePt} {g : Frame SourcePt} {j n : Nat}
    {y : StrandId} (begun : MemberStarts c env m₀ g j y start) {ctx : MemberCtx} {s : SourceSite}
    (ok : comesTo c env y ctx.f.name s.first n start = true) (r : String) :
    ∃ v, SiteValue c env m₀ g j (ctx.joinPlace s r) v := by
  obtain ⟨_, _, run, stands⟩ := comes_run ok
  exact CallProof.solo_arrives begun run stands r

/-- For each join of cells that a taken member makes: whether the member, run alone
from its launch, comes to the statement that `place` gives of the inner site. -/
def comeAlone (c : Started SiteCode) (env : Env) (place : SourceSite → SPos) (steps : List Turn) : List Bool :=
  steps.filterMap fun t => do
    let x ← t.pre.strand? t.who
    let .joining _ cells _ := x.mode | none
    guard !cells.isEmpty
    let key ← t.pre.members.lookup t.who
    let s ← c.code.siteAt (← x.frames.head?).point
    let (launch, _) ← starts steps t.who key
    return key.taken && comesTo c env t.who s.fn (place s) fuel launch.post

#eval show IO Unit from do
  let started : Started SiteCode := ⟨oneAdds.program.code, {}, EntryStart.formed_empty⟩
  let come := fun place => (traceOf started (fun _ _ => 0) fuel (Machine.start started)).map
    (comeAlone started taking.unordered place)
  let (first, other) := (come (·.first), come fun s => s.first ++ [9])
  unless first == some [true, true] && other == some [false, false] do
    throw <| IO.userError s!"alone at the inner launches {first}, and where no statement is {other}"

/-! ## What is told of a join, and other readings of it -/

/-- What the strand of a member does to the target of each cell of an inner site
at its join, beside what the reading tells of the join: the kind of each access
of the target, how many reads it makes of the members' copies, and whether each told
access writes. -/
def joinMade (c : SiteCode) (t : Turn) : Option (List (Bool × List Bool × Nat × List Bool)) := do
  let st ← t.pre.strand? t.who
  let .joining ids cls _ := st.mode | none
  guard (st.pending.isEmpty && !ids.isEmpty)
  let k ← t.pre.members.lookup ids[0]!
  let launched ← t.post.launches.lookup (k.origin, k.site)
  let site ← c.siteAt launched
  let x ← c.ctxOf? t.pre t.who
  return (cls.zip (site.cells c.base.params c.base.source)).map fun (cl, d) =>
    let target := cl.cell.redirectBy st.reach.redirect
    let made := (stepAccesses t.pre t.post).filterMap fun (s, a) =>
      if s == t.who && a.place == target then some a.writes else none
    let copies := (stepAccesses t.pre t.post).countP fun (s, a) => s == t.who && a.kind == .read &&
      !a.place.outsideCopies && a.place != target && (t.pre.asCell a).place == cl.cell
    let told := (x.joinAccesses site.first).filterMap fun a =>
      if a.place.any (·.place.root == .binding d.root) then some a.use.writes else none
    let operation := match cl.family with
      | .op .. => true
      | .mark _ => false
    (operation, made, copies, told)

def joinsMade (c : SiteCode) (steps : List Turn) : List (Bool × List Bool × Nat × List Bool) :=
  steps.flatMap fun t => (joinMade c t).getD []

def Case.joins (c : Case) : Option (List (Bool × List Bool × Nat × List Bool)) := do
  let code := c.program.code
  let started : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
  return joinsMade code (← traceOf started (fun _ _ => 0) fuel (Machine.start started))

/-- One read and one write of the target, both told, and a read of each copy. -/
def combined : Bool × List Bool × Nat × List Bool := (true, [false, true], 2, [false, true])

#eval show IO Unit from do
  for c in [addsOnce, oneAdds, cancels, ownCell, innerRun] do
    unless c.joins == some [combined, combined] do throw <| IO.userError s!"{c.name}: joins {c.joins}"
  -- The one join of `branchHolds` is in the outer iteration that reaches it.
  unless branchHolds.joins == some [combined] do throw <| IO.userError s!"one branch: joins {branchHolds.joins}"
  -- A read is told of the join itself, for the copies. The marking statement is told at the launch.
  unless marks.joins == some [(false, [true], 2, [false]), (false, [], 2, [false])] do
    throw <| IO.userError s!"marks: joins {marks.joins}"

/-- Whether the judgment permits a site with each access its members tell changed. -/
def Case.permitsAs (c : Case) (s : SourceSite) (change : FootAccess SitePlace → FootAccess SitePlace) :
    Option Bool := do
  let p := c.program
  let params := p.code.base.params
  let ms := (← s.members params p.source).map fun (m, ok) => ({ m with accesses := m.accesses.map change }, ok)
  let v ← s.view p.source (ms.map (·.1))
  return v.permits (judgesOf params p.source ms (s.loops p.source))

def ofRoot (r : String) (a : FootAccess SitePlace) : Bool := a.place.any (·.place.root == .binding r)

-- A join in the binding of the iteration itself is the iteration's own.
#eval show IO Unit from do
  let some s := ownCell.program.code.sites.head? | throw <| IO.userError "no outer loop"
  let r := binderName "s" [1, 0, 0]
  let shared := fun a : FootAccess SitePlace =>
    if ofRoot r a && a.place.any (·.here == [1, 0, 1]) then { a with own := false } else a
  unless ownCell.permitsAs s id == some true && ownCell.permitsAs s shared == some false do
    throw <| IO.userError "the binding of an iteration read as one shared by all"

-- The inner row does not make the outer iteration's other write an accumulation.
#eval show IO Unit from do
  let some s := (resets.granted [loopAt [1], loopAt [1, 0, 1] [iteration]]).head? | throw <| IO.userError "no loop"
  let some (_, some key) := (s.inner.flatMap (·.joins)).head? | throw <| IO.userError "no join recorded"
  let r := binderName "s" [0]
  let accumulated := fun a : FootAccess SitePlace =>
    if ofRoot r a then { a with use := if a.use.writes then .opWrite 0 key true true else .cellRead 0 true } else a
  unless resets.permitsAs s id == some false && resets.permitsAs s accumulated == some true do
    throw <| IO.userError "the write beside an inner join read as an accumulation"

-- A run's first member has the run's first statement for its region. The join is
-- made outside that member.
#eval show IO Unit from do
  let code := innerRun.program.code
  let some x := code.memberCtx? "main" [1, 0] | throw <| IO.userError "no reading of the outer iteration"
  let paths := (x.joinAccesses [1, 0, 0]).filterMap fun a => a.place.map (·.path)
  unless paths == [[iteration], [iteration]] &&
      x.pathAt [1, 0, 0] == [iteration, .statement [1, 0, 0] [1, 0, 0]] do
    throw <| IO.userError s!"the join of a run is told in {reprStr paths}"

/-- The pairs of accesses of `s` that bar two members of a run, each by whether
it is a join's. -/
def barring (c : Case) (s : SourceSite) : Option (List (Bool × Bool)) := do
  let p := c.program
  let params := p.code.base.params
  let ms ← s.members params p.source
  let [a, b] := ms.map (·.1) | none
  let J := judgesOf params p.source ms
  let join := fun x : FootAccess SitePlace => ofRoot (binderName "s" [0]) x && x.place.any fun q =>
    s.inner.any fun i => i.first == q.here && i.outer == q.path
  return (a.accesses.flatMap fun x => b.accesses.filterMap fun y =>
    if pairOk J.separate (fun _ => none) x y then none else some (join x, join y)).eraseDups

#eval show IO Unit from do
  let find := fun (c : Case) => (layers.find? (·.1.name == c.name)).bind fun (_, bare) => (c.granted bare).head?
  let some two := find twoLoops | throw <| IO.userError "no run of two loops"
  let some beside := find besideWrite | throw <| IO.userError "no run beside a write"
  let some loops := barring twoLoops two | throw <| IO.userError "no view of two loops"
  let some write := barring besideWrite beside | throw <| IO.userError "no view beside a write"
  -- Two joins bar each other, and no two statements do.
  unless loops.contains (true, true) && !loops.contains (false, false) do
    throw <| IO.userError s!"two loops are barred by {loops}"
  unless write == [(false, true)] do throw <| IO.userError s!"a write beside a loop is barred by {write}"
  unless barring twoLoops (unjoined two) == some [] do throw <| IO.userError "two loops barred by their statements"

/-! ## Every reachable launch is permitted -/

-- The check of the listed sites, and what it gives of every execution.
#eval show IO Unit from do
  for c in [resets, oneAdds] do
    unless c.program.code.allPermitted do throw <| IO.userError s!"{c.name}: a listed site is not permitted"
  let old : SiteCode := ⟨codeOf resets.program.source, resets.granted [loopAt [1], loopAt [1, 0, 1] [iteration]]⟩
  if old.allPermitted then throw <| IO.userError "both layers beside the other write are permitted"

example (ok : resets.program.code.allPermitted = true) (env : Env) (start : Machine SourcePt) :
    PermittedLaunches resets.program.code env resets.program.code.judges resets.program.code.launchView start :=
  SiteCode.permittedLaunches ok env start

example (ok : oneAdds.program.code.allPermitted = true) (env : Env) (start : Machine SourcePt) :
    PermittedLaunches oneAdds.program.code env oneAdds.program.code.judges oneAdds.program.code.launchView start :=
  SiteCode.permittedLaunches ok env start

end MemberProbe.InnerJoins
