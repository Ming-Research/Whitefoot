import Fixtures.InheritedCopies
import Whitefoot.CallProof.Launches
import Whitefoot.Delivery
import Whitefoot.Render

/-! # The join of a site inside a member [PAR-1, PAR-4, WAIT-2]

A join of an operation reads and writes the original cell whether or not a member
of its site contributed. For the member the site lies in, that is an access of its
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

/-- What the inner members add comes to nothing, and the join still combines. -/
def cancels : Case :=
  { name := "inner contributions that cancel",
    lines := summing 3 (inner "j" ["      if j == 0_u64 {", "        set s = s +wrap 1_u64;", "      } else {",
      "        set s = s +wrap 18446744073709551615_u64;", "      }"]),
    sites := [outerLoop, ([1, 0, 0], 1, .loop)], watch := sum 3, copies := 2 }

def cases : List Case := [neverAdds, addsOnce, resets, oneAdds, ownCell, branchHolds, alone, besideWrite, twoLoops,
  innerRun, resetRun, marks, cancels]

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

end MemberProbe.InnerJoins
