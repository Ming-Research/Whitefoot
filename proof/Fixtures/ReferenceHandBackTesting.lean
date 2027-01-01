import Fixtures.OuterReferencesRunTesting

/-! # Hand-back through loops, aliases, calls and three layers

The reference is [REF-1]: a reference names the place its formation evaluated,
whatever the bindings and references it was formed from hold later. The machine's
store holds that place, so at each use, launch and hand-back the path the ledger
kept (`LastBound.whole`) must select the slots stored there. [PAR-1] gives the
end: that of the source run in order (`MemberProbe.wrongWithSkipped`), with the
slots written here.

No rule of the source checks is taken for granted. The ledger must follow
the programs that the checks refuse as well. -/

namespace ReferenceHandBackTesting

open Kernel DerivedSites MemberProbe

/-- The slots that a kept path selects. Each offset of it is a literal. -/
def recorded (st : Store) (act : ActId) (e : LastBound) : Option (List Place) :=
  e.whole.bind fun q => (offsetValues (q.offsets.map (launchOffset {} act))).bind fun v =>
    (concretize siteCells v st act q.place).map Sel.places

def stored (st : Store) (act : ActId) (r : String) : Option (List Place) :=
  (st.root? (.binding act r)).bind Held.targets

structure Found where
  problems : List String := []
  returns : Nat := 0
  launches : Nat := 0
  uses : Nat := 0

/-- One step compared with the store: the inputs of an ordinary row, the
references a launch reads, and what a member's return leaves at its receiver. -/
def judge (c : SiteCode) (flows : String → Option RefFlow) (L next : Ledger) (m : Machine SourcePt)
    (s : StepSource) (after : Machine SourcePt) (acc : Found) : Found := Id.run do
  let some f := rowFrame? m s | return acc
  let some w := flows f.point.fn | return { acc with problems := acc.problems ++ ["no flow"] }
  let mut acc := acc
  let st := launchStore m f
  match c.siteAt f.point with
  | some site =>
    if after.launches.length == m.launches.length then return acc
    let here := L.atLaunch c.base.params c.base.source f
    for (r, qs) in c.outerReferences site do
      let held := stored st f.act r
      let e := here.now w.reads f.act r
      let live := held.any fun ps => !ps.isEmpty && ps.all st.placeExists
      let listed := qs.all (·.isSome) && qs.any fun q => q.any fun q => formedTargets here st f.act q == held
      if live && listed && recorded st f.act e == held then acc := { acc with launches := acc.launches + 1 }
      else acc := { acc with problems := acc.problems ++
        [s!"launch at {site.first}: {r} stored {reprStr held}, recorded {reprStr (recorded st f.act e)}, listed {listed}"] }
  | none =>
    if f.point.phase == memberReturnPhase then
      if let some (.member v) := f.point.caller then
        for r in v.bound do
          let owner := v.owner f.act r
          let some g := (after.strands.flatMap (·.facing)).find? (·.act == owner)
            | acc := { acc with problems := acc.problems ++ [s!"no receiver of {r} from {v.region}"] }
          let got := launchStore after g
          let held := stored got owner r
          let e := next.now w.reads owner r
          if held.isSome && recorded got owner e == held then acc := { acc with returns := acc.returns + 1 }
          else acc := { acc with problems := acc.problems ++
            [s!"return from {v.region}: {r} stored {reprStr held}, recorded {reprStr (recorded got owner e)}"] }
    else if f.point.phase == 0 then
      for r in (usedRefs w.reads.f [f.point.pos]).filter w.names.contains do
        if let some ps := stored st f.act r then
          let e := L.now w.reads f.act r
          if recorded st f.act e == some ps then acc := { acc with uses := acc.uses + 1 }
          else acc := { acc with problems := acc.problems ++
            [s!"use at {f.point.pos}: {r} stored {reprStr ps}, recorded {reprStr (recorded st f.act e)}"] }
  return acc

def follow (c : SiteCode) (flows : String → Option RefFlow) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Ledger → Machine SourcePt → Found → Found
  | 0, _, _, acc => { acc with problems := acc.problems ++ ["out of steps"] }
  | n + 1, L, m, acc =>
    let steps := (stepSources m).filterMap fun s => (stepAt c env m s).map (s, ·)
    match steps[pick n steps.length]? with
    | none => if m.ended.isSome then acc else { acc with problems := acc.problems ++ ["stopped"] }
    | some (s, after) =>
      let next := L.stepIn c (fun pt => flows pt.fn) m s after
      follow c flows env pick n next after (judge c flows L next m s after acc)

structure Case where
  program : Program
  skipped : List Listed := []
  /-- How many bindings are handed back, and at least how many references
  the launches read. -/
  returns : Nat
  launches : Nat

/-- Compare every step under each choice of overlap for the outer and the
inner sites, and each of the three schedules. -/
def Case.wrong (x : Case) : List String :=
  let p := x.program
  let c := p.code
  let table := p.source.fns.map fun f => (f.name, some (RefFlow.of (.of c.base.params p.source f)))
  let flows := fun fn => (table.lookup fn).join
  wrongWithSkipped p x.skipped ++
    ([(false, false), (true, true), (true, false), (false, true)].flatMap fun (outer, inner) =>
      let env : Env := { overlap := fun origin _ => if origin.isEmpty then outer else inner }
      picks.zipIdx.flatMap fun (pick, i) =>
        let got := follow c flows env.unordered pick fuel {} (Machine.start c) {}
        let counts := if got.returns == x.returns && x.launches ≤ got.launches && 0 < got.uses then []
          else [s!"{got.returns} returns, {got.launches} launches, {got.uses} uses"]
        (got.problems.take 3 ++ counts).map fun msg =>
          s!"{p.name}, outer {outer}, inner {inner}, schedule {i}: {msg}")

def run (first : SPos) (count : Nat) : SourceSite := { fn := "main", first, count }

def loops (range : String) (body : List String) : List String :=
  [s!"  for (i in {range}) \{"] ++ body ++ ["  }"]

/-- A member is a loop that rebinds the reference. -/
def looped (range : String) (slot : Nat) : Program :=
  { name := s!"a loop over {range} hands back its last binding"
    source := mainOf ([array "a" 4, "  let r = &a[0_u64];"] ++ loops range ["    set r = &a[i];"] ++
      ["  let k = 4_u64;", "  let v = r^;", "  let j = 5_u64;"])
    sites := some [run [2] 2, run [4] 2]
    watch := [("r", [1], refToElement [0] slot), ("v", [4], u64V 0)] }

/-- The loop is a member of a group inside a member, so its header record
crosses two hand-backs. The alias outlives the binding it was formed from. -/
def aliased : Program :=
  { name := "an alias of a loop's target crosses two layers after its source is rebound"
    source := mainOf ([array "a" 4, "  let x = 1_u64;", "  let r = &a[0_u64];", "  let q = &a[0_u64];",
      "  if x == 1_u64 {"] ++ loops "0_u64..3_u64" ["    set r = &a[i];"] ++
      ["    let k = 4_u64;", "    set q = r;", "    set r = &a[3_u64];", "  }", "  let z = 3_u64;",
        "  let v = q^;", "  let w = r^;"])
    sites := some [run [4] 2, run [4, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 3), ("q", [3], refToElement [0] 2)] }

/-- The key belongs to a reference that ends with the member. -/
def privateHolder : Program :=
  { name := "the header record of a member's own reference goes with what was formed from it"
    source := mainOf ([array "a" 4, "  let x = 1_u64;", "  let r = &a[0_u64];", "  if x == 1_u64 {",
      "    let p = &a[0_u64];"] ++ loops "0_u64..3_u64" ["    set p = &a[i];"] ++
      ["    set r = p;", "  }", "  let z = 3_u64;", "  let v = r^;", "  let j = 5_u64;"])
    sites := some [run [3] 2, run [5] 2]
    watch := [("r", [2], refToElement [0] 2)] }

/-- The groups are launched again in each iteration. `q` keeps the target `r`
had in the iteration before, and the header is reached again in between. -/
def relaunched : Program :=
  { name := "groups launched in each iteration hand back the binding of that iteration"
    source := mainOf ([array "a" 4, "  let r = &a[3_u64];", "  let q = r;"] ++
      loops "0_u64..3_u64" ["    set q = r;", "    let k = 4_u64;", "    set r = &a[i];", "    let m = 5_u64;",
        "    let u = q^;", "    let n = 6_u64;"] ++ ["  let v = q^;", "  let w = r^;"])
    sites := some [run [3, 0, 0] 2, run [3, 0, 2] 2, run [3, 0, 4] 2, run [4] 2]
    watch := [("r", [1], refToElement [0] 2), ("q", [2], refToElement [0] 1)] }

/-- The first statement of a plain loop's body passes the header. Here it
launches a group, so preparation and launch both stand at the header. -/
def headerLaunch : Program :=
  { name := "a group launched at a plain loop's header, inside a member"
    source := mainOf [array "a" 4, "  let k = 0_u64;", "  let r = &a[3_u64];", "  let q = &a[3_u64];", "  loop {",
      "    set q = r;", "    let m = 1_u64;", "    set r = &a[k];", "    set k = k +wrap 1_u64;",
      "    if k == 3_u64 {", "      break;", "    }", "  }", "  let z = 3_u64;", "  let v = q^;", "  let w = r^;"]
    sites := some [run [4] 2, run [4, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 2), ("q", [3], refToElement [0] 1)] }

/-- The second round takes no assignment and must keep what the first handed back. -/
def laterSkip : Program :=
  { name := "a later round without an assignment keeps the binding handed back before"
    source := mainOf ([array "a" 4, "  let r = &a[0_u64];", "  for (n in 0_u64..2_u64) {", "    if n == 0_u64 {"] ++
      loops "0_u64..3_u64" ["      set r = &a[i];"] ++ ["    }", "    let k = 4_u64;", "    let u = r^;",
        "    let m = 5_u64;", "  }", "  let v = r^;", "  let j = 5_u64;"])
    sites := some [run [2, 0, 0] 2, run [2, 0, 2] 2, run [3] 2]
    watch := [("r", [1], refToElement [0] 2)] }

/-- Two references exchange their targets through a third. -/
def exchange : Program :=
  { name := "two references exchanged through a member's own copy"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[i];", "  let q = &a[2_u64];",
      "  if i == 1_u64 {", "    let t = r;", "    set r = q;", "    set q = t;", "  }", "  let z = 3_u64;",
      "  set i = 0_u64;", "  let v = r^;", "  let w = q^;"]
    sites := some [run [4] 2, run [7] 2]
    watch := [("r", [2], refToElement [0] 2), ("q", [3], refToElement [0] 1)] }

/-- The groups stand in a function that a member of the caller's group calls. -/
def called : Program :=
  { name := "a group in a function called by a member"
    source := programOf ["alias exit_status = std::process::exit_status;",
      "fn f(p: &Array<u64, 4>) -> result: unit writes(p) {", "  let i = 2_u64;", "  let s = &p^[0_u64];",
      "  set s = &p^[i];", "  let k = 4_u64;", "  set i = 3_u64;", "  set s^ = 7_u64;", "  let j = 5_u64;",
      "  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 4,
      "  f(p: &a);", "  let z = 1_u64;", "  return exit_status(code: 0_u8);", "}"]
    sites := some [run [1] 2, { fn := "f", first := [2], count := 2 }, { fn := "f", first := [5], count := 2 }]
    watch := [("a", [0], cells [0, 0, 7, 0])], refers := true }

/-! ## Groups beside loops and calls -/

def beside : List Case := [
  { program := looped "0_u64..3_u64" 2, returns := 1, launches := 1 },
  { program := looped "2_u64..2_u64" 0, returns := 1, launches := 1 },
  { program := aliased, returns := 3, launches := 2 },
  { program := privateHolder, returns := 1, launches := 1 },
  { program := relaunched, returns := 6, launches := 5 },
  { program := laterSkip, returns := 2, launches := 3 },
  { program := called, returns := 1, launches := 1 }]

/-! ## Nested groups and several writers -/

/-- Three layers, each handing the binding to the one that launched it. -/
def threeLayers : Program :=
  { name := "a binding crosses three layers"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  if i == 1_u64 {",
      "    if i == 1_u64 {", "      set r = &a[i];", "      let k = 4_u64;", "    }", "    let m = 5_u64;", "  }",
      "  let z = 3_u64;", "  set i = 2_u64;", "  let v = r^;", "  let j = 5_u64;"]
    sites := some [run [3] 2, run [3, 0, 0] 2, run [3, 0, 0, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

/-- Both arms have a group. Only the second runs. -/
def bothArms : Program :=
  { name := "a group in each arm"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  if i == 0_u64 {",
      "    set r = &a[3_u64];", "    let k = 4_u64;", "  } else {", "    set r = &a[i];", "    let k = 4_u64;", "  }",
      "  let z = 3_u64;", "  set i = 2_u64;", "  let v = r^;", "  let j = 5_u64;"]
    sites := some [run [3] 2, run [3, 0, 0] 2, run [3, 1, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

/-- The writer is the last member of both groups, and more follows each. -/
def lastWriter : Program :=
  { name := "the last member of each group hands back"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let z = 3_u64;",
      "  if i == 1_u64 {", "    let k = 4_u64;", "    set r = &a[i];", "    let m = 5_u64;", "  }", "  set i = 2_u64;",
      "  let v = r^;", "  let j = 5_u64;"]
    sites := some [run [3] 2, run [4, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

/-- Two members hand back different names, beside one that hands back none. -/
def twoWriters : Program :=
  { name := "two members of one group hand back two names"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let q = &a[0_u64];",
      "  set r = &a[i];", "  set q = &a[2_u64];", "  let z = 3_u64;", "  set i = 3_u64;", "  let v = r^;",
      "  let w = q^;"]
    sites := some [run [4] 3, run [8] 2]
    watch := [("r", [2], refToElement [0] 1), ("q", [3], refToElement [0] 2)] }

/-- No binding ends with the block, so the inner group resumes behind it,
outside the member that launched it. That member then returns with what its
own group handed back. -/
def endingBare : Program :=
  { name := "the last statement of a member's block hands back and no binding ends"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let u = 0_u64;", "  let z = 3_u64;",
      "  if i == 1_u64 {", "    set u = 4_u64;", "    set r = &a[i];", "  }", "  set i = 2_u64;", "  let v = r^;",
      "  let j = 5_u64;"]
    sites := some [run [4] 2, run [5, 0, 0] 2, run [7] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

/-- The same block in no member's group. -/
def endingAlone : Program :=
  { endingBare with
    name := "the last statement of a block in no group hands back"
    sites := some [run [5, 0, 0] 2, run [7] 2] }

/-! ## Groups that end their block with the writer and end a binding -/

/-- The inner group ends its block with the statement that binds `r`, and
the block's end ends `k`. Control then resumes at that statement, to take its
edge (`runLeavePhase`, `FnReads.completion`). -/
def endingWriter : Program :=
  { name := "the last statement of a member's block hands back"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let z = 3_u64;",
      "  if i == 1_u64 {", "    let k = 4_u64;", "    set r = &a[i];", "  }", "  set i = 2_u64;", "  let v = r^;",
      "  let j = 5_u64;"]
    sites := some [run [3] 2, run [4, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

/-- Without the outer group the block still leaves at the writer. -/
def endingWriterAlone : Program :=
  { endingWriter with
    name := "the last statement of a block in no group hands back and a binding ends"
    sites := some [run [4, 0, 0] 2, run [6] 2] }

def within : List Case := [
  { program := exchange, returns := 2, launches := 2 },
  { program := threeLayers, returns := 3, launches := 1 },
  { program := bothArms, skipped := [([3, 0, 0], 2, .run)], returns := 2, launches := 1 },
  { program := lastWriter, returns := 2, launches := 1 },
  { program := twoWriters, returns := 2, launches := 2 },
  { program := endingBare, returns := 2, launches := 1 },
  { program := endingAlone, returns := 1, launches := 1 },
  { program := headerLaunch, returns := 5, launches := 2 },
  { program := endingWriter, returns := 2, launches := 1 },
  { program := endingWriterAlone, returns := 1, launches := 1 }]

/-- The same with the assignment in a conditional that ends the block. Where
the group resumes the table has no target of `r` (`FnReads.completion`), so
`transfers` refuses the group. -/
def endingBranch : Program :=
  { name := "a conditional that hands back ends a member's block"
    source := mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let z = 3_u64;",
      "  if i == 1_u64 {", "    let k = 4_u64;", "    if i == 1_u64 {", "      set r = &a[i];", "    }", "  }",
      "  set i = 2_u64;", "  let v = r^;", "  let j = 5_u64;"]
    sites := some [run [3] 2, run [4, 0, 0] 2, run [6] 2]
    watch := [("r", [2], refToElement [0] 1), ("i", [1], u64V 2)] }

def ending : List Case := [{ program := endingBranch, returns := 2, launches := 1 }]

#eval show IO Unit from do
  let problems := (beside ++ within ++ ending).flatMap Case.wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- Whether a launch notices that the starter lacks the header records named
after `holder`. The binding that needs them has another name. -/
def needsHeader (p : Program) (holder : String) : Bool :=
  let c := p.code
  match flowOf c.base.params p.source p.source.entryPt with
  | none => false
  | some w =>
    let cut := fun (L : Ledger) (act : ActId) (key : String) =>
      if act == ([], 0) && key.startsWith (holder ++ "@") then none else L.headers act key
    let without := fun (L : Ledger) => { L with headers := cut L }
    let rec go : Nat → Ledger → Machine SourcePt → Bool
      | 0, _, _ => false
      | n + 1, L, m =>
        match (stepSources m).findSome? fun s => (stepAt c taking.unordered m s).map (s, ·) with
        | none => false
        | some (s, after) =>
          let next := L.stepIn c (fun _ => some w) m s after
          let seen := judge c (fun _ => some w) (without L) next m s after {}
          seen.problems.any (·.startsWith "launch") || go n next after
    go fuel {} (Machine.start c)

#guard needsHeader aliased "r"
#guard needsHeader privateHolder "p"
#guard !needsHeader threeLayers "r"

/-- Every source condition of `ReferenceRun.listings` that is computed. -/
def accepted (c : SiteCode) : Bool :=
  c.separateOutputs && (c.siblingCopies && (c.transfers && (c.entryCopies &&
    (OuterReferencesRunTesting.sourceOk c && (c.nestedOutputs && (c.localEntries && c.nestedResume))))))

/-- What `accepted` admits is what the listing theorem takes, with nothing
left for the caller to supply. -/
theorem listings {p : Program} (ok : accepted p.code = true) : ReferenceRun.Listings p.code := by
  simp only [accepted, Bool.and_eq_true] at ok
  obtain ⟨sep, copies, pass, entry, source, nested, near, vis⟩ := ok
  exact ReferenceRun.listings
    ⟨⟨sep, copies, pass, entry⟩, OuterReferencesRunTesting.source source, nested, near⟩ vis

#print axioms listings

/-- The conditions that fail, by name. -/
def refusals (c : SiteCode) : List String :=
  [("separateOutputs", c.separateOutputs), ("siblingCopies", c.siblingCopies), ("transfers", c.transfers),
    ("entryCopies", c.entryCopies), ("source", OuterReferencesRunTesting.sourceOk c),
    ("nestedOutputs", c.nestedOutputs), ("localEntries", c.localEntries),
    ("nestedResume", c.nestedResume)].filterMap fun (name, ok) => if ok then none else some name

#guard (beside ++ within).all fun x => accepted x.program.code
#guard ending.all fun x => !accepted x.program.code

-- Each refused group fails the conditions named here and meets all the others.
#eval show IO Unit from do
  let whole : List (Program × List String) := (beside ++ within).map fun x => (x.program, [])
  let one : List (Program × List String) :=
    [(endingBranch, ["transfers"])]
  let problems := (whole ++ one).filterMap fun (p, expected) =>
    let got := refusals p.code
    if got == expected then none else some s!"{p.name}: refused by {got}, expected {expected}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- One line of a group changed at a time. Each breaks a condition that
[REF-1] or [PAR-2] gives the group, so the checks must refuse it. -/
def changedSource (writer sibling : String) : Source :=
  mainOf [array "a" 4, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let q = &a[0_u64];",
    writer, sibling, "  let z = 3_u64;", "  set i = 3_u64;", "  let v = r^;", "  let w = q^;"]

def changed (writer sibling : String) : SiteCode :=
  ({ twoWriters with source := changedSource writer sibling } : Program).code

#guard accepted (changed "  set r = &a[i];" "  set q = &a[2_u64];")
-- Two writers of one name, in either order.
#guard !accepted (changed "  set r = &a[i];" "  set r = &a[2_u64];")
-- The second member reads, or forms from, what the first hands back.
#guard !accepted (changed "  set r = &a[i];" "  set q = r;")
#guard !accepted (changed "  set r = &a[i];" "  set q = &r^;")
#guard !accepted (changed "  set r = &a[i];" "  let u = r^;")
-- The first reads what the second hands back.
#guard !accepted (changed "  let u = q^;" "  set q = &a[2_u64];")
-- The new binding names what the sibling declares. The ledger follows it, so
-- the checks of the references accept it. The judgment of the group refuses
-- it [PAR-2].
#guard accepted (changed "  let u = 7_u64;" "  set q = &u;")
#guard !(derived (changedSource "  let u = 7_u64;" "  set q = &u;")).contains ([4], 3, .run)

/-- Both arms of a conditional deliver a reference, one through a local copy,
and a later group rebinds it. -/
def delivering : SiteCode :=
  ({ twoWriters with
      source := mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  let r = if x == 0_u64 {", "    let t = &x;",
        "    give t;", "  } else {", "    give &y;", "  }", "  let k = 1_u64;", "  let v = r^;", "  set r = &y;",
        "  let j = 2_u64;", "  let w = r^;"]
      sites := some [run [2] 2, run [5] 2] } : Program).code

#guard accepted delivering

/-! ## One target outside the member and one inside

The record of a variable is its last binding alone, so the ledger and the
machine still agree on each run. The checks see both targets and refuse. -/

/-- One arm binds `r` to an element of `a`. The other binds it to `inner`,
which may be the arm's own `t`. -/
def mixedSource (i : Nat) (inner : String) : Source :=
  mainOf [array "a" 4, s!"  let i = {i}_u64;", "  let r = &a[0_u64];", "  if i == 1_u64 {", "    set r = &a[i];",
    "  } else {", "    let t = 3_u64;", s!"    set r = &{inner};", "  }", "  let z = 3_u64;", "  let j = 5_u64;"]

def mixed (i : Nat) (inner : String) : Program :=
  { twoWriters with source := mixedSource i inner, sites := some [run [3] 2] }

/-- For each target of `r` at the exits of the conditional, whether it lies
outside (`RefFlow.outsideRoot`). -/
def exitRoots (src : Source) : List Bool :=
  ((src.fn? "main").map fun f =>
    let w := RefFlow.of (.of DerivedSites.params src f)
    let m : SoloMember := .statement [3] [3]
    w.table.flatMap fun (n, _) =>
      if w.leavesRegion m n then
        (w.reads.allAfter n.1 (w.reads.stepAt w.names n) false (w.at_ n) (w.at_ n) (binderName "r" [2])).map
          (w.outsideRoot m)
      else []).getD []

/-- At each return, what the stored places decide and what the record does. -/
def decisions (p : Program) : List (Bool × Bool) :=
  let c := p.code
  let w := flowOf c.base.params p.source p.source.entryPt
  let rec go : Nat → Ledger → Machine SourcePt → List (Bool × Bool)
    | 0, _, _ => []
    | n + 1, L, m =>
      match (stepSources m).findSome? fun s => (stepAt c taking.unordered m s).map (s, ·) with
      | none => []
      | some (s, after) =>
        let here := match rowFrame? m s with
          | some f => match f.point.caller with
            | some (.member v) => if f.point.phase == memberReturnPhase then
                v.bound.map fun r => (v.delivers f.act m.store r, L.sends v f.act r) else []
            | _ => []
          | none => []
        here ++ go n (L.stepIn c (fun _ => w) m s after) after
  go fuel {} (Machine.start c)

def covers (x : Listed) (i : Nat) : Bool := x.1.length == 1 && x.1.all (· ≤ i) && x.1.all (i < · + x.2.1)

-- Both targets outside: the group is admitted and selected.
#guard !(exitRoots (mixedSource 1 "a[2_u64]")).isEmpty && (exitRoots (mixedSource 1 "a[2_u64]")).all id
#guard accepted (mixed 1 "a[2_u64]").code && (derived (mixedSource 1 "a[2_u64]")).any (covers · 3)
-- One inside: the exit check refuses the group, whichever arm runs.
#guard (exitRoots (mixedSource 1 "t")).contains true && (exitRoots (mixedSource 1 "t")).contains false
#guard [0, 1].all fun i => !(mixed i "t").code.transfers && !(derived (mixedSource i "t")).any (covers · 3)
-- What would happen at the return of the refused group.
#guard decisions (mixed 1 "t") == [(true, true)]
#guard decisions (mixed 0 "t") == [(false, false)]
#guard decisions (mixed 0 "a[2_u64]") == [(true, true)]

namespace CopyInterval

private def receiver := Root.binding ([], 0) "r"
private def saved := Root.binding ([0], 0) "r"
private def oldTarget := Place.binding ([], 0) "a"
private def newTarget := Place.binding ([], 0) "b"

private def bindAt (r : Root) (p : Place) : Event :=
  ⟨r.strand?.getD [], .refBind r [p] ⟨none, []⟩, [], false⟩

private def bound : History := #[bindAt receiver oldTarget]
private def invalidated : History :=
  bound.push ⟨[], .access { kind := .consume, place := oldTarget }, [], false⟩
private def rebound := invalidated.push (bindAt receiver newTarget)
private def copied := rebound.push (bindAt saved newTarget)

/-- Check the source at the cut before the copy. A fresh binding makes
the receiver valid again without restoring the original selection. Ending
the receiver's scope leaves the private copy alone. -/
theorem beforeCopy :
    refValid bound receiver = true ∧
    lastBind invalidated receiver = lastBind bound receiver ∧
    refValid invalidated receiver = false ∧
    refValid rebound receiver = true ∧
    lastBind rebound receiver = some (2, [newTarget], ⟨none, []⟩) ∧
    lastBind rebound saved = none ∧
    lastBind copied saved = some (3, [newTarget], ⟨none, []⟩) ∧
    refValid copied saved = true ∧
    let ended := copied.push ⟨[], .scopeEnd [receiver], [], false⟩
    refValid ended receiver = false ∧ refValid ended saved = true := by
  decide +kernel

end CopyInterval

end ReferenceHandBackTesting
