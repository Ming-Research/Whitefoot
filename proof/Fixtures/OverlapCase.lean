import Whitefoot.OverlapCase
import Whitefoot.OverlapCaseWalk

/-!
# Runs of the first case of automatic overlap

`Whitefoot/OverlapCase.lean` states, of
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`, its
acceptance, the site the judgment of [PAR-1] derives for it and for two
controls, and what every execution of its code with that site does. Every
statement is proved: item #1227 proved the statements of acceptance, sites
and permission (`Whitefoot/OverlapCaseProof/`), and item #1228 those about
its executions from the kernel's walks (`Whitefoot/OverlapCaseWalk.lean`,
`Whitefoot/OverlapCaseResults.lean`).

The checks here that the runs can fail, beyond what the proved statements
say: the views the judgment reads are the reads and writes each statement
makes, its arguments' included; and a site forced onto either control,
which the judgment refuses, gives results the source executed in order does
not, by the test of an end the walks of the case read (`endsAlike`). The
forced site of the control whose calls write one binding ends alike its
source in order where it overlaps nothing, and not where it overlaps, so
that test tells an overlap's result from another program's.
-/

namespace OverlapCaseProbe

open Kernel

/-! ## The controls and the views -/

-- Each control differs from the case only at its calls' lines.
#guard ((overlapCaseLines.zip sameBindingLines).filter fun (a, b) => a != b).length == 1
#guard ((overlapCaseLines.zip operandReadLines).filter fun (a, b) => a != b).length == 2

/-- The views of the run of a source's two calls of `main`, at index 2 and 3
of its body. -/
def callViews (src : Source) : Option (List (Member SitePlace × Bool)) :=
  SourceSite.members overlapCaseParams src { fn := "main", first := [2], count := 2 }

/-- A binding of `main` by its source name and the index of its `let`. -/
def boundAt (x : String) (i : Nat) : Option SitePlace := some (.binding (binderName x [i]))

/-- The views of the case's two calls, each with whether the stand-in
proves its obligations: a write of `left`, and a write of `right`. -/
def caseViews : List (List (FootAccess SitePlace) × Bool) :=
  [([{ use := .write, place := boundAt "left" 0 }], true),
   ([{ use := .write, place := boundAt "right" 1 }], true)]

/-- The views of the second control's two calls: a write of `right`; and a
write of `left` with a read of `right`, its value argument. -/
def operandReadViews : List (List (FootAccess SitePlace) × Bool) :=
  [([{ use := .write, place := boundAt "right" 1 }], true),
   ([{ use := .write, place := boundAt "left" 0 }, { use := .read, place := boundAt "right" 1 }], true)]

/-- The accesses of members' views, each by the place it names alone. -/
def named (ms : List (Member SitePlace × Bool)) : List (List (FootAccess SitePlace) × Bool) :=
  ms.map fun (x, ok) =>
    (x.accesses.map fun a => { a with place := a.place.map fun p => { place := p.place, mayHold := p.mayHold } }, ok)

-- The views are what each statement reads and writes, with the stand-in
-- proving their obligations: the case's calls write `left` and `right`
-- through their callee's row, each with no other access, and the second
-- control's later call writes `left` and reads `right` as its value
-- argument.
#guard (callViews overlapCaseSource).map named == some caseViews
#guard (callViews operandReadSource).map named == some operandReadViews

-- Compare the actual destinations alongside the judgment on the same pair.
def writePair (src : Source) : Option (Bool × Bool) := do
  let ms ← callViews src
  let [(left, true), (right, true)] := ms | none
  let [a] := left.accesses | none
  let [b] := right.accesses | none
  guard (a.use == .write && b.use == .write)
  let x ← sitePlace? [] 0 0 (← a.place)
  let y ← sitePlace? [] 0 1 (← b.place)
  return (x == y, (SiteView.run (ms.map (·.1))).permits (judgesOf overlapCaseParams src ms))

#guard writePair overlapCaseSource == some (false, true)
#guard writePair sameBindingSource == some (true, false)

-- A node outside the atom's and the call's forms keeps the use its own row
-- gives and loses only its place: a `place` row's read stays a read, an
-- `ordinary_let_rhs` row's write a write.
#guard (overlapCaseSource.fn? "main").map (fun f =>
    let c := MemberCtx.of overlapCaseParams overlapCaseSource f [] (.statement [2] [2])
    [Tree.node "place" [], .node "ordinary_let_rhs" []].map (c.treeAccesses [2] 1 true)) ==
  some [[{ use := .read, place := none }], [{ use := .write, place := none }]]

-- No member may wait, leaves its statement or reaches a type other than a
-- scalar.
#guard (callViews overlapCaseSource).all fun ms =>
  ms.all fun (x, _) => !x.mayWait && !x.leaves && x.calls.isEmpty

/-! ## A reference passed on may depend on key sets -/

/-- A call that passes the reference `argument` to a function whose effect
row is `row`, beside a call that writes `left`. The lines `after` follow the
one that forms `named`. -/
def passedReference (argument row : String) (after : List String := []) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn peek(slot: &u64) -> result: unit " ++ row ++ " {",
    "  return unit;",
    "}",
    "",
    "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
    "  set slot^ = value;",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let left = 0_u64;",
    "  let right = 0_u64;",
    "  let named = &right;"] ++ after ++ [
    "  peek(slot: " ++ argument ++ ");",
    "  store(slot: &left, value: 5_u64);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))

-- The callee declares no access, so only the read of what the reference may
-- depend on can refuse the overlap [PAR-1]; a borrow of a binding with no step
-- depends on no key set, by itself or as the reference a variable was formed
-- with or was last bound to, and its pair is a site. The two `let` statements of
-- words are a site too, and the statement that forms `named` joins the pair where
-- neither call uses it.
#guard sitesOf overlapCaseParams (passedReference "named" "pure") ==
  [overlapCaseLets, { fn := "main", first := [3], count := 2 }]
#guard sitesOf overlapCaseParams (passedReference "&right" "pure") ==
  [overlapCaseLets, { fn := "main", first := [2], count := 3 }]
#guard sitesOf overlapCaseParams (passedReference "named" "pure" ["  set named = &right;"]) ==
  [overlapCaseLets, { fn := "main", first := [4], count := 2 }]

/-! ## A call that writes a shared handle is no member -/

/-- Two adjacent calls that write two bindings through a parameter of the
reference type to `held`. -/
def writesThrough (held : String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn renew(slot: &" ++ held ++ ") -> result: unit writes(slot) {",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let left = 0_u64;",
    "  let right = 0_u64;",
    "  renew(slot: &left);",
    "  renew(slot: &right);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"])))

-- The writes are of two bindings, so only the type of what they write
-- refuses the second source's calls [PAR-1].
#guard sitesOf overlapCaseParams (writesThrough "u64") == overlapCaseLets :: overlapCaseSites
#guard sitesOf overlapCaseParams (writesThrough "Shared<u64>") == [overlapCaseLets]

/-! ## A requirement of the callee is an obligation of the call's member -/

/-- The case with a contract of these clauses on `store`. -/
def contracted (clauses : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes (overlapCaseLines.flatMap fun l =>
    if l == "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {" then
      ["fn store(slot: &u64, value: u64) -> result: unit writes(slot) contract {"] ++ clauses ++ ["} {"]
    else [l]))))

-- Every source below makes the case's accesses, so only the requirement of
-- the callee can refuse the overlap. The calls pass 3 and 5, so one bound holds
-- of both and the other of the first alone; a postcondition is no obligation of
-- the call [PAR-1, CALL-6].
#eval show IO Unit from do
  let cases : List (List String × List Bool) := [
    (["  ensures slot^ == value;"], [true, true]),
    (["  requires value <= 9_u64;"], [true, true]),
    (["  requires value <= 4_u64;"], [true, false]),
    (["  requires value <= 4_u64;", "  ensures slot^ == value;"], [true, false])]
  let problems := cases.filterMap fun (clauses, proved) =>
    let src := contracted clauses
    let views := (callViews src).map named
    let sites := sitesOf overlapCaseParams src
    if views == some ((caseViews.map (·.1)).zip proved) &&
        sites == overlapCaseLets :: (if proved.all id then overlapCaseSites else []) then none
    else some s!"{clauses}: {views.map (·.map (·.2))}, {reprStr sites}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-! ## A site forced onto a control gives another result -/

/-- A control's code with the run of its two calls forced into a site, which
the judgment refuses. -/
def forced (src : Source) : SiteCode :=
  ⟨{ source := src, params := overlapCaseParams }, overlapCaseSites⟩

/-- The machine a source executed in order ends at within `n` steps. -/
def controlEndWithin (n : Nat) (src : Source) : Option (Machine SourcePt) :=
  let c : SourceCodeK := { source := src, params := overlapCaseParams }
  match runFrom c ({} : Env) n (Machine.start c) with
  | .ended _ m => some m
  | _ => none

/-- The machine a control's source executed in order ends at. -/
def controlEnd (src : Source) : Option (Machine SourcePt) := controlEndWithin 40 src

/-- Whether every interleaving of a control's forced site under `env`, with
every order open, ends within 20 steps alike the control's source in order
(`endsAlike`): with its store, its end and its external history. -/
def forcedAlike (src : Source) (env : Env) : Bool :=
  walk (forced src) env.unordered (fun _ => true) (fun _ _ => ())
    (fun _ m => endsAlike (controlEnd src) m) 20 () (Machine.start (forced src))

-- Both controls run in order to an end. The control whose calls write one
-- binding ends, with its site forced, alike its source in order where the
-- site is not taken, and not where it is: taken, some interleaving leaves 3
-- in `left`, where the source leaves 5.
#guard (controlEnd sameBindingSource).isSome
#guard forcedAlike sameBindingSource {}
#guard !forcedAlike sameBindingSource overlapTaken
#guard anyWithin (forced sameBindingSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 3))) 20
  (Machine.start (forced sameBindingSource))

-- The source and the declined site must read the 1 the first call wrote
-- to `right`. Forcing the refused overlap lets the read race with the
-- write, so both 0 and 1 must be possible in `left`.
#guard (controlEnd operandReadSource).isSome
#guard forcedAlike operandReadSource {}
#guard !forcedAlike operandReadSource overlapTaken
#guard match controlEnd operandReadSource with
  | some m₀ => m₀.store.get? overlapCaseLeft == some (.owned (.int 64 false 1))
  | none => false
#guard anyWithin (forced operandReadSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 0))) 20
  (Machine.start (forced operandReadSource))
#guard anyWithin (forced operandReadSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 1))) 20
  (Machine.start (forced operandReadSource))
#guard walk (forced operandReadSource) overlapTaken.unordered (fun _ => true) (fun _ _ => ())
  (fun _ m => m.ended.isSome && races m.trace) 20 () (Machine.start (forced operandReadSource))

/-! ## The host's termination

The host may terminate the case at any step before its one host effect, the
end, with a status of its own [HOST-2]. Under the choice that takes the site
and an environment whose host terminates after no host effect with status 7,
executions the host ends show why `OverlapCaseEnds`,
`OverlapCaseMembersReturn` and both forms of `OverlapCaseKeepsInOrder` take
`m.endedByHost = false`: one ends with the host's status, one with a taken
member not completed, and one with `right` holding 5 while `left` holds 0
(`RightBeforeLeft`), a store no execution of the source in order reaches
(`OverlapCaseOverlapShows`). An ended machine takes no step
(`endedTakesNoStep`), so each is final. Under the same choice with no
termination, no machine within 20 steps is one the host ended. -/

/-- The choice that takes the site, the host terminating after no host
effect with status 7. -/
def hostEndsTaken : Env :=
  { overlapTaken with inputs := { termination := some (0, .owned (exitStatusValue 7)) } }

/-- Whether the host has ended the execution with status 7. -/
def endedByHost7 (m : Machine SourcePt) : Bool :=
  m.endedByHost && m.ended == some [(.owned (exitStatusValue 7))]

#guard anyWithin overlapCaseCode hostEndsTaken.unordered endedByHost7 1 (Machine.start overlapCaseCode)
#guard anyWithin overlapCaseCode hostEndsTaken.unordered (fun m => endedByHost7 m && !membersCompleteTest m) 20
  (Machine.start overlapCaseCode)
#guard anyWithin overlapCaseCode hostEndsTaken.unordered
  (fun m => endedByHost7 m && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 0)) &&
    m.store.get? overlapCaseRight == some (.owned (.int 64 false 5))) 20
  (Machine.start overlapCaseCode)
#guard !anyWithin overlapCaseCode overlapTaken.unordered (·.endedByHost) 20 (Machine.start overlapCaseCode)

/-! ## A site whose members do not follow each other -/

/-- Two adjacent calls, the second of which reads a started call's result, so
that the join stands between them [WAIT-3]. -/
def joinedBetween : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn give_back(x: u64) -> result: u64 pure waits {",
    "  return x;",
    "}",
    "",
    "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
    "  set slot^ = value;",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure waits {",
    "  let left = 0_u64;",
    "  let right = 0_u64;",
    "  let x = spawn give_back(x: 7_u64);",
    "  store(slot: &left, value: 1_u64);",
    "  store(slot: &right, value: x);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"])))

/-- The source's code with the two calls supplied as a site. -/
def joinedSite : SiteCode :=
  ⟨{ source := joinedBetween, params := overlapCaseParams }, [{ fn := "main", first := [3], count := 2 }]⟩

/-- The stops of a run in order, and where it stands. -/
def stopped (c : SiteCode) : Option (List (StrandId × Stop) × List (List SourcePt)) :=
  match Kernel.run c {} 2000 with
  | .stopped stops m => some (stops, m.strands.map fun st => st.frames.map (·.point))
  | _ => none

-- The judgment derives no such site of the two calls, and the source runs to its end. The
-- supplied one does not launch: the machine would go from the first member to
-- the second and never join the started call between them.
#guard (sitesOf overlapCaseParams joinedBetween).all fun s => !s.positions.contains [3]
#guard (controlEndWithin 2000 joinedBetween).isSome
#guard match Code.rowAt joinedSite { fn := "main", pos := [3] } ([], 0) with
  | .outside why => why == "a member that the next does not directly follow"
  | _ => false
#guard match stopped joinedSite with
  | some (stops, points) => points.contains [{ fn := "main", pos := [3] }] && stops.any fun
      | ([], .stuck why) => why == "a member that the next does not directly follow"
      | _ => false
  | none => false

end OverlapCaseProbe
