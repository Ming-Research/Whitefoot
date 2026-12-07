import Lean.Data.Json
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.OldRelations

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`), through the provisional rows of
`Fixtures/OldFragment.lean`. Each `run` case must end its execution with its
expected exit status, and each `accept` case must reach no stuck stop within
the step budget. The other cases are not run: a `reject` case has no
execution.

Each relation an accept or run case writes, a requirement, a postcondition, a
loop header invariant or an invariant statement, must be formed at its place
under part L7's REL-5 (`Fixtures/OldRelations.lean`). While the machine runs
such a case, a monitor evaluates with part L7's meaning each instance where
REL-3's place table owes it: a function's requirements at the first point of
each of its activations, its postconditions at each return, with its
parameters at entry and its result binder holding the returned value, a
loop's header invariants at each input of its header, and an invariant
statement at the point the transfer that passes it reaches, in that state,
since it makes no step. Such a case runs on the same rows with each point
carrying what the walk to it passed (`Watched`), so that each step tells the
monitor what it owes. Every case is accepted, so by SAFE-2 each instance
holds at each arrival, its owed reads defined; one that does not fails the
case. This catches a meaning that makes a true instance false, and not one
that makes a false instance true, which the probes of
`Fixtures/Relations.lean` catch. The monitor prints, for each place, the
relations written, those evaluated at least once and the instances
evaluated, fails when a place has none evaluated, and lists each relation
never evaluated. Before the cases it
runs its own probe, `entryProbe`, whose postcondition reads a parameter its
function sets, which no case of the fragment reaches.
-/

open Kernel

/-- The steps a case may take, as the older model's comparison allows. -/
def budget : Nat := 10000000

def ofChars (cs : List Char) : String :=
  cs.foldl String.push ""

def stopText : Stop → String
  | .waits _ => "waits"
  | .exhausted => "exhausted"
  | .ended => "ended"
  | .stuck why => s!"stuck: {why}"

def describe {P : Type} : Outcome P → String
  | .ended _ _ => "ended with a value that reports no exit status"
  | .stopped ss _ => "stopped, " ++ ", ".intercalate (ss.map fun (s, x) => s!"strand {s} {stopText x}")
  | .outOfFuel _ => s!"took {budget} steps without ending"

/-- What the checks read of a run's outcome: the value it ended with, whether
a strand stopped stuck, and the outcome as a report describes it. -/
structure Ending where
  value : Option Held
  stuck : Bool
  text : String

def Ending.of {P : Type} (o : Outcome P) : Ending :=
  { value := match o with
      | .ended h _ => some h
      | _ => none,
    stuck := match o with
      | .stopped ss _ => ss.any fun (_, x) => match x with | .stuck _ => true | _ => false
      | _ => false,
    text := describe o }

/-- A relation a case writes, prepared once for the monitor: its place among
the case's relations, where it is written, its name in reports, its
translation, the reads it owes [REL-4], and the bindings it reads, each with
its source name, binder name, type, and whether it is a parameter, which every
place reads at its value at entry [MSR-3, REL-3]. -/
structure Owed where
  index : Nat
  written : Fixture.Written
  key : String
  rel : Option Rel
  owed : List Term
  reads : List (String × String × Whitefoot.Ty × Bool)

/-- Prepare a written relation, the `index`th of its case. -/
def prepare (p : Whitefoot.Program) (index : Nat) (w : Fixture.Written) : Owed :=
  let rel := Fixture.ofOld w.rel
  let names := (((rel.map Rel.reads).getD []).filterMap Term.root?).eraseDups
  let tys := Fixture.scopeTysAt p w.fn w.pos
  let scope := Fixture.scopeAt w.fn w.pos
  let reads := names.filterMap fun x =>
    match List.lookup x scope, List.lookup x tys with
    | some b, some ty => some (x, b, ty, w.fn.params.any (·.name == b))
    | _, _ => none
  { index, written := w, key := w.key, rel, reads,
    owed := (rel.map fun r => (Stated.rel r).owedReads).getD [] }

/-- What the monitor knows of a case before it runs: each function's
relations. -/
structure Case where
  program : Whitefoot.Program
  rels : List (String × List Owed)
  count : Nat

/-- Prepare a case's relations. -/
def Case.of (p : Whitefoot.Program) : Case :=
  let written := p.fns.flatMap Fixture.fnRelations
  let owed := written.zipIdx.map fun (w, i) => prepare p i w
  { program := p,
    rels := p.fns.map fun f => (f.name, owed.filter (·.written.fn.name == f.name)),
    count := owed.length }

/-- A case's program as the monitor runs it: the rows of `Fixture.Prog`, each
point a row goes to carrying what the walk to it passed
(`Fixture.rowOfWith`), so that every step tells the monitor which loop
headers and invariant statements it passed. The points and steps are those
of `Fixture.Prog`. -/
structure Watched where
  program : Whitefoot.Program

/-- A point of a watched program, with what the walk to it passed. -/
abbrev WPt := Fixture.Pt × List Fixture.Passed

instance : Code Watched WPt where
  entry c :=
    match c.program.fn? "main" with
    | some f => Fixture.entryWith f
    | none => ({ fn := "main", pos := [] }, [])
  rowAt c pt act := Fixture.rowOfWith Prod.mk c.program pt.1 act

/-- What the monitor of one run keeps. -/
structure Watch where
  /-- The store at the entry of each activation that has not returned,
  newest first. -/
  entries : List (ActId × Store) := []
  /-- Whether each relation of the case was evaluated, by its index. -/
  evaluated : Array Bool := #[]
  /-- How many instances of each relation were evaluated, by its index. -/
  instances : Array Nat := #[]
  /-- Each instance that did not hold. -/
  failures : Array String := #[]

/-- A held value, as a report shows it. -/
def showHeld : Held → String
  | .owned (.int _ _ z) => toString z
  | .owned (.agg _ t ps) => s!"an aggregate with tag {t} and {ps.length} parts"
  | .owned _ => "a value"
  | .ref _ => "a reference"

/-- The roots a relation reads in an activation, each in the store its
place's row reads it in (`PlaceKind.storeOf`): a parameter at its value at
the activation's entry, any other binding at its value at the point. -/
def rootsOf (o : Owed) (act : ActId) (entry now : Store) : List (RootEntry Fixture.oldSetting) :=
  o.reads.filterMap fun (x, b, ty, param) =>
    let store := o.written.place.storeOf (if param then .parameter else .live) entry now
    (store.get? (Place.binding act b)).map fun h =>
      { name := x, root := .binding act b, held := h, ty }

/-- Evaluate one owed instance, with these roots besides the bindings it
reads. -/
def judge (w : Watch) (o : Owed) (act : ActId) (entry now : Store)
    (extra : List (RootEntry Fixture.oldSetting)) : Watch :=
  let w := { w with evaluated := w.evaluated.modify o.index fun _ => true,
                    instances := w.instances.modify o.index (· + 1) }
  let roots := extra ++ rootsOf o act entry now
  let fr : RelFrame Fixture.oldSetting := { entry, now, history := (), roots }
  let failed := fun (why : String) =>
    if w.failures.size ≥ 20 then w
    else
      let values := ", ".intercalate (roots.map fun e => s!"{e.name} = {showHeld e.held}")
      { w with failures := w.failures.push s!"{o.key}: {why}, with {values}" }
  match o.rel with
  | none => failed "not a relation of part L7"
  | some rel =>
    if !(o.owed.all fun t => t.definedIn Fixture.oldSetting fr) then
      failed "a read it owes is not defined"
    else
      match evalRel Fixture.oldSetting fr rel with
      | some true => w
      | some false => failed "it is false"
      | none => failed "it has no truth value"

/-- Evaluate the relations of one place of a function written at `pos`. -/
def judgeAll (c : Case) (w : Watch) (fn : String) (place : PlaceKind) (pos : Whitefoot.Pos)
    (act : ActId) (entry now : Store) (extra : List (RootEntry Fixture.oldSetting) := []) : Watch :=
  ((List.lookup fn c.rels).getD []).foldl (fun w o =>
    if o.written.place == place && o.written.pos == pos then judge w o act entry now extra else w) w

/-- Evaluate what a transfer passed, in the state where it lands: each
header's invariants and each invariant statement. -/
def passes (c : Case) (act : ActId) (fn : String) (passed : List Fixture.Passed) (now : Store)
    (w : Watch) : Watch :=
  if passed.isEmpty then w
  else
    let entry := (List.lookup act w.entries).getD now
    passed.foldl (fun w x =>
      match x with
      | .header q => judgeAll c w fn .headerInvariant q act entry now
      | .invariant q => judgeAll c w fn .localInvariant q act entry now) w

/-- The running frame of the machine's one strand. -/
def topFrame {P : Type} (m : Machine P) : Option (Kernel.Frame P) :=
  match m.strands with
  | [st] => st.frames.head?
  | _ => none

/-- At a return from the running frame `f`, evaluate its function's
postconditions over the store its return row leaves, before the activation's
bindings go, with its parameters at entry and its result binder holding the
returned value; then the activation's entry store is no longer kept. -/
def returned (c : Case) (st : Kernel.Strand WPt) (f : Kernel.Frame WPt) (store : Store) (w : Watch) :
    Watch :=
  let fn := f.point.1.fn
  let entry := List.lookup f.act w.entries
  let w := { w with entries := w.entries.filter (·.1 != f.act) }
  match execRow st.holding (Fixture.rowOfWith Prod.mk c.program f.point.1 f.act) store [] with
  | .ok atExit _ (.ret (some h)) =>
    let result : List (RootEntry Fixture.oldSetting) :=
      match c.program.fn? fn with
      | some fd => [{ name := fd.result, root := .binding f.act "%exit", held := h, ty := fd.resultTy }]
      | none => []
    judgeAll c w fn .postcondition [] f.act (entry.getD atExit) atExit result
  | _ => w

/-- Observe one step from `m` to `m'` and evaluate what it owes. The fragment
runs one strand, and its rows make only transfers, calls and returns: a
transfer moves the running frame to a point, a call pushes the callee's
frame at its first point, and a return pops the running frame, or ends the
execution where it is the entry's. Each point the step reaches carries what
the walk to it passed, owed in the state the step leaves; a call also owes the
callee's requirements, and a return the returning function's
postconditions. -/
def observe (c : Case) (m m' : Machine WPt) (w : Watch) : Watch :=
  match m.strands, m'.strands with
  | [st], [st'] =>
    match st.pending, st.mode, st.frames, st'.frames with
    | [], .run, f :: callers, frames' =>
      if m'.ended.isSome || decide (frames'.length ≤ callers.length) then
        let w := returned c st f m.store w
        match frames', m'.ended with
        | g :: _, none => passes c g.act g.point.1.fn g.point.2 m'.store w
        | _, _ => w
      else
        match frames' with
        | g :: _ =>
          if frames'.length == callers.length + 1 then
            passes c g.act g.point.1.fn g.point.2 m'.store w
          else
            let w := { w with entries := (g.act, m'.store) :: w.entries }
            let w := judgeAll c w g.point.1.fn .requirement [] g.act m'.store m'.store
            passes c g.act g.point.1.fn g.point.2 m'.store w
        | [] => w
    | _, _, _, _ => w
  | _, _ => w

/-- Run with the monitor for at most `fuel` steps, as `runFrom` runs. -/
def watchFrom (c : Case) : Nat → Machine WPt → Watch → Outcome WPt × Watch
  | 0, m, w => (.outOfFuel m, w)
  | n + 1, m, w =>
    match m.ended with
    | some v => (.ended v m, w)
    | none =>
      match pick (Watched.mk c.program) {} m with
      | some m' => watchFrom c n m' (observe c m m' w)
      | none => (.stopped (stopsOf (Watched.mk c.program) {} m) m, w)

/-- Run a case with the monitor: the entry's requirements and what the walk
to its first point passes are owed at the start. -/
def watchRun (c : Case) : Outcome WPt × Watch :=
  let m := Machine.start (Watched.mk c.program) false
  let w : Watch := { evaluated := Array.replicate c.count false, instances := Array.replicate c.count 0 }
  let w := match topFrame m with
    | some f =>
      let w := { w with entries := [(f.act, m.store)] }
      let w := judgeAll c w f.point.1.fn .requirement [] f.act m.store m.store
      passes c f.act f.point.1.fn f.point.2 m.store w
    | none => w
  watchFrom c budget m w

/-- The monitor's own probe of MSR-3. No case of the fragment reaches a
postcondition that reads a parameter its function sets, so this program
does: `kept`'s postcondition holds where `count` is read at its value at the
function's entry, 5, and is false where it is read at the exit, where `set`
has made it 1. -/
def entryProbe : String :=
  "fn kept(count: u64) -> total: u64 pure contract {\n" ++
  "  ensures total == count;\n" ++
  "} {\n" ++
  "  let saved = count;\n" ++
  "  set count = 1_u64;\n" ++
  "  return saved;\n" ++
  "}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
  "  let total = kept(count: 5_u64);\n" ++
  "  return std::process::exit_status(code: 0_u8);\n" ++
  "}\n"

/-- The problems the monitor's probe finds: none when its one postcondition
is evaluated and holds. -/
def probeProblems : List String :=
  match Whitefoot.parseProgram entryProbe with
  | .error _ => ["the monitor's probe: the older model's parser does not read it"]
  | .ok p =>
    let (_, w) := watchRun (Case.of p)
    (if w.evaluated.toList == [true] then [] else ["the monitor's probe: its postcondition was not evaluated"]) ++
      w.failures.toList.map fun f => s!"the monitor's probe: {f}"

/-- The places a run evaluates, as a report names them. -/
def places : List (PlaceKind × String) :=
  [(.requirement, "requires"), (.postcondition, "ensures"),
   (.headerInvariant, "loop header invariants"), (.localInvariant, "invariant statements")]

def main : IO UInt32 := do
  let manifest ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  let listed := (← IO.FS.readFile "fragment-cases.txt").splitOn "\n"
    |>.map (fun l => ofChars (l.toList.filter (!·.isWhitespace)))
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut problems : Array String := probeProblems.toArray
  let mut runCases := 0
  let mut ran := 0
  let mut acceptCases := 0
  let mut accepted := 0
  -- Each relation written, with its case, the keys of those evaluated, and
  -- how many instances of each place were evaluated.
  let mut written : Array (String × Fixture.Written) := #[]
  let mut evaluated : Array String := #[]
  let mut instances : Array (PlaceKind × Nat) := #[]
  for line in manifest.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    let json ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"a manifest line is not JSON: {e}")
    let some id := (json.getObjValAs? String "id").toOption | continue
    unless listed.contains id do continue
    let some expect := (json.getObjVal? "expect").toOption | continue
    let some kind := (expect.getObjValAs? String "kind").toOption | continue
    unless kind == "run" || kind == "accept" do continue
    let src ← IO.FS.readFile s!"../tests/conformance/cases/{id}.wf"
    match Whitefoot.parseProgram src with
    | .error _ => problems := problems.push s!"{id} ({kind}): the older model's parser does not read it"
    | .ok p =>
      let c := Case.of p
      for (_, os) in c.rels do
        for o in os do
          written := written.push (id, o.written)
          match o.written.formation p with
          | .ok () => pure ()
          | .error why => problems := problems.push s!"{id} ({kind}): {o.key} is not formed: {why}"
      let (o, w) :=
        if c.count == 0 then (Ending.of (Kernel.run (Fixture.Prog.mk p) {} budget false), ({} : Watch))
        else
          let (o, w) := watchRun c
          (Ending.of o, w)
      for (_, os) in c.rels do
        for r in os do
          if w.evaluated[r.index]?.getD false then
            evaluated := evaluated.push s!"{id} {r.key}"
          instances := instances.push (r.written.place, w.instances[r.index]?.getD 0)
      for f in w.failures do
        problems := problems.push s!"{id} ({kind}): {f}"
      if kind == "run" then
        runCases := runCases + 1
        let expected := (expect.getObjValAs? Int "exit").toOption.getD 0
        match o.value.bind Fixture.statusOf with
        | some code =>
          if code == expected then ran := ran + 1
          else problems := problems.push s!"{id} (run): exit status {code}, expected {expected}"
        | none => problems := problems.push s!"{id} (run): {o.text}, expected exit {expected}"
      else
        acceptCases := acceptCases + 1
        if o.stuck then problems := problems.push s!"{id} (accept): {o.text}"
        else accepted := accepted + 1
  IO.println (s!"runs: {ran} of {runCases} run cases end with their expected exit status; " ++
    s!"{accepted} of {acceptCases} accept cases reach no stuck stop")
  let mut never : Array String := #[]
  for (place, name) in places do
    let here := written.filter fun (_, r) => r.place == place
    let seen := here.filter fun (id, r) => evaluated.contains s!"{id} {r.key}"
    let count := (instances.filter (·.1 == place)).foldl (fun n (_, k) => n + k) 0
    IO.println (s!"relations: {name}: {here.size} written and formed, {seen.size} evaluated in a run, " ++
      s!"{count} instances evaluated")
    if seen.size == 0 then
      problems := problems.push s!"no {name} was evaluated in any run"
    for (id, r) in here do
      unless evaluated.contains s!"{id} {r.key}" do
        never := never.push s!"  {id}: {r.key}"
  IO.println s!"relations never evaluated, their function or statement not reached by the run: {never.size}"
  for n in never do
    IO.println n
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
