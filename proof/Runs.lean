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
since it makes no step. Every case is accepted, so by SAFE-2 each instance
holds at each arrival, its owed reads defined; one that does not fails the
case. This catches a meaning that makes a true instance false, and not one
that makes a false instance true, which the probes of
`Fixtures/Relations.lean` catch. The monitor prints, for each place, the
relations written and those evaluated at least once, fails when a place has
none evaluated, and lists each relation never evaluated.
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

def describe : Outcome Fixture.Pt → String
  | .ended _ _ => "ended with a value that reports no exit status"
  | .stopped ss _ => "stopped, " ++ ", ".intercalate (ss.map fun (s, x) => s!"strand {s} {stopText x}")
  | .outOfFuel _ => s!"took {budget} steps without ending"

/-- What the monitor of one run keeps. -/
structure Watch where
  /-- The store at the entry of each activation that has not returned,
  newest first. -/
  entries : List (ActId × Store) := []
  /-- What the walk to its caller's resume point passes, for each activation
  that has not returned, newest first. -/
  resumes : List (ActId × List Fixture.Passed) := []
  /-- The relations evaluated at least once, by `Written.key`. -/
  evaluated : Array String := #[]
  /-- Each instance that did not hold. -/
  failures : Array String := #[]

/-- A held value, as a report shows it. -/
def showHeld : Held → String
  | .owned (.int _ _ z) => toString z
  | .owned (.agg _ t ps) => s!"an aggregate with tag {t} and {ps.length} parts"
  | .owned _ => "a value"
  | .ref _ => "a reference"

/-- The frame a relation of the old fragment is read in. -/
def frameOf (entry now : Store) (roots : List (RootEntry Fixture.oldSetting)) :
    RelFrame Fixture.oldSetting :=
  { entry, now, history := (), roots }

/-- The roots a relation of a function reads at a position of its body: each
binding in scope there, a parameter at its value at the activation's entry
[MSR-3] and any other binding at its current value. -/
def rootsAt (p : Whitefoot.Program) (f : Whitefoot.FnDecl) (act : ActId) (pos : Whitefoot.Pos)
    (entry now : Store) : List (RootEntry Fixture.oldSetting) :=
  let tys := Fixture.scopeTysAt p f pos
  (Fixture.scopeAt f pos).filterMap fun (x, b) =>
    let s := if f.params.any (·.name == b) then entry else now
    match s.get? (Place.binding act b), List.lookup x tys with
    | some h, some ty => some { name := x, root := .binding act b, held := h, ty }
    | _, _ => none

/-- Evaluate one owed instance in a frame. -/
def judge (w : Watch) (r : Fixture.Written) (fr : RelFrame Fixture.oldSetting) : Watch :=
  let key := r.key
  let w := if w.evaluated.contains key then w else { w with evaluated := w.evaluated.push key }
  let failed := fun (why : String) =>
    if w.failures.size ≥ 20 then w
    else
      let values := ", ".intercalate (fr.roots.map fun e => s!"{e.name} = {showHeld e.held}")
      { w with failures := w.failures.push s!"{key}: {why}, with {values}" }
  match Fixture.ofOld r.rel with
  | none => failed "not a relation of part L7"
  | some rel =>
    if !((Stated.rel rel).owedReads.all fun t => t.definedIn Fixture.oldSetting fr) then
      failed "a read it owes is not defined"
    else
      match evalRel Fixture.oldSetting fr rel with
      | some true => w
      | some false => failed "it is false"
      | none => failed "it has no truth value"

/-- Evaluate the relations of one place of a function written at `pos`. -/
def judgeAll (w : Watch) (rels : List Fixture.Written) (place : PlaceKind) (pos : Whitefoot.Pos)
    (fr : Unit → RelFrame Fixture.oldSetting) : Watch :=
  match rels.filter fun r => r.place == place && r.pos == pos with
  | [] => w
  | owed =>
    let fr := fr ()
    owed.foldl (fun w r => judge w r fr) w

/-- The relations each function of a program writes. -/
abbrev Relations := List (String × List Fixture.Written)

/-- The relations a function writes. -/
def relationsOf (rels : Relations) (fn : String) : List Fixture.Written :=
  (List.lookup fn rels).getD []

/-- Evaluate what a transfer passed, in the state where it lands: each
header's invariants and each invariant statement. -/
def passes (p : Whitefoot.Program) (rels : Relations) (act : ActId) (fn : String)
    (passed : List Fixture.Passed) (now : Store) (w : Watch) : Watch :=
  if passed.isEmpty then w
  else
    match p.fn? fn with
    | none => w
    | some f =>
      let entry := (List.lookup act w.entries).getD now
      passed.foldl (fun w x =>
        let (place, pos) := match x with
          | .header q => (PlaceKind.headerInvariant, q)
          | .invariant q => (PlaceKind.localInvariant, q)
        judgeAll w (relationsOf rels fn) place pos fun _ =>
          frameOf entry now (rootsAt p f act pos entry now)) w

/-- Evaluate a function's requirements at its activation's first point. -/
def requiresAt (p : Whitefoot.Program) (rels : Relations) (fn : String) (act : ActId) (now : Store)
    (w : Watch) : Watch :=
  match p.fn? fn with
  | none => w
  | some f =>
    judgeAll w (relationsOf rels fn) .requirement [] fun _ => frameOf now now (rootsAt p f act [] now now)

/-- Evaluate a function's postconditions at a return of the value `h`, in
the store `now` at the exit. -/
def ensuresAt (p : Whitefoot.Program) (rels : Relations) (fn : String) (act : ActId) (now : Store)
    (h : Held) (w : Watch) : Watch :=
  match p.fn? fn with
  | none => w
  | some f =>
    let entry := (List.lookup act w.entries).getD now
    judgeAll w (relationsOf rels fn) .postcondition [] fun _ =>
      let result : RootEntry Fixture.oldSetting :=
        { name := f.result, root := .binding act "%exit", held := h, ty := f.resultTy }
      frameOf entry now (result :: rootsAt p f act [] entry now)

/-- The running frame of the machine's one strand. -/
def topFrame (m : Machine Fixture.Pt) : Option (Kernel.Frame Fixture.Pt) :=
  match m.strands with
  | [st] => st.frames.head?
  | _ => none

/-- Observe one step from `m` to `m'`: replay the row the step executed with
the points annotated by what their walks pass, and evaluate what the step
owes. The fragment runs one strand, and its rows make only transfers, calls
and returns. -/
def observe (p : Whitefoot.Program) (rels : Relations) (m m' : Machine Fixture.Pt) (w : Watch) :
    Watch :=
  match m.strands with
  | [st] =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: callers =>
      let row := Fixture.rowOfWith (fun q passed => (q, passed)) p f.point f.act
      match execRow st.holding row m.store [] with
      | .stuck _ => w
      | .ok atExit _ ctl =>
        match ctl with
        | .goto (_, passed) => passes p rels f.act f.point.fn passed m'.store w
        | .call (_, passedEntry) _ _ (_, passedResume) =>
          match topFrame m' with
          | some g =>
            let w := { w with entries := (g.act, m'.store) :: w.entries,
                              resumes := (g.act, passedResume) :: w.resumes }
            let w := requiresAt p rels g.point.fn g.act m'.store w
            passes p rels g.act g.point.fn passedEntry m'.store w
          | none => w
        | .ret (some h) =>
          let w := ensuresAt p rels f.point.fn f.act atExit h w
          let resume := (List.lookup f.act w.resumes).getD []
          let w := { w with entries := w.entries.filter (·.1 != f.act),
                            resumes := w.resumes.filter (·.1 != f.act) }
          match callers, topFrame m' with
          | _ :: _, some g => passes p rels g.act g.point.fn resume m'.store w
          | _, _ => w
        | _ => w
    | _, _, _ => w
  | _ => w

/-- Run with the monitor for at most `fuel` steps, as `runFrom` runs. -/
def watchFrom (p : Whitefoot.Program) (rels : Relations) :
    Nat → Machine Fixture.Pt → Watch → Outcome Fixture.Pt × Watch
  | 0, m, w => (.outOfFuel m, w)
  | n + 1, m, w =>
    match m.ended with
    | some v => (.ended v m, w)
    | none =>
      match pick (Fixture.Prog.mk p) {} m with
      | some m' => watchFrom p rels n m' (observe p rels m m' w)
      | none => (.stopped (stopsOf (Fixture.Prog.mk p) {} m) m, w)

/-- Run a program with the monitor: the entry's requirements and what the
walk to its first point passes are owed at the start. -/
def watchRun (p : Whitefoot.Program) (rels : Relations) : Outcome Fixture.Pt × Watch :=
  let m := Machine.start (Fixture.Prog.mk p) false
  let w : Watch := { entries := [(([], 0), m.store)] }
  let w := match p.fn? "main" with
    | some f =>
      let w := requiresAt p rels "main" ([], 0) m.store w
      passes p rels ([], 0) "main" (Fixture.entryWith f).2 m.store w
    | none => w
  watchFrom p rels budget m w

/-- The places a run evaluates, as a report names them. -/
def places : List (PlaceKind × String) :=
  [(.requirement, "requires"), (.postcondition, "ensures"),
   (.headerInvariant, "loop header invariants"), (.localInvariant, "invariant statements")]

def main : IO UInt32 := do
  let manifest ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  let listed := (← IO.FS.readFile "fragment-cases.txt").splitOn "\n"
    |>.map (fun l => ofChars (l.toList.filter (!·.isWhitespace)))
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut problems : Array String := #[]
  let mut runCases := 0
  let mut ran := 0
  let mut acceptCases := 0
  let mut accepted := 0
  -- Each relation written, with its case, and the keys of those evaluated.
  let mut written : Array (String × Fixture.Written) := #[]
  let mut evaluated : Array String := #[]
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
      let rels : Relations := p.fns.map fun f => (f.name, Fixture.fnRelations f)
      for (_, rs) in rels do
        for r in rs do
          written := written.push (id, r)
          match r.formation p with
          | .ok () => pure ()
          | .error why => problems := problems.push s!"{id} ({kind}): {r.key} is not formed: {why}"
      let (o, w) :=
        if rels.all (·.2.isEmpty) then (Kernel.run (Fixture.Prog.mk p) {} budget false, ({} : Watch))
        else watchRun p rels
      for k in w.evaluated do
        evaluated := evaluated.push s!"{id} {k}"
      for f in w.failures do
        problems := problems.push s!"{id} ({kind}): {f}"
      if kind == "run" then
        runCases := runCases + 1
        let expected := (expect.getObjValAs? Int "exit").toOption.getD 0
        match o with
        | .ended h _ =>
          match Fixture.statusOf h with
          | some code =>
            if code == expected then ran := ran + 1
            else problems := problems.push s!"{id} (run): exit status {code}, expected {expected}"
          | none => problems := problems.push s!"{id} (run): {describe o}, expected exit {expected}"
        | _ => problems := problems.push s!"{id} (run): {describe o}, expected exit {expected}"
      else
        acceptCases := acceptCases + 1
        match o with
        | .stopped ss _ =>
          if ss.any (fun (_, x) => match x with | .stuck _ => true | _ => false) then
            problems := problems.push s!"{id} (accept): {describe o}"
          else accepted := accepted + 1
        | _ => accepted := accepted + 1
  IO.println (s!"runs: {ran} of {runCases} run cases end with their expected exit status; " ++
    s!"{accepted} of {acceptCases} accept cases reach no stuck stop")
  let mut never : Array String := #[]
  for (place, name) in places do
    let here := written.filter fun (_, r) => r.place == place
    let seen := here.filter fun (id, r) => evaluated.contains s!"{id} {r.key}"
    IO.println s!"relations: {name}: {here.size} written and formed, {seen.size} evaluated in a run"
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
