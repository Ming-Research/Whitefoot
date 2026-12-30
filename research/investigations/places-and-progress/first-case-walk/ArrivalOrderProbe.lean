import Fixtures.FirstCase

/-!
# A measurement for item #1175's research, not a check

`Describes` read the arrivals of an execution from the list `Execution`
accepts (until item 1211 removed that argument), whose newest machine comes first, and `FirstCaseFactsWith` gives it
`arrivalsOf`, which reads its list from the start. This file builds one
execution of the first case as `Execution` takes it, proves that the list
any schedule gives is one, and reports what `arrivalsOf` reads of that list
and of the same machines in the order of time, as error messages, so that
one run of the proof check returns them. The question, the comparison and the criterion are in
`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`, where the
file is kept once its results are in.
-/

namespace ArrivalOrderProbe

open Kernel FirstCaseProbe

/-- Fail with a text, so that the check's summary shows it. -/
def report (tag text : String) : IO Unit :=
  throw (IO.userError s!"{tag}: {text}")

/-- The machines of the execution a schedule gives from `m`, newest first,
before the machines `acc`. -/
def runSched (c : SourceCodeK) (env : Env) :
    List StrandId → Machine SourcePt → List (Machine SourcePt) → List (Machine SourcePt)
  | [], m, acc => m :: acc
  | s :: ss, m, acc =>
    match stepBy c env m s with
    | some m' => runSched c env ss m' (m :: acc)
    | none => m :: acc

/-- A schedule's machines are an execution where the machines before them
are. -/
theorem runSched_execution (c : SourceCodeK) (env : Env) (ss : List StrandId) :
    ∀ (m : Machine SourcePt) (acc : List (Machine SourcePt)),
      Execution c env (m :: acc) → Execution c env (runSched c env ss m acc) := by
  induction ss with
  | nil =>
    intro m acc h
    exact h
  | cons s ss ih =>
    intro m acc h
    cases hs : stepBy c env m s with
    | none => simpa [runSched, hs] using h
    | some m' =>
      have h' : Execution c env (m' :: m :: acc) := And.intro (Exists.intro s hs) h
      simpa [runSched, hs] using ih m' (m :: acc) h'

/-- The machines any schedule gives from the start are an execution, so
`newestFirst` below is one: it is `runSched` from the start by definition.
The theorem is stated of any code and schedule, so that its check reduces no
machine. -/
theorem runSched_start (c : SourceCodeK) (env : Env) (ss : List StrandId) :
    Execution c env (runSched c env ss (Machine.start c) []) :=
  runSched_execution c env ss (Machine.start c) [] (Eq.refl (Machine.start c))

/-- The schedule that steps the first strand of the machine that can step,
for at most `fuel` steps. -/
def firstFirst (c : SourceCodeK) (env : Env) : Nat → Machine SourcePt → List StrandId
  | 0, _ => []
  | fuel + 1, m =>
    match m.strands.find? (fun st => (stepBy c env m st.id).isSome) with
    | some st =>
      match stepBy c env m st.id with
      | some m' => st.id :: firstFirst c env fuel m'
      | none => []
    | none => []

/-- One execution of the first case, newest machine first, as `Execution`
takes it. -/
def newestFirst : List (Machine SourcePt) :=
  runSched firstCaseCode firstCaseEnv
    (firstFirst firstCaseCode firstCaseEnv 400 (Machine.start firstCaseCode))
    (Machine.start firstCaseCode) []

/-- The same machines from the start. -/
def oldestFirst : List (Machine SourcePt) := newestFirst.reverse

/-- What `arrivalsOf` reads of a list, as the fixture of the first case
calls it. -/
def arrivalsIn (ms : List (Machine SourcePt)) : List (SourcePt × ArrivalAt Fixture.sourceStateSetting) :=
  arrivalsOf Fixture.sourceStateSetting (fun _ => ()) headerJoin (headerPreds preheaderThenUpdate) ms

/-- A point in a few characters. -/
def show1 (p : SourcePt) : String := s!"{p.fn}{p.pos}.{p.phase}"

/-- What is reported of a list: how many arrivals, the first three points,
the edges the header's arrivals took, how many of the root context's
arrivals have the start's store as their entry, and how many of the started
context's have the store of the machine in which that context first exists. -/
def summary (ms : List (Machine SourcePt)) : String :=
  let all := arrivalsIn ms
  let header := (all.filter (·.1 == sp "main" [1] 2)).map (·.2.took "header")
  let root := all.filter (·.1.fn == "main")
  let child := all.filter (·.1.fn == "wait_until_set")
  let start := (Machine.start firstCaseCode).store
  let rootOk := (root.filter fun (x : SourcePt × ArrivalAt Fixture.sourceStateSetting) =>
    sameStore x.2.entry start).length
  let childOk :=
    match oldestFirst.find? (fun m => (m.strand? [0]).isSome) with
    | some m0 => (child.filter fun (x : SourcePt × ArrivalAt Fixture.sourceStateSetting) =>
        sameStore x.2.entry m0.store).length
    | none => 0
  s!"{all.length} arrivals, first {(all.take 3).map (show1 ·.1)}\n" ++
    s!"header took {header}, root entry right {rootOk}/{root.length}, child entry right {childOk}/{child.length}"

#eval report "A0 the execution" s!"{newestFirst.length} machines, newest ended {(newestFirst.head?.bind (·.ended)).isSome}, oldest ended {(oldestFirst.head?.bind (·.ended)).isSome}"

-- As `Execution` gave the list to `Describes`.
#eval report "A1 newest first" (summary newestFirst)

-- The control.
#eval report "A2 oldest first" (summary oldestFirst)

#eval report "A3 points" (s!"same list {(arrivalsIn newestFirst).map (·.1) == (arrivalsIn oldestFirst).map (·.1)}, " ++
  s!"reversed list {(arrivalsIn newestFirst).map (·.1) == ((arrivalsIn oldestFirst).map (·.1)).reverse}\n" ++
  s!"oldest first: root points as the fixture's {arrivedPoints oldestFirst [] == arrivedPoints firstMachines []}, " ++
  s!"child points as the fixture's {arrivedPoints oldestFirst [0] == childPoints}")

end ArrivalOrderProbe
