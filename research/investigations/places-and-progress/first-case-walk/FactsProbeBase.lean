import Whitefoot.FactsWalk
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseDivision

/-!
# A measurement for item #1175's research, not a check

Measurement 4 of `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`,
which has its question, comparison and criterion. This file holds what the
probe's modules share; each runs one part in a Lean process of its own. Each
reports the clock and the Lean process's peak resident memory as error
messages, so that the check's summary shows them.
-/

namespace FactsProbe

open Kernel

/-- A file's text, empty where it cannot be read. -/
def readOr (p : String) : IO String := do
  try IO.FS.readFile p catch _ => pure ""

/-- The lines of a text that start with a prefix. -/
def linesWith (text pre : String) : List String :=
  (text.splitOn "\n").filter (·.startsWith pre)

/-- Fail with a text, the clock and the process's peak resident memory, and
with `cpu`, the machine's memory and CPU. -/
def stamp (tag : String) (cpu : Bool := false) : IO Unit := do
  let status ← readOr "/proc/self/status"
  let more ← if cpu then do
      let mem ← readOr "/proc/meminfo"
      let c ← readOr "/proc/cpuinfo"
      pure s!"; {linesWith mem "MemTotal"}; {(linesWith c "model name").head?}"
    else pure ""
  throw (IO.userError s!"{tag} at {← IO.monoMsNow} ms; {linesWith status "VmHWM"}{more}")

/-- Fail with a text cut into at most three lines of at most 180 characters. -/
def report (text : String) : IO Unit :=
  let cs := text.toList
  let part := fun (k : Nat) => String.ofList ((cs.drop (180 * k)).take 180)
  let lines := ([part 0, part 1, part 2].filter (!·.isEmpty))
  throw (IO.userError ("\n".intercalate lines))

/-- Every order open and no exhaustion. -/
def env0 : Env := ({} : Env).unordered

/-- What the facts walk reads of a source of the first case's kind. -/
def specOf (src : Source) : FactsSpec firstCaseStateSetting :=
  { src, sym := srcCode firstCaseParams (stateParamsOf firstCaseParams src) src, derives := firstCaseDerives,
    hist := fun _ => (), referent := referentBinding }

/-- The facts walk of a code of the first case's kind, at `envFree`, as the
proof runs it. -/
def walkOf (c : SourceCodeK) : Bool :=
  factsWalk (specOf c.source) c env0 (envFree c) 40

/-- The facts walk's carry along the steps the first strand that has one
takes, at most `n`. -/
def factsFirst (c : SourceCodeK) (F : FactsSpec firstCaseStateSetting) :
    Nat → FactsCarry → Machine SourcePt → FactsCarry
  | 0, k, _ => k
  | n + 1, k, m =>
    match nextMachines c env0 m with
    | m' :: _ => factsFirst c F n (factsStep F k m') m'
    | [] => k

/-- The problems of that carry over at most `n` steps from the start. -/
def problemsFirst (c : SourceCodeK) (n : Nat := 40) : List FactsProblem :=
  (factsFirst c (specOf c.source) n (factsStart (specOf c.source) (Machine.start c)) (Machine.start c)).problems

/-- The machines of every interleaving within `n` steps, and the first
problem the facts walk's carry meets on any of them. -/
def treeOf (c : SourceCodeK) (F : FactsSpec firstCaseStateSetting) :
    Nat → FactsCarry → Machine SourcePt → Nat × Option FactsProblem
  | 0, _, _ => (1, none)
  | n + 1, k, m =>
    (nextMachines c env0 m).foldl (fun (count, found) m' =>
      let (c', f') := treeOf c F n (factsStep F k m') m'
      (count + c', found <|> f')) (1, k.problems.head?)

/-- The count and first problem over the whole walk. -/
def wholeTree (c : SourceCodeK) : Nat × Option FactsProblem :=
  treeOf c (specOf c.source) 40 (factsStart (specOf c.source) (Machine.start c)) (Machine.start c)

/-- A problem as text. -/
def problemText : Option FactsProblem → String
  | some p => s!"{p.point.fn} {p.point.pos} {p.point.phase} strand {p.strand}: {p.text}"
  | none => "none"

end FactsProbe

namespace FactsProbe

open Kernel Lean Meta

/-- The carry after `n` steps of the first strand that has one, and the
machine reached. -/
def firstAfter (c : SourceCodeK) (F : FactsSpec firstCaseStateSetting) :
    Nat → FactsCarry → Machine SourcePt → FactsCarry × Machine SourcePt
  | 0, k, m => (k, m)
  | n + 1, k, m =>
    match nextMachines c env0 m with
    | m' :: _ => firstAfter c F n (factsStep F k m') m'
    | [] => (k, m)

/-- A part of the facts step at the first strand's step `k`, as a number:
0 the arrivals, 1 the ready strands, 2 those with a record, 3 the
witnesses, 4 the edges' problems, 5 the covers' problems, 6 the problems
before the step. -/
def pieceAt (c : SourceCodeK) (k i : Nat) : Nat :=
  let F := specOf c.source
  match firstAfter c F (k - 1) (factsStart F (Machine.start c)) (Machine.start c) with
  | (kp, m) =>
    match nextMachines c env0 m with
    | m' :: _ =>
      let as := stepArrivals kp.prev m'
      let records := arrivalsInto F.sym.joinOf F.sym.preds kp.records as m'
      let ws := witsAfter F m' kp.wits as
      match i with
      | 0 => as.length
      | 1 => (readyOf m').length
      | 2 => ((readyOf m').filter fun (sf : StrandId × Frame SourcePt) => (records sf.1 sf.2.act).isSome).length
      | 3 => ws.1.length
      | 4 => ws.2.length
      | 5 => ((readyOf m').map fun (sf : StrandId × Frame SourcePt) =>
          (readyCheck F records ws.1 m' sf.1 sf.2).length).sum
      | _ => kp.problems.length
    | [] => 1000

/-- Where the first strand's step `k` takes its strand. -/
def stepText (c : SourceCodeK) (k : Nat) : String :=
  let F := specOf c.source
  match firstAfter c F (k - 1) (factsStart F (Machine.start c)) (Machine.start c) with
  | (_, m) =>
    match nextMachines c env0 m with
    | m' :: _ => s!"{(readyOf m').map fun (sf : StrandId × Frame SourcePt) => s!"{sf.1}@{sf.2.point.fn}{sf.2.point.pos}/{sf.2.point.phase}"}"
    | [] => "end"

/-- Whether the kernel finds `pieceAt c k i` equal to its native value, and
how long it took. -/
def askKernel (k i : Nat) : MetaM (Bool × String) := do
  let v := pieceAt firstCaseCode k i
  let lhs := mkApp3 (mkConst ``FactsProbe.pieceAt) (mkConst ``Kernel.firstCaseCode) (mkNatLit k) (mkNatLit i)
  let ty := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Nat) lhs (mkNatLit v)
  let pf := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Nat) (mkNatLit v)
  let t0 ← IO.monoMsNow
  let ok ← try
      addDecl (.thmDecl { name := Name.mkStr `FactsProbe s!"piece_{k}_{i}", levelParams := [], type := ty, value := pf })
      pure true
    catch _ => pure false
  let t1 ← IO.monoMsNow
  return (ok, s!"{i}={v}{if ok then "" else "NO"}:{t1 - t0}")

/-- The kernel's answers at the first strand's steps `ks`, each part in
order, up to the first step with a part it does not find. -/
def probeSteps (ks : List Nat) : MetaM Unit := do
  let mut out : Array String := #[]
  for k in ks do
    let mut line : Array String := #[]
    let mut bad := false
    for i in [0, 1, 2, 3, 4, 5, 6] do
      let (ok, t) ← askKernel k i
      line := line.push t
      if !ok then bad := true
    out := out.push s!"k{k} {stepText firstCaseCode k}: {" ".intercalate line.toList}"
    if bad then break
  throwError ("\n".intercalate out.toList)

end FactsProbe

namespace FactsProbe

open Kernel

/-- `readyProblems` with only the strands that arrived at the step checked
where `arrOnly`, and no strand's cover checked unless `check`. -/
def readyProblemsWith (check arrOnly : Bool) (F : FactsSpec firstCaseStateSetting) (records : ArrivalState SourcePt)
    (wits : List (ActId × Wit)) (found : List (StrandId × String)) (arrived : List StrandId)
    (m : Machine SourcePt) : List FactsProblem :=
  ((readyOf m).filter fun (sf : StrandId × Frame SourcePt) => !arrOnly || arrived.contains sf.1).flatMap
    fun (sf : StrandId × Frame SourcePt) =>
      (((found.filter fun (p : StrandId × String) => p.1 == sf.1).map (·.2)) ++
          (if check then readyCheck F records wits m sf.1 sf.2 else [])).map
        fun t => ({ point := sf.2.point, strand := sf.1, arrived := arrived.contains sf.1, text := t } : FactsProblem)

/-- `factsStep` with `readyProblemsWith`. -/
def stepWith (check arrOnly : Bool) (F : FactsSpec firstCaseStateSetting) (k : FactsCarry) (m : Machine SourcePt) :
    FactsCarry :=
  let as := stepArrivals k.prev m
  { prev := m,
    records := arrivalsInto F.sym.joinOf F.sym.preds k.records as m,
    wits := (witsAfter F m k.wits as).1,
    problems := k.problems ++
      readyProblemsWith check arrOnly F (arrivalsInto F.sym.joinOf F.sym.preds k.records as m)
        (witsAfter F m k.wits as).1 (witsAfter F m k.wits as).2 (as.map (·.strand)) m }

/-- The walk of `c` with `stepWith`. -/
def walkWith (check arrOnly : Bool) (c : SourceCodeK) : Bool :=
  walk c env0 (envFree c) (stepWith check arrOnly (specOf c.source)) factsLeaf 40
    (factsStart (specOf c.source) (Machine.start c)) (Machine.start c)

end FactsProbe
