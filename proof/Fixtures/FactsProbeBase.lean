import Whitefoot.FactsWalk
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseDivision

/-!
# A measurement for item #1175's research, not a check

Measurement 4 of `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`,
which has its question, comparison and criterion. This file holds what the
probe's modules share; each of them runs one part in a Lean process of its
own, so that a part that meets the memory limit does not take the others'
reports with it. Each reports the clock, the Lean process's peak resident
memory, the machine's memory and its CPU as error messages at its start and
its end. The files are kept beside the record once their numbers are in.
-/

namespace FactsProbe

open Kernel

/-- A file's text, empty where it cannot be read. -/
def readOr (p : String) : IO String := do
  try IO.FS.readFile p catch _ => pure ""

/-- The lines of a text that start with a prefix. -/
def linesWith (text pre : String) : List String :=
  (text.splitOn "\n").filter (·.startsWith pre)

/-- Fail with a text, the clock, the process's peak resident memory and the
machine's memory, so that the check's summary shows them. -/
def stamp (tag : String) : IO Unit := do
  let status ← readOr "/proc/self/status"
  let mem ← readOr "/proc/meminfo"
  let cpu ← readOr "/proc/cpuinfo"
  throw (IO.userError s!"{tag} at {← IO.monoMsNow} ms; {linesWith status "VmHWM"}; {linesWith mem "MemTotal"}; {(linesWith cpu "model name").head?}")

/-- Every order open and no exhaustion. -/
def env0 : Env := ({} : Env).unordered

/-- What the facts walk reads of a source of the first case's kind. -/
def specOf (src : Source) : FactsSpec firstCaseStateSetting :=
  { src, sym := srcCode firstCaseParams (stateParamsOf firstCaseParams src) src, derives := firstCaseDerives,
    hist := fun _ => (), referent := referentBinding }

/-- The machines of the execution of `c` whose steps the first strand that
has one takes, from `m`, at most `n` steps. -/
def countFirst (c : SourceCodeK) : Nat → Machine SourcePt → Nat
  | 0, _ => 1
  | n + 1, m =>
    match nextMachines c env0 m with
    | m' :: _ => countFirst c n m' + 1
    | [] => 1

/-- The facts walk's carry along the same steps. -/
def factsFirst (c : SourceCodeK) (F : FactsSpec firstCaseStateSetting) :
    Nat → FactsCarry → Machine SourcePt → FactsCarry
  | 0, k, _ => k
  | n + 1, k, m =>
    match nextMachines c env0 m with
    | m' :: _ => factsFirst c F n (factsStep F k m') m'
    | [] => k

/-- The problems of that carry over at most `n` steps, from the start of
`c`. -/
def problemsFirst (c : SourceCodeK) (n : Nat := 40) : List FactsProblem :=
  (factsFirst c (specOf c.source) n (factsStart (specOf c.source) (Machine.start c)) (Machine.start c)).problems

/-- A relation as text, a comparison with its sides as written. -/
def relText : Rel → String
  | .cmp op a b => s!"{Term.key a} {op.tag} {Term.key b}"
  | r => r.writtenKey

/-- What a clause states, as text. -/
def statedText : Stated → String
  | .rel r => relText r
  | s => s.writtenKey

/-- A node as text: its name and kind. -/
def nodeText (n : SNode firstCaseStateSetting) : String :=
  match n.kind with
  | .val .own => s!"{n.name}=own"
  | .val (.lit (.int _ _ z)) => s!"{n.name}=lit {z}"
  | .val (.row r args) => s!"{n.name}=row {r} {args}"
  | .val (.read v path) => s!"{n.name}=read {v}/{path.length}"
  | .ver .base => s!"{n.name}=base"
  | .ver (.value v) => s!"{n.name}=value {v}"
  | .ver (.write old _ _) => s!"{n.name}=write {old}"
  | _ => s!"{n.name}=other"

/-- An act as text. -/
def actText : Act firstCaseStateSetting → String
  | .lit n _ _ => s!"lit {n}"
  | .read n r _ => s!"read {n} {r}"
  | .row n r args _ => s!"row {n} {r} {args}"
  | .own n _ => s!"own {n}"
  | .declare x r v ver => s!"declare {x} {r} {v} {ver}"
  | .write r _ _ ver => s!"write {r} {ver}"
  | .through r _ _ ver => s!"through {r} {ver}"
  | .branch c t site => s!"branch {c} {t} {site}"
  | .atomic r ver _ site => s!"atomic {r} {ver} {site}"
  | .binder x u i site => s!"binder {x} {u} {i} {site}"
  | .leave r => s!"leave {r}"
  | _ => "other"

/-- The state at a point of a symbolic code, as text. -/
def stateText (c : SrcCode firstCaseStateSetting) (q : SPt) : String :=
  match stateAt c firstCaseDerives q with
  | none => s!"{repr q}: no state"
  | some st =>
    s!"{repr q}: roots {st.roots}; facts {st.facts.map fun f => s!"{f.id} [{f.source.text}] {statedText f.stated} cond {f.cond.length}"}; nodes {st.nodes.map nodeText}"

/-- The point of a function at a position and phase. -/
def ptAt (fn : String) (pos : List Nat) (phase : Nat := 0) : SPt := { fn, pos, phase }

end FactsProbe
