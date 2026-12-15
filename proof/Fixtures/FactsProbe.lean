import Whitefoot.FactsWalk
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseDivision

/-!
# A measurement for item #1175's research, not a check

Measurement 4 of `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`,
which has its question, comparison and criterion. This file has the kernel
follow one execution of the first concurrent case, each step taken by the
first strand that has one, three times: the steps alone, the states of the
symbolic code alone, and the facts walk's carry along the same steps. It
reports the clock, the Lean process's peak resident memory and the
machine's memory between them as error messages, so that one run of the
proof check returns them. It is kept beside the record once its numbers are
in.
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

/-- The problems of that carry, from the start of `c`. -/
def problemsFirst (c : SourceCodeK) : List FactsProblem :=
  (factsFirst c (specOf c.source) 40 (factsStart (specOf c.source) (Machine.start c)) (Machine.start c)).problems

#eval stamp s!"P0 start: {countFirst firstCaseCode 40 (Machine.start firstCaseCode)} machines; native problems: first case {(problemsFirst firstCaseCode).length}, guarded variant {(problemsFirst guardedDivisionCode).map fun p => s!"{p.point.fn} {p.point.pos} {p.point.phase}: {p.text}"}; states {(statesOf firstCaseSym firstCaseDerives).length}"

example : 0 < countFirst firstCaseCode 40 (Machine.start firstCaseCode) := by
  decide +kernel

#eval stamp "P1 after K1, the steps alone"

example : 0 < (statesOf firstCaseSym firstCaseDerives).length := by
  decide +kernel

#eval stamp "P2 after K2, the states alone"

example : (problemsFirst firstCaseCode).isEmpty = true := by
  decide +kernel

#eval stamp "P3 after K3, the facts walk's carry along the steps"

/-! ## The states at the points #1174's prediction names, for the comparison
of `FirstCaseStatesAsPredicted`, and the guarded variant's division -/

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

#eval stamp (stateText firstCaseSym { fn := "main", pos := [1], tag := "header" })
#eval stamp (stateText firstCaseSym (ptAt "main" [1] 2))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2] 7))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 2] 8))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1] 5))
#eval stamp (stateText firstCaseSym (ptAt "main" [1, 0, 1] 6))
#eval stamp (stateText firstCaseSym (ptAt "main" [2]))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0, 0, 0]))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0] 7))
#eval stamp (stateText firstCaseSym (ptAt "wait_until_set" [0] 8))

/-- The guarded variant's symbolic code. -/
def guardedSym : SrcCode firstCaseStateSetting := (specOf guardedDivisionCode.source).sym

/-- The unguarded variant's symbolic code. -/
def unguardedSym : SrcCode firstCaseStateSetting := (specOf unguardedDivisionCode.source).sym

#eval stamp s!"guarded division's state at the block: {stateText guardedSym (ptAt "wait_until_set" [0, 0, 0])}"
#eval stamp s!"guarded division's state after the set: {stateText guardedSym (ptAt "wait_until_set" [0] 7)}"
#eval stamp s!"unguarded division's state at the block: {stateText unguardedSym (ptAt "wait_until_set" [0, 0, 0])}"
#eval stamp s!"guarded division's edge into the end: {((guardedSym.table.lookup (ptAt "wait_until_set" [0] 7)).map fun i => match i with
  | .step p acts => s!"{repr p} {acts.map actText}"
  | _ => "not a step").getD "none"}"
#eval stamp s!"guarded division's native problems along every step of the first strand: {(problemsFirst guardedDivisionCode).length}; unguarded: {(problemsFirst unguardedDivisionCode).map fun p => s!"{p.point.pos} {p.point.phase} {p.text}"}"

end FactsProbe
