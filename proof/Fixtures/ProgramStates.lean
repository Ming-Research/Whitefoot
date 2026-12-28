import Fixtures.ProgramSource
import Whitefoot.ReadProgram.ClauseAccess
import Whitefoot.ReadProgram.StateInputs
import Whitefoot.StateJudgments

/-!
# Programs judged by the state chapter on the data read from them

Each program is read from its text alone, and the acceptance conditions of
`Safety.lean` over the states and the calls are asked of what is read. What a
program is refused for is given by the condition and the line of the text it is
written at. The expected refusals are worked out by hand from the draft's
rules. The programs hold no handle, so no edge owes a release.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- What the acceptance conditions refuse, each with the site it is written at.
`change` alters the setting's inputs, for a control. -/
def refusalsOf (src : SourceProgram) (change : ChapterInput → ChapterInput := id) : List (String × Option Modules.Site) :=
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  -- each target an assignment writes holds a value, whose release ends nothing
  let prm := { rowInputs b o sel with displaced := fun _ _ _ => some (.held fun _ => []) }
  let I := change (chapterInput b o prm)
  let sp := stateParams b o prm I
  let c := srcCode prm sp b.source
  let derives : State I.chapterSetting → Obligation → Bool := ObligationProblem.derives
  let states := statesOf c derives
  let site (fn : String) (pos : SPos) : Option Modules.Site :=
    (b.source.fn? fn).bind fun f => (stmtAt f.body pos).bind b.siteOf
  let unread := unreadSource given src ++ b.unreadCallables ++ o.unread ++ sel.unread ++ b.unreadInvariants ++ b.unreadClauses ++
    b.clauseAccess
  unread.map (fun u => (s!"unread {reprStr u.form}", some u.site)) ++
    (b.overCarried prm sp id).map (("over the carrying limit", some ·)) ++
    (incompleteFlow prm b.source c states).map (fun p => ("flow", site p.fn p.pos)) ++
    (missingCalls prm sp b.source c).map (fun (p, _) => ("missing call", site p.fn p.pos)) ++
    (unformedCalls c states).map (fun (p, _) => ("unformed call", site p.fn p.pos)) ++
    (unformedSteps c derives states).map (fun p => ("unformed step", site p.fn p.pos)) ++
    c.owedCalls.filterMap (fun (p, before, info) =>
      (callRejection derives (stateAt c derives p) before info).map fun _ => ("requirement", site p.fn p.pos)) ++
    c.table.filterMap (fun (q, into) =>
      match into with
      | .header e before h => (stateAt c derives e).bind fun st =>
          (headerRejection derives h (st.applyAll before)
            ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derives p).map (·.applyAll acts))).map
              fun _ => ("header", site q.fn q.pos)
      | _ => none) ++
    (stateRejections sp b.source c derives).map fun r => ("state",
      -- an edge passes an invariant statement, whose own position the entry names
      match c.table.lookup r.point with
      | some (.invariant _ _ _ name) =>
        ((b.source.fn? r.point.fn).bind fun f => (fnPositions f).find? fun pos => s!"invariant {pos}" == name).bind
          (site r.point.fn)
      | _ => site r.point.fn r.point.pos)

/-- The line of a record's text that a site starts at, from there on. -/
def lineAt (src : SourceProgram) (s : Modules.Site) : String :=
  match src.records.find? fun r => r.1 == s.file with
  | some (_, _, bytes) => (String.ofList ((bytes.drop s.start).map Char.ofNat)).takeWhile (· != '\n') |>.toString
  | none => "no record"

def refused (src : SourceProgram) (change : ChapterInput → ChapterInput := id) : List (String × String) :=
  ((refusalsOf src change).map fun (why, s) => (why, (s.map (lineAt src)).getD "nowhere")).eraseDups

def judged (name : String) (src : SourceProgram) (expected : List (String × String)) : IO Unit :=
  let got := refused src
  demand (if got == expected then [] else [s!"{name}: {got}, not {expected}"])

/-! ## Constants of one spelling -/

#eval judged "a parameter and a binding of one name" constants []
#eval judged "two modules' constants of one name" twice []

/-! ## Requirements and postconditions [REL-3, CALL-6] -/

def requiring (argument : String) : SourceProgram := bundle
  ("fn need(n: u64) -> result: u64 pure contract {\n  requires n < 5_u64;\n  ensures result == n;\n} {\n  return n;\n}\n\nfn unused() -> result: u64 pure {\n  let x = need(n: " ++ argument ++ ");\n  let y = need(n: x);\n  return y;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

#eval judged "a requirement met" (requiring "3_u64") []
#eval judged "a requirement not met" (requiring "9_u64")
  [("requirement", "let x = need(n: 9_u64);"), ("requirement", "let y = need(n: x);")]

/-! ## Invariants of a loop and of a point [REL-1, STATE-5] -/

def counting (header after : String) : SourceProgram := bundle
  ("fn main() -> result: u64 pure {\n  let i = 0_u64;\n  loop (\n    invariant small: i <= " ++ header ++ "\n  ) {\n    if i == 5_u64 {\n      break;\n    }\n    set i = i + 1_u64;\n  }\n  invariant done: i <= " ++ after ++ ";\n  return i;\n}\n")

#eval judged "invariants that hold" (counting "5_u64" "5_u64") []
#eval judged "a header invariant that fails" (counting "4_u64" "4_u64") [("header", "loop (")]
#eval judged "a local invariant that fails" (counting "5_u64" "3_u64") [("state", "invariant done: i <= 3_u64;")]

/-! ## An invariant of a type, over a constant [INV-1, INV-2] -/

def carrying (value : String) : SourceProgram := bundle
  ("const most: u64 = 9_u64;\n\nstruct Cell {\n  value: u64;\n  invariant small(c): c.value <= most;\n}\n\nfn get(c: &Cell) -> result: u64 reads(c) contract {\n  ensures result <= most;\n} {\n  let v = c^.value;\n  return v;\n}\n\nfn main() -> result: u64 pure {\n  let c = Cell(value: " ++ value ++ ");\n  let v = get(c: &c);\n  return v;\n}\n")

#eval judged "a type's invariant that holds" (carrying "4_u64") []
#eval judged "a type's invariant that fails" (carrying "10_u64")
  [("requirement", "let v = get(c: &c);"), ("state", "let c = Cell(value: 10_u64);")]

/-! ## The call graph [CALL-6] -/

def mutual_ : SourceProgram := bundle
  "fn even(n: u64) -> result: u64 pure {\n  let x = odd(n: n);\n  return x;\n}\n\nfn odd(n: u64) -> result: u64 pure {\n  let x = even(n: n);\n  return x;\n}\n\nfn main() -> result: u64 pure {\n  let x = even(n: 1_u64);\n  return x;\n}\n"

#eval demand <|
  let b := builtOf given mutual_
  let o := outerOf b
  let sizes := (components (rowInputs b o (selectedOf b)) b.source).map fun (f, gs) => (f == "main", gs.length)
  if sizes == [(true, 1), (false, 2), (false, 2)] then [] else [s!"components: {sizes}"]

end Kernel.ReadProgram.Fixtures
