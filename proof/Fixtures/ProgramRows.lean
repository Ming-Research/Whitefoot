import Fixtures.ProgramSource
import Whitefoot.Interpreter
import Whitefoot.ReadProgram.RowInputs

/-!
# Programs run by the parameters read from them

Each program is read from its text alone, linked with the library functions its
calls name, and run to its end. The expected values are worked out by hand from
the text. The programs hold no handle, so no edge owes a release.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- The value a program's entry returns, or why it gives none. -/
def runs (src : SourceProgram) (outcomes : Nat → Owned := fun _ => .unit) : String :=
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  let left := (unreadSource given src ++ o.unread ++ sel.unread).map (·.form)
  let env : Env := { inputs := { hostOutcome := fun _ k => .owned (outcomes k) } }
  if left != [] then s!"unread: {reprStr left}" else
    -- each target an assignment writes holds a value, whose release ends nothing
    let prm := { rowInputs b o sel with displaced := fun _ _ _ => some (.held fun _ => []) }
    match Prelude.LinkedCode.ofSource b.inv env.inputs prm b.source posInfo (o.apps.map (·.1)) (o.names b) with
    | none => "no link"
    | some c =>
      match Kernel.run c env 4000 with
      | .ended [.owned (.int _ _ n)] _ => toString n
      | .ended .. => "ended with no integer"
      | .stopped ss _ => s!"stopped: {reprStr ss}"
      | .outOfFuel _ => "out of fuel"

def gives (name : String) (src : SourceProgram) (expected : Int) (outcomes : Nat → Owned := fun _ => .unit) : IO Unit :=
  let got := runs src outcomes
  demand (if got == toString expected then [] else [s!"{name}: {got}, not {expected}"])

/-! ## Types, fields, variants and library functions -/

/-- A struct built and an arm bound out of the declared order, a field and a
measure at two types, the exchange, an array's run, and two library functions
at two instances each. -/
def parts : SourceProgram := bundle
  "struct Pair {\n  low: u64;\n  high: u64;\n}\n\nenum Shape {\n  Dot();\n  Line(near: u64, far: u64);\n}\n\nfn far_of(s: Shape) -> result: u64 pure {\n  match s {\n    Dot() => {\n      return 0_u64;\n    }\n    Line(far: b, near: a) => {\n      return b;\n    }\n  }\n}\n\nfn low_of(p: &Pair) -> result: u64 reads(p) {\n  let a = p^.low;\n  return a;\n}\n\nfn main() -> result: u64 pure {\n  let w = slots_new::<u64, 4>();\n  let v = slots_new::<u8, 4>();\n  place_back(window: &w, value: 5_u64);\n  place_back(window: &w, value: 7_u64);\n  place_back(window: &v, value: 9_u8);\n  let p = Pair(high: 20_u64, low: 3_u64);\n  set p.low = w[1_u64];\n  swap(first: &p.low, second: &p.high);\n  let s = Shape::Line(far: p.high, near: w.len);\n  let d = far_of(s: s);\n  let t = d +wrap v.len;\n  let xs = array_filled::<u64, 4>(value: 6_u64);\n  let r = &xs[1_u64..3_u64];\n  let u = t +wrap r^[0_u64];\n  let l = low_of(p: &p);\n  let z = u +wrap l;\n  return z;\n}\n"

-- 7, the far end; 1, the length of `v`; 6, an element; 20, the low field
#eval gives "parts" parts 34

def appsOf (src : SourceProgram) : List (String × List String) :=
  (outerOf (builtOf given src)).apps.map fun (a, _) => (a.name, a.types.map Ty.text)

def expectedApps : List (String × List String) :=
  [("slots_new", ["u64"]), ("slots_new", ["u8"]), ("place_back", ["Slots<u64, 4>", "u64"]),
    ("place_back", ["Slots<u8, 4>", "u8"]), ("array_filled", ["u64"])]

#eval demand (if (appsOf parts).length == 5 && expectedApps.all (appsOf parts).contains then [] else
  [s!"applications: {appsOf parts}"])
-- each instance has a name of its own, and the boundary found by it is its own
#guard (((outerOf (builtOf given parts)).apps.map (·.1.id)).eraseDups).length == 5
#guard (outerOf (builtOf given parts)).apps.all fun (a, s) => s.fn.name == a.id && a.id != a.name

/-- A failure that is passed on, and a success that is unwrapped. -/
def failing (fail : String) : SourceProgram := bundle
  ("fn picked(fail: Bool) -> result: Result<u64, Overflow> pure {\n  if fail {\n    let problem = Overflow();\n    return Err<u64, Overflow>(error: problem);\n  }\n  return Ok<u64, Overflow>(value: 4_u64);\n}\n\nfn passed(fail: Bool) -> result: Result<u64, Overflow> pure {\n  let o = picked(fail: fail);\n  let x = propagate o;\n  let y = x +wrap 1_u64;\n  return Ok<u64, Overflow>(value: y);\n}\n\nfn main() -> result: u64 pure {\n  let f = " ++ fail ++ ";\n  let r = passed(fail: f);\n  match r {\n    Ok(value: v) => {\n      return v;\n    }\n    Err(error: e) => {\n      return 9_u64;\n    }\n  }\n}\n")

#eval gives "a success" (failing "False()") 5
#eval gives "a failure" (failing "True()") 9

/-- A function of a type at two instances, whose field stands at two places. -/
def places : SourceProgram := bundle
  "struct First {\n  x: u64;\n  y: u64;\n}\n\nstruct Second {\n  y: u64;\n  x: u64;\n}\n\nfn main() -> result: u64 pure {\n  let a = First(x: 1_u64, y: 2_u64);\n  let b = Second(x: 30_u64, y: 40_u64);\n  let c = a.y +wrap b.y;\n  return c;\n}\n"

#eval gives "a field of two types" places 42

/-! ## A host function -/

def hosted : SourceProgram := modules
  "fn run() -> result: u64 pure {\n  let x = 1_u64;\n  let y = pkg::a::probe(p: &x);\n  return y;\n}\n"
  "public fn probe(p: &u64) -> result: u64 reads(p) doc \"Asks.\";\n" "" "" ""

#eval gives "a host function" hosted 77 (fun _ => .int 64 false 77)
#guard ((outerOf (builtOf given hosted)).names (builtOf given hosted)).map (·.2 matches .host _ false) == [true]

/-! ## What stays unread -/

/-- A call through a function parameter, whose boundary is the parameter's and
not the actual's [FN-5]. -/
def bound : SourceProgram := bundle
  "fn apply<fn op(n: u64) -> r: u64 pure>(n: u64) -> result: u64 pure {\n  let x = op(n: n);\n  return x;\n}\n\nfn same(n: u64) -> r: u64 pure {\n  return n;\n}\n\nfn main() -> result: u64 pure {\n  let x = apply::<fn same>(n: 1_u64);\n  return x;\n}\n"

#guard (outerOf (builtOf given bound)).unread.map (·.form) == [.boundCall]
#guard (outerOf (builtOf given parts)).unread.isEmpty

/-! ## An instance that no entry reaches

`Held<0>` has an array of `0 - 1` elements, so it has no layout. The checks
of an entry reach it only through a call. A program that never calls
`unused` links and runs, and one that does stops at the operation. -/

def unlaid (called : Bool) : SourceProgram := bundle
  ("struct Held<const n: u64> {\n  bytes: Array<u8, n - 1>;\n}\n\nfn unused() -> result: u64 pure {\n  let n = paged_page_len::<Held<0>>();\n  return n;\n}\n\nfn main() -> result: u64 pure {\n" ++
    (if called then "  let n = unused();\n  return n;\n}\n" else "  return 7_u64;\n}\n"))

#guard (outerOf (builtOf given (unlaid false))).apps.any fun (a, _) =>
  a.name == "paged_page_len" && a.types.length == 1 &&
    a.types.all fun t => (L3.layoutOf (builtOf given (unlaid false)).inv t).isNone
#eval gives "an instance with no layout that nothing calls" (unlaid false) 7
#guard (runs (unlaid true)).startsWith "stopped: "

-- a place whose base has no type
#guard ((selectedOf (builtOf given (bundle
  "fn main() -> result: u64 pure {\n  let x = absent.low;\n  return x;\n}\n"))).unread.map (·.form)) == [.untypedExpression]

/-! ## Steps below a page -/

def paged : SourceProgram := bundle
  "fn inspect(p: &Paged<u64>) -> result: u64 reads(p) {\n  let a = p^[1_u64];\n  let b = p^.pages[0_u64].len;\n  let c = p^.pages[0_u64][1_u64];\n  return a;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"

/-- Each step of a program's places in the order of the text: its first two
words, and whether it has a path step, a cell and the length of a run. -/
def stepsIn (src : SourceProgram) : List (List String × Bool × Bool × Bool) :=
  let b := builtOf given src
  let sel := selectedOf b
  let words := b.source.decls.flatMap Tree.tokens
  sel.steps.map fun (at_, r) =>
    ((((words.dropWhile (·.start != at_)).take 2).map (·.text)), r.step.isSome, r.subscript.isSome,
      r.measure matches some .elements)

-- the page selector takes the cell of the paged type, and a page is a run with no cell of its own
#eval demand (if stepsIn paged ==
  [(["^", "["], false, false, false), (["[", "1_u64"], false, true, false),
   (["^", "."], false, false, false), ([".", "pages"], false, false, false), (["[", "0_u64"], false, true, false),
   ([".", "len"], false, false, true),
   (["^", "."], false, false, false), ([".", "pages"], false, false, false), (["[", "0_u64"], false, true, false),
   (["[", "1_u64"], false, false, false)] then [] else [s!"steps: {stepsIn paged}"])

end Kernel.ReadProgram.Fixtures
