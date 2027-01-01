import Fixtures.GenericBodies
import Fixtures.ProgramRows
import Whitefoot.FirstCase

/-!
# Calls through a function formal (FN-5)

A caller sees the formal it calls through: its contract, its row and whether it
waits. The function bound to it runs. Each program is read from its text, and
what it is refused for is worked out by hand from the draft's rules. A judgment
by the bound function would give another verdict in each pair.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- A program with every binding accepted and chapters 6, 7 and 9 silent, which
the state chapter refuses for `expected`. -/
def through (name : String) (src : SourceProgram) (expected : List (String × String)) : IO Unit := do
  judged name src expected
  let others := (refusedBy src).filter fun r => !r.startsWith "11 "
  demand (if others.isEmpty then [] else [s!"{name}: {others}\n"])

/-- A contract block of these clauses, none for none. -/
def contract (clauses : List String) : String :=
  if clauses.isEmpty then "" else " contract {\n" ++ String.join (clauses.map ("  " ++ · ++ ";\n")) ++ "}"

/-- A caller of `op` whose body is `body`, with the clauses of the formal and of
the function bound to it. -/
def caller (formal actual : List String) (body : String) : SourceProgram :=
  beside (need ++ "fn run(n: u64) -> r: u64 pure" ++ contract actual ++ " {\n  return 1_u64;\n}\n\n" ++
      "fn apply<fn op(n: u64) -> r: u64 pure" ++ contract formal ++ ">(n: u64) -> result: unit pure {\n" ++ body ++
      "  return unit;\n}\n")
    "  let x = apply::<fn run>(n: 9_u64);\n"

def relies : String := "  let x = op(n: n);\n  let y = need(n: x);\n"

/-! ## The contract -/

#eval through "a postcondition of the formal" (caller ["ensures r < 5_u64"] ["ensures r < 3_u64"] relies) []
#eval through "a postcondition of the bound function alone" (caller [] ["ensures r < 3_u64"] relies)
  [("requirement", "let y = need(n: x);")]
#eval through "a requirement of the formal that is not met"
  (caller ["requires n < 5_u64"] [] "  let x = op(n: 9_u64);\n") [("requirement", "let x = op(n: 9_u64);")]
#eval through "a requirement of the formal that is met"
  (caller ["requires n < 5_u64"] ["requires n < 7_u64"] "  let x = op(n: 4_u64);\n") []

/-! ## A formal passed on -/

/-- `outer` passes its formal to `inner`, whose body relies on what its own
formal promises. -/
def passedOn (inner outer actual : List String) : SourceProgram :=
  beside (need ++ "fn run(n: u64) -> r: u64 pure" ++ contract actual ++ " {\n  return 1_u64;\n}\n\n" ++
      "fn inner<fn op(n: u64) -> r: u64 pure" ++ contract inner ++ ">(n: u64) -> result: unit pure {\n" ++ relies ++
      "  return unit;\n}\n\n" ++
      "fn outer<fn given(n: u64) -> r: u64 pure" ++ contract outer ++ ">(n: u64) -> result: unit pure {\n" ++
      "  let x = inner::<fn given>(n: n);\n  return unit;\n}\n")
    "  let x = outer::<fn run>(n: 9_u64);\n"

#eval through "the inner formal's promise"
  (passedOn ["ensures r < 5_u64"] ["ensures r < 4_u64"] ["ensures r < 3_u64"]) []
#eval through "the outer formal's promise alone" (passedOn [] ["ensures r < 4_u64"] ["ensures r < 3_u64"])
  [("requirement", "let y = need(n: x);")]
#eval through "the bound function's promise alone" (passedOn [] [] ["ensures r < 3_u64"])
  [("requirement", "let y = need(n: x);")]

/-! ## Parameters by their place -/

def writing (actual : String) : SourceProgram :=
  beside (actual ++ "\n\nfn apply<fn op(a: &u64, b: u64) -> r: u64 writes(a) contract {\n  requires b < 9_u64;\n  ensures r <= b;\n}>(n: &u64) -> result: unit writes(n) {\n  let x = op(a: n, b: 4_u64);\n  return unit;\n}\n")
    "  let v = 3_u64;\n  let x = apply::<fn put>(n: &v);\n"

#eval through "other names" (writing "fn put(at: &u64, by: u64) -> got: u64 writes(at) contract {\n  ensures got <= by;\n} {\n  set at^ = by;\n  return by;\n}") []
#eval through "a smaller row" (writing "fn put(at: &u64, by: u64) -> got: u64 pure contract {\n  ensures got <= by;\n} {\n  return by;\n}") []
#eval demand (if (bindingRefusals (beside ("fn put(hi: u64, lo: u64) -> r: unit pure contract {\n  requires lo <= hi;\n} {\n  return unit;\n}\n\n" ++
    "fn apply<fn op(lo: u64, hi: u64) -> r: unit pure contract {\n  requires lo <= hi;\n}>() -> result: unit pure {\n  let x = op(lo: 1_u64, hi: 2_u64);\n  return unit;\n}\n")
    "  let x = apply::<fn put>();\n")).length == 1 then [] else ["the names in another order: not refused\n"])

/-! ## Type invariants -/

#eval through "a parameter's invariant"
  (processBundle (include_str "../../tests/conformance/cases/type11-pos-generic-function-formal.wf")) []

/-- The close of a state through a formal, with this value written before. -/
def closeWith (value : String) : SourceProgram :=
  processBundle ((include_str "../../tests/conformance/cases/type11-neg-shared-close-function-actual.wf").replace "31_u64" value)

/-- What the state chapter refuses of a program whose atomic statements name
handles that are not read-only, which its typing says and the reader does not. -/
def refusedAtomic (src : SourceProgram) : List (String × String) :=
  (refusalsOf src (handles := some fun prm => { prm with readOnlyTarget := fun _ _ _ => some false })).map fun (why, s) =>
    (why, (s.map (lineAt src)).getD "nowhere")

#eval demand (if refusedAtomic (closeWith "15_u64") == [] then []
  else [s!"a state's invariant kept: {refusedAtomic (closeWith "15_u64")}\n"])
#eval demand (if refusedAtomic (closeWith "31_u64") == [("step", "set s^.single.value = 31_u64;")] then []
  else [s!"a state's invariant broken: {refusedAtomic (closeWith "31_u64")}\n"])

/-! ## Waiting, guards and made objects [WAIT-3, SHARE-1, SHARE-2] -/

/-- Chapter 12's typing of the programs below: each state is a `u8`, and a
function reaches a one-word cell where its declaration names one. -/
def contextTyping (b : Built) : SourceTyping :=
  { firstCaseTyping with
    typeOf := fun t => if t == "u8" then 0 else 2
    guardReaches := fun _ _ => []
    reachesCell := fun path => (b.callable? ("::".intercalate path)).any fun c =>
      (c.params ++ c.results).any fun x => x.2.referent?.any fun t =>
        match t with
        | .named (.prelude "DecisionCell") .. => true
        | _ => false }

def contextRules (src : SourceProgram) : List String :=
  let b := builtOf given src
  let o := outerOf b
  (sourceRejections (rowInputs b o (selectedOf b)) b.source (contextTyping b)).map (·.rule)

def context (name : String) (src : SourceProgram) (expected : List String) : IO Unit :=
  let got := contextRules src
  let others := (refusedBy src).filter fun r => r.startsWith "6 " || r.startsWith "REL-6"
  demand (if got == expected && others.isEmpty then [] else [s!"{name}: {got}, {others}, not {expected}\n"])

def started : String := "  let p = spawn op(n: n);\n  let q = p;\n"

def inBlock : String :=
  "  let cell = shared_new::<u8>(value: 0_u8);\n  atomic v = &cell {\n    let x = op(n: n);\n    set v^ = 1_u8;\n  }\n"

/-- A caller that waits, whose bound function does not. -/
def waits (formal body : String) : SourceProgram := bundle
  ("fn tick(n: u64) -> r: u64 pure {\n  return n;\n}\n\nfn apply<fn op(n: u64) -> r: u64 pure" ++ formal ++
    ">(n: u64) -> result: unit pure waits {\n" ++ body ++ "  return unit;\n}\n\nfn main() -> result: unit pure waits {\n  let x = apply::<fn tick>(n: 1_u64);\n  return unit;\n}\n")

#eval context "a start through a formal that waits" (waits " waits" started) []
#eval context "a start through a formal that does not" (waits "" started) ["WAIT-3"]
#eval context "an atomic block that calls a formal that waits" (waits " waits" inBlock) ["SHARE-2"]
#eval context "an atomic block that calls one that does not" (waits "" inBlock) []

#eval show IO Unit from do
  let b := builtOf given (waits " waits" inBlock)
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let calls := b.source.fns.flatMap fun f => f.positions.flatMap fun p =>
    (((stmtAt f.body p).map (·.stmt.own)).getD []).filter (·.prod == "call") |>.map fun c =>
      (f.name, p, callPath c, (c.kids.find? (·.prod == "callee")).bind (·.tokens.head?) |>.map (·.start),
        (formalCallee prm f.name c).map fun d => (d.name, d.waits))
  let inner := b.source.fns.flatMap fun f => f.positions.map fun p => (p, (innerNodes f p).length)
  throw <| IO.userError s!"PROBE {calls} {o.formals.map fun c => (c.caller, c.offset, c.formal, c.target)} {inner} {(atomicStmtsOf prm b.source (contextTyping b)).map (·.waitingCalls)} {b.source.fns.map (·.waits)}"

/-- A guard that calls a formal. -/
def guardedBy (formal actual guard : String) : SourceProgram := bundle
  ("fn seen" ++ actual ++ " {\n  return True();\n}\n\nfn apply<fn op" ++ formal ++
    ">() -> result: unit pure waits {\n  let held = decision_cell_new();\n  let cell = shared_new::<u8>(value: 0_u8);\n  atomic v = &cell when " ++ guard ++
    " {\n    set v^ = 1_u8;\n  }\n  return unit;\n}\n\nfn main() -> result: unit pure waits {\n  let x = apply::<fn seen>();\n  return unit;\n}\n")

def byCell : SourceProgram :=
  guardedBy "(c: &DecisionCell) -> r: Bool reads(c)" "(k: &DecisionCell) -> r: Bool pure" "op(c: &held)"

def byValue : SourceProgram := guardedBy "(n: u64) -> r: Bool pure" "(m: u64) -> r: Bool pure" "op(n: 1_u64)"

/-- The guard calls each atomic statement is read with whose declaration reaches
a one-word cell. -/
def guardCalls (src : SourceProgram) : List (List String) :=
  let b := builtOf given src
  let o := outerOf b
  (atomicStmtsOf (rowInputs b o (selectedOf b)) b.source (contextTyping b)).map (·.guardCellCalls)

#eval context "a guard through a formal that takes a one-word cell" byCell ["SHARE-2"]
#eval context "a guard through a formal that takes a number" byValue []
-- the call is named by the formal, which the bound function is not
#guard (guardCalls byCell).map (·.length) == [1]
#guard guardCalls byCell != [["seen"]]
#guard guardCalls byValue == [[]]

/-- A shared object made through a formal. -/
def making (type value : String) : SourceProgram :=
  beside ("struct State {\n  n: u64;\n}\n\nfn apply<fn make(v: " ++ type ++ ") -> r: Shared<" ++ type ++ "> pure>(v: " ++ type ++
      ") -> result: unit pure {\n  let c = make(v: move v);\n  return unit;\n}\n")
    ("  let s = " ++ value ++ ";\n  let x = apply::<fn shared_new::<" ++ type ++ ">>(v: move s);\n")

#eval context "a state made through a formal" (making "u8" "1_u8") []
#eval context "a type that cannot be a state, made through a formal" (making "State" "State(n: 1_u64)") ["SHARE-1"]

/-! ## Host functions -/

/-- A host function called by its name and through a formal, beside a generic
function with no instance. -/
def hosts : SourceProgram := modules
  ("fn idle<T: drop>(value: T) -> result: unit pure {\n  return unit;\n}\n\n" ++
   "fn apply<fn ask(at: &u64) -> r: u64 reads(at)>(n: &u64) -> result: u64 reads(n) {\n  let a = ask(at: n);\n  return a;\n}\n\n" ++
   "fn run() -> result: u64 pure {\n  let x = 1_u64;\n  let y = pkg::a::probe(p: &x);\n  let z = apply::<fn pkg::a::probe>(n: &x);\n  let w = y +wrap z;\n  return w;\n}\n")
  "public fn probe(p: &u64) -> result: u64 reads(p) doc \"Asks.\";\n" "" "" ""

#guard (unreadData given hosts).isEmpty
#eval judged "a host function called both ways" hosts []
#guard callVerdicts hosts == some []
#eval gives "a host function called both ways" hosts 154 (fun _ => .int 64 false 77)

end Kernel.ReadProgram.Fixtures
