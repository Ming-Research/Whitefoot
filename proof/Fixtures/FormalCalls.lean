import Whitefoot.StateProof.SuppliedComparison
import Fixtures.ParallelLaws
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

/-! ## The names of the parameters -/

/-- A call of an interface member whose second parameter has the name `second`. -/
private def memberNamed (second : String) : SourceProgram :=
  beside ("interface Step {\n  fn move_by(at: u64, " ++ second ++ ": u64) -> r: u64 pure;\n}\n\n" ++
      "fn first(a: u64, b: u64) -> r: u64 pure {\n  return a;\n}\n\n" ++
      "binding Moving : Step {\n  move_by = first;\n}\n\n" ++
      "fn apply<interface Step>(n: u64) -> r: u64 pure {\n  let x = Step::move_by(at: n, " ++ second ++ ": n);\n" ++
      "  return x;\n}\n")
    "  let x = apply::<Moving>(n: 9_u64);\n"

-- Two parameters of one signature with one name are a redeclaration [TYPE-6].
#guard (unreadData given (memberNamed "by")).isEmpty
#guard ((unreadData given (memberNamed "at")).map (·.form)).contains .unlistedBinding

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
#eval binds "another order reverses the requirement" (beside ("fn put(hi: u64, lo: u64) -> r: unit pure contract {\n  requires lo <= hi;\n} {\n  return unit;\n}\n\n" ++
    "fn apply<fn op(lo: u64, hi: u64) -> r: unit pure contract {\n  requires lo <= hi;\n}>() -> result: unit pure {\n  let x = op(lo: 1_u64, hi: 2_u64);\n  return unit;\n}\n")
    "  let x = apply::<fn put>();\n") 1 [("Kernel.PlaceKind.requirement 0", "fn put>();")]

/-! ## Type invariants -/

#eval through "a parameter's invariant"
  (processBundle (include_str "../../tests/conformance/cases/type11-pos-generic-function-formal.wf")) []

/-- A caller that relies on the invariant of the type its formal gives. A formal
is no function of the build, so a call through it gives the invariants of its
result, as a call of any function of the source does [REL-3]. -/
def reliesOnType (bound : String) : SourceProgram :=
  beside (small ++ "fn below(n: u64) -> r: unit pure contract {\n  requires n <= " ++ bound ++ ";\n} {\n  return unit;\n}\n\n" ++
      "fn make(n: u64) -> r: Small pure {\n  return Small(n: 3_u64);\n}\n\n" ++
      "fn apply<fn op(n: u64) -> r: Small pure>(n: u64) -> result: unit pure {\n  let s = op(n: n);\n" ++
      "  let v = s.n;\n  let y = below(n: v);\n  return unit;\n}\n")
    "  let x = apply::<fn make>(n: 9_u64);\n"

#eval through "the invariant of a formal's result" (reliesOnType "15_u64") []
#eval through "more than the invariant of a formal's result" (reliesOnType "14_u64")
  [("requirement", "let y = below(n: v);")]

/-- The close of a state through a formal, with this value written before. The
atomic statement owes the state's invariant where its block ends. -/
def closeWith (value : String) (direct : Bool := false) : SourceProgram :=
  let text := (include_str "../../tests/conformance/cases/type11-neg-shared-close-function-actual.wf").replace "31_u64" value
  let call := "close_through::<State, fn shared_close::<State>>(cell: move cell)"
  let src := if direct then text.replace call "shared_close::<State>(shared: move cell)" else text
  processBundle (src ++
    "\nfn main() -> result: unit pure {\n  return unit;\n}\n")

/-- What the state chapter refuses of a program whose atomic statements name
writable handles to states that do not settle once, which its typing says and
the reader does not. -/
def refusedAtomic (src : SourceProgram) : List (String × String) :=
  (refusalsOf src (handles := some fun prm => { prm with
      readOnlyTarget := fun _ _ _ => some false, settles := fun _ _ _ => some false })).map fun (why, s) =>
    (why, (s.map (lineAt src)).getD "nowhere")

/-- Both the close and the subsequent access through the payload must succeed
when the block preserves the invariant. -/
def checkClose (direct : Bool) (value : String) (expected : List (String × String)) : IO Unit := do
  let src := closeWith value direct
  let faults := refusedAtomic src
  let bindings := bindingRefusals src
  demand (if faults == expected && bindings.isEmpty then []
    else [s!"close, direct {direct}, value {value}: {faults}, bindings {bindings}\n"])

#eval checkClose true "15_u64" []
#eval checkClose false "15_u64" []
#eval checkClose false "31_u64" [("state", "atomic s = &cell {")]

/-! ## Waiting, guards and made objects [WAIT-3, SHARE-1, SHARE-2] -/

/-- Chapter 12's typing of the programs below, whose states are each a `u8`. -/
def contextTyping : SourceTyping :=
  { firstCaseTyping with typeOf := fun t => if t == "u8" then 0 else 2 }

def contextRules (src : SourceProgram) : List String :=
  let b := builtOf given src
  let o := outerOf b
  (sourceRejections (rowInputs b o (selectedOf b)) b.source contextTyping).map (·.rule)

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

/-- A guard that calls a formal: each of the two declarations may be marked
`repeatable`, and the formal has this row. -/
def guardedBy (formal actual : String) (row : String := "reads(at)") : SourceProgram := bundle
  ("fn seen(k: &u8) -> r: Bool reads(k)" ++ actual ++ " {\n  return k^ > 0_u8;\n}\n\nfn apply<fn op(at: &u8) -> r: Bool " ++
    row ++ formal ++ ">() -> result: unit pure waits {\n  let cell = shared_new::<u8>(value: 0_u8);\n" ++
    "  atomic v = &cell when op(at: v) {\n    set v^ = 1_u8;\n  }\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure waits {\n  let x = apply::<fn seen>();\n  return unit;\n}\n")

/-- What is wrong with the guard of each atomic statement: what it writes, and
how many of its calls are not repeatable. -/
def guardFaults (src : SourceProgram) : List (List String × Nat) :=
  let b := builtOf given src
  let o := outerOf b
  (atomicStmtsOf (rowInputs b o (selectedOf b)) b.source contextTyping).map fun a =>
    (a.guardWrites, a.guardUnrepeatable.length)

#eval context "a guard through a repeatable formal" (guardedBy " repeatable" " repeatable") []
#eval context "a guard through a plain formal bound to a repeatable function" (guardedBy "" " repeatable") ["SHARE-2"]
#eval context "a guard through a formal that writes" (guardedBy " repeatable" " repeatable" "reads(at), writes(at)") ["SHARE-2"]
#guard guardFaults (guardedBy " repeatable" " repeatable") == [([], 0)]
#guard guardFaults (guardedBy "" " repeatable") == [([], 1)]
#guard guardFaults (guardedBy " repeatable" " repeatable" "reads(at), writes(at)") == [(["through v"], 0)]
-- a formal that is repeatable needs a function that is [FN-4]
#eval demand (if (refusedBy (guardedBy " repeatable" "")).contains "6 FN-4" then []
  else [s!"a plain function for a repeatable formal: {refusedBy (guardedBy " repeatable" "")}\n"])

/-- A guard whose formal takes a decision cell. The function bound to it is
repeatable, so what its formal says alone decides. -/
def decidedBy (formal : String) : SourceProgram := bundle
  ("fn open(c: &DecisionCell) -> r: Bool pure repeatable {\n  return True();\n}\n\nfn apply<fn op(at: &DecisionCell) -> r: Bool pure" ++
    formal ++ ">() -> result: unit pure waits {\n  let held = decision_cell_new();\n  let cell = shared_new::<u8>(value: 0_u8);\n" ++
    "  atomic v = &cell when op(at: &held) {\n    set v^ = 1_u8;\n  }\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure waits {\n  let x = apply::<fn open>();\n  return unit;\n}\n")

/-- The calls of each atomic statement's guard that are not repeatable. -/
def guardCalls (src : SourceProgram) : List (List String) :=
  let b := builtOf given src
  let o := outerOf b
  (atomicStmtsOf (rowInputs b o (selectedOf b)) b.source contextTyping).map (·.guardUnrepeatable)

#eval context "a guard's formal takes a decision cell" (decidedBy " repeatable") []
#eval context "a guard's plain formal takes a decision cell" (decidedBy "") ["SHARE-2"]
-- the one call is the formal's, by the formal's own name at its instance
#eval demand (match guardCalls (decidedBy "") with
  | [[name]] => if name.endsWith " formal 0" then [] else [s!"the guard's call: {name}\n"]
  | calls => [s!"the guard's calls: {calls}\n"])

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

/-- The host writes only its first argument. Its formal permits both,
with different parameter names (#2401). -/
private def hostWrites := modules
  "fn apply<fn ask(at: &u64, other: &u64) -> r: u64 writes(at), writes(other)>(n: &u64, m: &u64) -> result: u64 writes(n), writes(m) {
  let a = ask(at: n, other: m);
  return a;
}

fn run() -> result: u64 pure {
  let x = 1_u64;
  let y = 2_u64;
  let a = pkg::a::probe(p: &x, q: &y);
  let b = apply::<fn pkg::a::probe>(n: &x, m: &y);
  let w = a +wrap b;
  return w;
}
" "public fn probe(p: &u64, q: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

private def memberProgram := modules
  "interface Stage {
  fn ask(at: &u64, other: &u64) -> r: u64 writes(at), writes(other);
}

binding Acting : Stage {
  ask = pkg::a::probe;
}

fn apply<interface Stage>(n: &u64, m: &u64) -> result: u64 writes(n), writes(m) {
  let a = Stage::ask(at: n, other: m);
  return a;
}

fn run() -> result: u64 pure {
  let x = 1_u64;
  let y = 2_u64;
  let a = pkg::a::probe(p: &x, q: &y);
  let b = apply::<Acting>(n: &x, m: &y);
  let w = a +wrap b;
  return w;
}
" "public fn probe(p: &u64, q: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

local instance : DecidableEq Ty := Ty.decEq

private def checkHostWrites (src : SourceProgram) : IO Unit := do
  let .ok r := readParallel given src | throw (IO.userError "missing parallel reading")
  let _ := r.built.typeSys
  let [link] := r.outer.formals | throw (IO.userError "expected one formal call")
  let views := ParallelLaws.testViews r
  unless views[4]? == some true && views[6]? == some true && views[7]? == some true do
    throw (IO.userError s!"nodesAgree, argumentsAgree and writesFromRows must hold for both calls: {views}")
  let mut hits := []
  for c in r.outer.calls do
    let bound := c.caller == link.caller
    let some t := r.code.base.params.target c.caller c.offset | throw (IO.userError "missing actual")
    let some body := r.calls.readings.lookup c.caller | throw (IO.userError "missing caller")
    let some (j, _) := body.sites.find? (fun e => e.2 == c.site && (body.view.node e.1).callSite?.isSome)
      | throw (IO.userError s!"no call at {repr c.site}")
    let some site := (body.view.node j).callSite? | throw (IO.userError "missing call")
    let some actual := boundaryOf r.calls.functions t.name | throw (IO.userError "missing actual boundary")
    let some formal := boundaryOf r.calls.functions site.callee | throw (IO.userError "missing formal boundary")
    let spelling := r.outer.formal? c.caller c.offset
    unless StateProof.SuppliedComparison.matchesAt r.calls.functions t.name site &&
        r.outer.formalSite? c.caller c.site == spelling do
      throw (IO.userError "the actual row must fit the boundary at this call")
    if bound then
      let readOnly := { formal with row := formal.row.map fun e => { e with cat := .reads } }
      let missing := { formal with row := [] }
      let wrong := { formal with row := formal.row.drop 1 }
      let aliased := site.args.take 1 ++ site.args.take 1
      unless c.site == link.site && c.offset == link.offset && spelling == some link.formal &&
          site.callee == link.formal && site.targetName == link.target &&
          !StateProof.SuppliedComparison.agrees actual readOnly site.args &&
          (actual.substRow site.args).map (·.arg) == [0] &&
          (formal.substRow site.args).map (·.arg) == [0, 1] &&
          !StateProof.SuppliedComparison.matchesAt r.calls.functions link.formal site &&
          !StateProof.SuppliedComparison.agrees actual missing site.args &&
          !StateProof.SuppliedComparison.agrees actual wrong site.args &&
          !StateProof.SuppliedComparison.coveredAt actual wrong aliased do
        throw (IO.userError "wrong target, missing write or wrong parameter ordinal")
    else
      unless spelling.isNone && site.callee == t.name && site.implementation.isNone &&
          c.site != link.site && (r.outer.formalSite? c.caller link.site).isNone &&
          (r.outer.formalSite? link.caller c.site).isNone do
        throw (IO.userError "unexpected formal at a direct call")
    hits := bound :: hits
  unless hits.length == 2 && hits.contains true && hits.contains false && r.unread.isEmpty do
    throw (IO.userError "expected both calls to the same host")

#eval checkHostWrites hostWrites
#eval checkHostWrites memberProgram

end Kernel.ReadProgram.Fixtures
