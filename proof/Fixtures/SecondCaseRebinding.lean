import Fixtures.FirstCaseStates
import Whitefoot.WalkSafe
import Fixtures.Lowering
import Whitefoot.SecondCaseWalk

/-!
# Rebound reference targets at the second program's call

Each source rebinds a reference and passes its referent to `fill`, whose
requirement is `count <= 4_u64` [REL-6]. A case passes only when the call
reaches the symbolic code exactly once, the projection is complete, and
the verdict matches a value computed by hand from the source. The expected
verdict is decided from the values every path to the call can read, not
from the compiler's output.
-/

namespace SecondCaseRuns.Rebinding

open Kernel

private abbrev Code := SrcCode secondCaseStateSetting

private def fillsIn (c : Code) (fn : String) :
    List (SPt × SPt × List (Act secondCaseStateSetting) × CallInfo secondCaseStateSetting) :=
  c.order.filterMap fun q =>
    match SymCode.into c q with
    | .continuation p before info _ =>
      if p.fn == fn && info.callee == "fill" then some (q, p, before, info) else none
    | _ => none

/-- `none` when the case is as expected, else why it is not. -/
private def check (tree : Option Tree) (fn : String) (passes : Bool) : Option String := do
  let some tree := tree | some "the source is not derived"
  let c := secondCaseSymOf (readSource tree)
  let states := statesOf c secondCaseDerives
  let d := secondCaseChecks tree (secondCasePrIn states)
  let [(_, p, before, info)] := fillsIn c fn |
    some s!"no unique fill continuation ({(fillsIn c fn).length}); accepts {d.accepts}, missing {d.missingCalls.length}, incomplete {d.incompleteFlow.length}, unformed {d.unformedCalls.length}"
  if !d.unreadableContracts.isEmpty then return "unreadable contracts"
  if !d.incompleteFlow.isEmpty then return "incomplete flow"
  if !d.missingCalls.isEmpty then return "missing calls"
  if !d.unformedCalls.isEmpty then return "unformed calls"
  let some st := states.lookup p | some "no caller state"
  let here := st.applyAll before
  let (_, args) := callArgView here info
  let some actual := (info.contract.params.zip args).lookup "count" | some "no actual count"
  let [.holds .requirement 0 (.rel (.cmp .le value (.lit 64 false 4))) none] :=
    owedAtCall info.contract args | some "requirement 0 not instantiated"
  if !value.beq actual then return "requirement 0 is not about the actual count"
  if d.accepts != passes then return s!"accepts is {d.accepts}, expected {passes}"
  match callRejections c secondCaseDerives with
  | [] => if passes then none else some "no rejection reported"
  | [⟨_, .holds .requirement 0 _ none, .semantic⟩] =>
    if passes then some "unexpected rejection" else none
  | _ => some "unexpected rejection shape"

private def replaced (lines : List String) : Option Tree := do
  let source := secondCaseLines.flatMap fun l => if l.startsWith "  fill(" then lines else [l]
  let .derived tree _ := judgeRecord .source (linesBytes source) | none
  return tree

private def relay (params : String) (body : List String) : Option Tree := do
  let lines := secondCaseLines ++ ["fn relay(" ++ params ++ ") -> result: unit pure {",
    "  let a = array_filled::<u64, 4>(value: 0_u64);"] ++ body ++ ["  return unit;", "}"]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return tree

private def checkTree (tree : Tree) : SecondCaseJudgment :=
  let states := statesOf (secondCaseSymOf (readSource tree)) secondCaseDerives
  secondCaseChecks tree (secondCasePrIn states)

private def u (n : Nat) : String := toString n ++ "_u64"
private def lets (xs : List (String × Nat)) : List String :=
  xs.map fun (x, n) => s!"  let {x} = {u n};"
private def fillM (arg : String) : String := s!"  fill(values: &values, count: {arg}, base: 3_u64);"
private def fillR (arg : String) : String := s!"  fill(values: &a, count: {arg}, base: 3_u64);"
private def inMain (pre : List String) (arg : String) (post : List String := []) : Option Tree :=
  replaced (pre ++ [fillM arg] ++ post)
private def inRelay (pre : List String) (arg : String) (post : List String := []) : Option Tree :=
  relay "flag: u64" (pre ++ [fillR arg] ++ post)

private def cases : List (String × Option Tree × String × Bool) := [
  -- two rebinds in a row: only the last target counts
  ("2,5,4 rebinding twice reads 4",
    inMain (lets [("n", 2), ("m", 5), ("k", 4)] ++ ["  let p = &n;", "  set p = &m;", "  set p = &k;"]) "p^",
    "main", true),
  ("2,4,5 rebinding twice reads 5",
    inMain (lets [("n", 2), ("m", 4), ("k", 5)] ++ ["  let p = &n;", "  set p = &m;", "  set p = &k;"]) "p^",
    "main", false),
  ("5,5,4 rebinding twice reads 4",
    inMain (lets [("n", 5), ("m", 5), ("k", 4)] ++ ["  let p = &n;", "  set p = &m;", "  set p = &k;"]) "p^",
    "main", true),
  -- a write to the old target does not reach the rebound reference
  ("writing the old target after the rebind leaves the read at 4",
    inMain (lets [("n", 2), ("m", 4)] ++ ["  let p = &n;", "  set p = &m;", "  set n = 5_u64;"]) "p^",
    "main", true),
  ("overwriting the new target replaces its old 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  set p = &m;", "  set m = 3_u64;"]) "p^",
    "main", true),
  -- a value copied before the rebind
  ("a copy made before the rebind keeps 4",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  let c = p^;", "  set p = &m;"]) "c",
    "main", true),
  ("the reference read after the same rebind sees 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  let c = p^;", "  set p = &m;"]) "p^",
    "main", false),
  -- an alias keeps the target it was formed with
  ("an alias formed before the rebind still reads 4",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  let q = p;", "  set p = &m;"]) "q^",
    "main", true),
  ("an alias formed after the rebind reads the new target 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  set p = &m;", "  let q = p;", "  set p = &n;"]) "q^",
    "main", false),
  ("an alias formed after the rebind, then p moved back, reads 4",
    inMain (lets [("n", 5), ("m", 4)] ++ ["  let p = &n;", "  set p = &m;", "  let q = p;", "  set p = &n;"]) "q^",
    "main", true),
  -- a write through the rebound reference
  ("writing 5 through the rebound p reaches the by-name read of m",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 5_u64;"]) "m",
    "main", false),
  ("writing 5 through the rebound p leaves n at 2",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 5_u64;"]) "n",
    "main", true),
  ("writing 3 through the rebound p replaces m's 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 3_u64;"]) "p^",
    "main", true),
  -- element targets
  ("an element target written after the rebind reads 5",
    inMain ["  let counts = array_filled::<u64, 4>(value: 2_u64);", "  let p = &counts[0_u64];",
      "  set p = &counts[1_u64];", "  set counts[1_u64] = 5_u64;"] "p^",
    "main", false),
  ("a write to the element the reference left reads 2",
    inMain ["  let counts = array_filled::<u64, 4>(value: 2_u64);", "  let p = &counts[0_u64];",
      "  set p = &counts[1_u64];", "  set counts[0_u64] = 5_u64;"] "p^",
    "main", true),
  -- a guard about the old target proves nothing about the new one
  ("a guard on the old target does not bound the new target 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  if p^ <= 4_u64 {", "    set p = &m;"]) "p^"
      ["  }"],
    "main", false),
  ("a guard on the old target with a new target 2",
    inMain (lets [("n", 4), ("m", 2)] ++ ["  let p = &n;", "  if p^ <= 4_u64 {", "    set p = &m;"]) "p^"
      ["  }"],
    "main", true),
  -- loops: the rebind may or may not have run
  ("a loop that may rebind to 4 leaves 5 reachable",
    inRelay (lets [("n", 5), ("m", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^",
    "relay", false),
  ("a loop that may rebind among 2 and 4 stays within 4",
    inRelay (lets [("n", 2), ("m", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^",
    "relay", true),
  ("a loop that may rebind from 4 to 5 can read 5",
    inRelay (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^",
    "relay", false),
  ("a call in the loop reads 5 on the second round",
    relay "flag: u64" (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {",
      fillR "p^", "    set p = &m;", "  }"]),
    "relay", false),
  ("a call in the loop before a rebind among 2 and 4 stays within 4",
    relay "flag: u64" (lets [("n", 2), ("m", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {",
      fillR "p^", "    set p = &m;", "  }"]),
    "relay", true),
  -- branches
  ("both arms rebind away from 5 to 2 and 4",
    relay "flag: u64" (lets [("n", 5), ("m", 2), ("k", 4)] ++ ["  let p = &n;", "  if flag <= 4_u64 {",
      "    set p = &m;", "  } else {", "    set p = &k;", "  }", fillR "p^"]),
    "relay", true),
  ("both arms rebind away from 5 to 2 and 5",
    relay "flag: u64" (lets [("n", 5), ("m", 2), ("k", 5)] ++ ["  let p = &n;", "  if flag <= 4_u64 {",
      "    set p = &m;", "  } else {", "    set p = &k;", "  }", fillR "p^"]),
    "relay", false),
  ("a second rebind to 5 on a narrower branch",
    inRelay (lets [("n", 2), ("m", 4), ("k", 5)] ++ ["  let p = &n;", "  if flag <= 4_u64 {",
      "    set p = &m;", "  }", "  if flag <= 2_u64 {", "    set p = &k;", "  }"]) "p^",
    "relay", false),
  ("a second rebind to 3 on a narrower branch",
    inRelay (lets [("n", 2), ("m", 4), ("k", 3)] ++ ["  let p = &n;", "  if flag <= 4_u64 {",
      "    set p = &m;", "  }", "  if flag <= 2_u64 {", "    set p = &k;", "  }"]) "p^",
    "relay", true),
  ("a nested rebind reaches 5 on one path",
    inRelay (lets [("n", 2), ("m", 4), ("k", 5)] ++ ["  let p = &n;", "  if flag <= 4_u64 {",
      "    set p = &m;", "    if flag <= 2_u64 {", "      set p = &k;", "    }", "  }"]) "p^",
    "relay", false)
]

/-- Soundness alone: a program that can reach 5 must not be accepted. -/
private def rejected : List (String × Option Tree) := [
  ("loop rebind 5,4 reaches 5", inRelay (lets [("n", 5), ("m", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^"),
  ("loop rebind 4,5 reaches 5", inRelay (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^"),
  ("call in loop reads 5 on the second round",
    relay "flag: u64" (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {",
      fillR "p^", "    set p = &m;", "  }"])),
  ("write 5 through a rebound p, then read m",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 5_u64;"]) "m")
]

private def unsound : List String :=
  rejected.filterMap fun (name, tree) =>
    match tree with
    | none => some s!"{name}: not derived"
    | some t => if (checkTree t).accepts then some s!"{name}: accepted" else none

/-- Controls without a rebind, to locate a limit. -/
private def controls : List (String × Option Tree × String × Bool) := [
  ("control: write through p without a rebind, read m",
    inMain (lets [("m", 2)] ++ ["  let p = &m;", "  set p^ = 3_u64;"]) "m", "main", true),
  ("control: element write elsewhere, no rebind",
    inMain ["  let counts = array_filled::<u64, 4>(value: 2_u64);", "  let p = &counts[1_u64];",
      "  set counts[0_u64] = 5_u64;"] "p^", "main", true),
  ("control: loop that does not rebind",
    inRelay (lets [("n", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    let t = p^;", "  }"]) "p^",
    "relay", true),
  ("control: loop that rebinds a different reference",
    inRelay (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  let r = &n;", "  for (i in 0_u64..flag) {", "    set r = &m;", "  }"]) "p^",
    "relay", true)
]

private def problems : List String :=
  (cases ++ controls).filterMap fun (name, tree, fn, passes) =>
    (check tree fn passes).map fun why => s!"{name}: {why}"

#eval show IO Unit from do
  unless problems.isEmpty do
    throw (IO.userError ("rebinding cases: " ++ " | ".intercalate problems))

#eval show IO Unit from do
  unless unsound.isEmpty do
    throw (IO.userError ("accepted though 5 is reachable: " ++ " | ".intercalate unsound))

#guard unsound.isEmpty
#guard problems.isEmpty

end SecondCaseRuns.Rebinding
