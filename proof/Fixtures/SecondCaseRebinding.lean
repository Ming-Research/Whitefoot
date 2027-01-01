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
  let unformed := (c.premiseProblems secondCaseDerives fun q => states.lookup q).1.take 2
  let [(_, p, before, info)] := fillsIn c fn |
    some s!"no unique fill continuation ({(fillsIn c fn).length}); accepts {d.accepts}, missing {d.missingCalls.length}, incomplete {d.incompleteFlow.length}, unformed {d.unformedCalls.length}, {unformed}"
  if !d.unreadableContracts.isEmpty then return "unreadable contracts"
  if !d.incompleteFlow.isEmpty then return s!"incomplete flow, {unformed}"
  if !d.missingCalls.isEmpty then return s!"missing calls, {unformed}"
  if !d.unformedCalls.isEmpty then return s!"unformed calls, {unformed}"
  let some st := states.lookup p | some "no caller state"
  let here := st.applyAll before
  let (_, args) := callArgView here info
  let some actual := (info.contract.params.zip args).lookup "count" | some "no actual count"
  let [.holds .requirement 0 (.rel (.cmp .le value (.lit 64 false 4))) none] :=
    owedAtCall info.contract args | some "requirement 0 not instantiated"
  if !value.beq actual then return "requirement 0 is not about the actual count"
  if d.accepts != passes then
    return s!"accepts is {d.accepts}, expected {passes}; others {d.others}, index failures {d.failures.length}, call rejections {(callRejections c secondCaseDerives).length}, {unformed}"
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
  -- element targets
  ("an element target written after the rebind reads 5",
    inMain ["  let counts = array_filled::<u64, 4>(value: 2_u64);", "  let p = &counts[0_u64];",
      "  set p = &counts[1_u64];", "  set counts[1_u64] = 5_u64;"] "p^",
    "main", false),
  -- a guard about the old target proves nothing about the new one
  ("a guard on the old target does not bound the new target 5",
    inMain (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  if p^ <= 4_u64 {", "    set p = &m;"]) "p^"
      ["  }"],
    "main", false),
  ("a guard on the old target with a new target 2",
    inMain (lets [("n", 4), ("m", 2)] ++ ["  let p = &n;", "  if p^ <= 4_u64 {", "    set p = &m;"]) "p^"
      ["  }"],
    "main", true),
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

/-- `p` refers to `n` at the loop's entry and to `m` from its first iteration's
rebinding on, so a read at the header or after it can meet either value
[REF-1, STATE-5]. -/
private def aroundLoop (n m : Nat) (body : List String) (after : List String := []) : Option Tree :=
  relay "flag: u64" (lets [("n", n), ("m", m)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {"] ++ body ++ ["  }"] ++ after)

/-- `q` reaches `k` two iterations after `p` is bound to it, so only a third
iteration writes 5 there; no iteration binds either to `m` [REF-1]. -/
private def handedOn (arg : String) : Option Tree :=
  relay "flag: u64" (lets [("n", 2), ("m", 2), ("k", 2)] ++ ["  let p = &n;", "  let q = &n;", "  for (i in 0_u64..flag) {",
    "    set q^ = 5_u64;", "    set q = p;", "    set p = &k;", "  }", fillR arg])

private def loops : List (String × Option Tree × String × Bool) := [
  ("2,4 a loop's rebinding, read after it", aroundLoop 2 4 ["    set p = &m;"] [fillR "p^"], "relay", true),
  ("2,5 a loop's rebinding, read after it", aroundLoop 2 5 ["    set p = &m;"] [fillR "p^"], "relay", false),
  ("5,2 a loop's rebinding, read after it", aroundLoop 5 2 ["    set p = &m;"] [fillR "p^"], "relay", false),
  ("2,4 read before the loop's rebinding", aroundLoop 2 4 [fillR "p^", "    set p = &m;"], "relay", true),
  ("2,5 read before the loop's rebinding", aroundLoop 2 5 [fillR "p^", "    set p = &m;"], "relay", false),
  ("2,4 a branch of the loop rebinds, read at the join",
    aroundLoop 2 4 ["    if i <= 2_u64 {", "      set p = &m;", "    }", fillR "p^"], "relay", true),
  ("2,5 a branch of the loop rebinds, read at the join",
    aroundLoop 2 5 ["    if i <= 2_u64 {", "      set p = &m;", "    }", fillR "p^"], "relay", false),
  ("5,4 a branch of the loop rebinds, read at the join",
    aroundLoop 5 4 ["    if i <= 2_u64 {", "      set p = &m;", "    }", fillR "p^"], "relay", false),
  ("a rebinding to the place it already has", aroundLoop 4 2 ["    set p = &n;"] [fillR "p^"], "relay", true),
  ("5 written through a reference handed on, read beside it", handedOn "m", "relay", true)
]

/-- Reads through a reference after a write that reaches its referent
[STATE-3]. -/
private def written : List (String × Option Tree × String × Bool) := [
  ("a write of 3 through a rebound reference, read through it",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 3_u64;"]) "p^", "main", true),
  ("a write of 5 through a rebound reference, read through it",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 5_u64;"]) "p^", "main", false),
  ("a write of 3 through a reference, read through it",
    inMain (lets [("m", 2)] ++ ["  let p = &m;", "  set p^ = 3_u64;"]) "p^", "main", true)
]

/-- Soundness alone: a program that can reach 5 must not be accepted. -/
private def rejected : List (String × Option Tree) := [
  ("loop rebind 5,4 reaches 5", inRelay (lets [("n", 5), ("m", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^"),
  ("loop rebind 4,5 reaches 5", inRelay (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    set p = &m;", "  }"]) "p^"),
  ("call in loop reads 5 on the second round",
    relay "flag: u64" (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {",
      fillR "p^", "    set p = &m;", "  }"])),
  ("write 5 after the loop through a reference it rebinds, then read m",
    aroundLoop 2 2 ["    set p = &m;"] ["  set p^ = 5_u64;", fillR "m"]),
  ("write 5 through a reference rebound for it alone, then read m",
    aroundLoop 2 2 ["    set p = &m;", "    set p^ = 5_u64;", "    set p = &n;"] [fillR "m"]),
  ("write 5 through a reference rebound for it on one branch, then read m",
    aroundLoop 2 2 ["    if i <= 2_u64 {", "      set p = &m;", "    }", "    set p^ = 5_u64;", "    set p = &n;"] [fillR "m"]),
  ("write 5 in the loop through a reference it rebinds, then read m",
    aroundLoop 2 2 ["    set p^ = 5_u64;", "    set p = &m;"] [fillR "m"]),
  ("write 5 in the third iteration through a reference handed on, then read k", handedOn "k"),
  ("write 5 in the loop through a copy made on one branch, then read m",
    aroundLoop 2 2 ["    if i <= 2_u64 {", "      let r = p;", "      set r^ = 5_u64;", "    }", "    set p = &m;"] [fillR "m"]),
  ("write 5 through a rebound p, then read m",
    inMain (lets [("n", 2), ("m", 2)] ++ ["  let p = &n;", "  set p = &m;", "  set p^ = 5_u64;"]) "m")
]

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
private def unsound (_ : Unit) : List String :=
  rejected.filterMap fun (name, tree) =>
    match tree with
    | none => some s!"{name}: not derived"
    | some t => if (checkTree t).accepts then some s!"{name}: accepted" else none

/-- Controls without a rebind, to locate a limit. -/
private def controls : List (String × Option Tree × String × Bool) := [
  ("control: write through p without a rebind, read m",
    inMain (lets [("m", 2)] ++ ["  let p = &m;", "  set p^ = 3_u64;"]) "m", "main", true),
  ("control: loop that does not rebind",
    inRelay (lets [("n", 4)] ++ ["  let p = &n;", "  for (i in 0_u64..flag) {", "    let t = p^;", "  }"]) "p^",
    "relay", true),
  ("control: loop that rebinds a different reference",
    inRelay (lets [("n", 4), ("m", 5)] ++ ["  let p = &n;", "  let r = &n;", "  for (i in 0_u64..flag) {", "    set r = &m;", "  }"]) "p^",
    "relay", true)
]

/-- A loop that binds `p` to a binding of its body, which is gone where `p` is
read next [REF-1]: the read is not formed, and a program with such a step is
not accepted, whatever its other checks give. -/
private def outward (target : String) : Option Tree :=
  aroundLoop 2 2 ["    let t = 2_u64;", s!"    set p = &{target};"] [fillR "p^"]

#guard (outward "t").any fun tree => !(checkTree tree).unformedSteps.isEmpty && !(checkTree tree).accepts
#guard (outward "m").any fun tree => (checkTree tree).unformedSteps.isEmpty && (checkTree tree).accepts

private def problems (_ : Unit) : List String :=
  (cases ++ loops ++ written ++ controls).filterMap fun (name, tree, fn, passes) =>
    (check tree fn passes).map fun why => s!"{name}: {why}"

#eval show IO Unit from do
  unless (problems ()).isEmpty do
    throw (IO.userError ("rebinding cases:\n" ++ "\n".intercalate (problems ())))

#eval show IO Unit from do
  unless (unsound ()).isEmpty do
    throw (IO.userError ("accepted though 5 is reachable: " ++ " | ".intercalate (unsound ())))

#guard (unsound ()).isEmpty
#guard (problems ()).isEmpty

end SecondCaseRuns.Rebinding
