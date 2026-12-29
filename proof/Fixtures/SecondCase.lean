import Fixtures.FirstCaseStates
import Whitefoot.WalkSafe
import Fixtures.Lowering
import Whitefoot.SecondCaseWalk

/-!
# The second whole program's runs

`Whitefoot/SecondCase.lean` gives the second whole program's rows and
`Whitefoot/SecondCaseState.lean` its symbolic code. The recorded execution
under the empty environment supplies every machine for the safety checks, the exit and
the STATE-1 walk. Chapter 7 checks ownership, chapter 8 the indexed read
and write, and chapter 9's calls owe REL-6 requirements. The lowered walk
checks the state at each running frame, including the two access sites.
-/

namespace SecondCaseRuns

open Kernel

/-- The transcription has no overlap site, so no point of it is a member's. -/
instance : PointReading OwnFixture.Pt := {}

-- A two-element array distinguishes the slot count from the four
-- outer parts of storage. A flat four-element aggregate has no slots.
private def twoWords := OwnFixture.storage 2 2 0 [some (u64V 7), some (u64V 9)]
private def wordsTy (n : Nat) := MT.owned (arrayTy (.int 64 false) n)
#guard secondCaseTyped twoWords (wordsTy 2)
#guard (walkPath secondCaseStateSetting (fun _ => some 1) twoWords (wordsTy 2)
  [.index "i"]).map Prod.fst == some [Layout.slots, 1]
#guard !secondCaseTyped (.agg false 0 (Parts.ofList (List.replicate 4 (some (u64V 0))))) (wordsTy 4)

/-- Whether a name holding a truth value is a variant of `Bool` in the
case's relation setting. -/
private def flagIs (b : Bool) (variant : String) : Option Bool :=
  let fr : RelFrame secondCaseRelSetting :=
    { entry := {}, now := {}, history := [],
      roots := [{ name := "flag", root := .binding ([], 0) "flag", held := .owned (Owned.bool b),
                  ty := MT.owned Ty.bool }] }
  evalRel secondCaseRelSetting fr (.isV (.name "flag") false variant)

#guard flagIs true "True" == some true
#guard flagIs true "False" == some false
#guard flagIs false "True" == some false
#guard flagIs false "False" == some true

/-- The machines of the program's one execution under the empty
environment, from its start. -/
def secondMachines : List (Machine SourcePt) :=
  FirstCaseProbe.picked secondCaseCode {} 2000 (Machine.start secondCaseCode)

-- Each machine from the start through the end admits no stuck strand
-- [SAFE-1]. A conflict requires distinct strand IDs [SAFE-3, EXEC-4].
#guard secondMachines.all (noneStuck secondCaseCode ({} : Env).unordered)
#guard secondMachines.all fun m => m.record && m.trace.all (fun e => e.strand == [])

-- The execution ends with status 0.
#guard (secondMachines.getLast?.bind (·.ended)) == some [.owned (exitStatusValue 0)]

-- Chapter 12's views and GIVE-1 find nothing.
#guard (sourceRejections secondCaseParams secondCaseSource secondCaseTyping).isEmpty
#guard (giveFailures secondCaseTree).isEmpty

-- `fill` requires `count <= 4_u64`, and `total` requires nothing.
#guard (secondCaseContract secondCaseSource "fill").any fun c =>
  match c.requires with
  | [.rel (.cmp .le (.name "count") (.lit 64 false 4))] => true
  | _ => false
#guard (secondCaseContract secondCaseSource "total").any fun c => c.requires.isEmpty && c.ensures.isEmpty

-- Every point of the symbolic code has a state.
#guard !secondCaseSym.table.isEmpty
#guard secondCaseSym.table.all fun (q, _) => secondCaseStates.any (·.1 == q)

/-- Check each ready frame using the library's arrival records and
witnesses, supplying each returned value at the call's continuation. -/
private def walkCovers (c : SrcCode secondCaseStateSetting) : List String :=
  match secondMachines with
  | [] => ["no starting machine"]
  | m :: rest =>
    let last := rest.foldl (SecondCaseWalk.advance c) (factsStart (SecondCaseWalk.spec c) m)
    last.problems.map FirstCaseStates.problemText

/-- STATE-1 decided at every arrival of the execution. -/
def coverProblems : List String := walkCovers secondCaseSym

#eval show IO Unit from do
  unless coverProblems.isEmpty do
    throw (IO.userError ("second case's states: " ++ " | ".intercalate coverProblems))

#guard coverProblems.isEmpty

/-- The value the binding `x` of the activation of the first frame at point
`pt` holds there, in the machines of a run. -/
def heldAt {P : Type} [BEq P] (ms : List (Machine P)) (pt : P) (x : String) : Option Held :=
  ms.findSome? fun m =>
    m.strands.findSome? fun st =>
      match st.frames with
      | f :: _ => if f.point == pt then m.store.get? (Place.binding f.act x) else none
      | [] => none

-- `main` tests `sum == 18_u64` with `sum` holding 18.
#guard heldAt secondMachines { fn := "main", pos := [3] } (binderName "sum" [2]) == some (.owned (.int 64 false 18))

-- The array at scope exit has no handles or allocations to release.
#guard match heldAt secondMachines { fn := "main", pos := [3] } (binderName "values" [0]) with
  | some (.owned v) => !v.releaseWork
  | _ => false

/-! ## The requirement at the call -/

-- Part L8's state at the call derives `fill`'s requirement.
#guard (callRejections secondCaseSym secondCaseDerives).isEmpty

-- REL-6 must also carry a caller's fact across a change of parameter
-- name. Pass n as count, or &n as count with a requirement on count^.
private def countBound (t : Term) : Stated := .rel (.cmp .le t (.lit 64 false 4))

private def countCall (bounded byRef : Bool) (later : List (Act secondCaseStateSetting) := []) :
    Option Rejection6 :=
  let caller := stateAtEntry secondCaseStateSetting
    { fn := "caller", params := [("n", MT.owned (.int 64 false), false)], ctx := {},
      contract := { params := ["n"], result := "out", ensures := [],
                    requires := if bounded then [countBound (.name "n")] else [] } }
  let actual : Act secondCaseStateSetting :=
    if byRef then .form "arg" "n" [] (MT.ref (.one (.int 64 false))) none else .read "arg" "n" []
  let t : Term := if byRef then .deref (.name "count") else .name "count"
  callRejection secondCaseDerives (some caller) (actual :: later)
    { callee := "helper", site := "caller to helper", result := "ret", resultTy := MT.owned .unit,
      contract := { params := ["count"], result := "out", requires := [countBound t], ensures := [] },
      values := if byRef then [] else [("count", "arg")],
      refs := if byRef then [("count", "arg")] else [] }

#guard (countCall true false).isNone
#guard (countCall true true).isNone
#guard [false, true].all fun byRef =>
  match countCall false byRef with
  | some ⟨"caller to helper", .holds .requirement 0 _ none, .semantic⟩ => true
  | _ => false

-- A later act changes the referent before the call. Only the value
-- argument still denotes the earlier, bounded value.
private def changeCount : List (Act secondCaseStateSetting) :=
  [.lit "five" (.int 64 false 5) (MT.owned (.int 64 false)), .write "n" [] (.value "five") "new n"]

#guard (countCall true false changeCount).isNone
#guard (countCall true true changeCount).isSome

private def replaceFill (lines : List String) : Option Tree := do
  let source := secondCaseLines.flatMap fun l => if l.startsWith "  fill(" then lines else [l]
  let .derived tree _ := judgeRecord .source (linesBytes source) | none
  return tree

private def checkTree (tree : Tree) : SecondCaseJudgment :=
  let states := statesOf (secondCaseSymOf (readSource tree)) secondCaseDerives
  secondCaseChecks tree (secondCasePrIn states)

private abbrev CountCode := SrcCode secondCaseStateSetting
private abbrev CountState := State secondCaseStateSetting

private def fillsIn (c : CountCode) (fn : String) :
    List (SPt × SPt × List (Act secondCaseStateSetting) × CallInfo secondCaseStateSetting) :=
  c.order.filterMap fun q =>
    match SymCode.into c q with
    | .continuation p before info _ =>
      if p.fn == fn && info.callee == "fill" then some (q, p, before, info) else none
    | _ => none

-- Check the state and projection before treating a REL-6 decision as evidence.
private def fillCheck (tree : Tree) (fn : String) (pos : SPos) (passes : Bool)
    (observe : CountCode → CountState → String → Bool := fun _ _ _ => true) : Bool := Id.run do
  let c := secondCaseSymOf (readSource tree)
  let states := statesOf c secondCaseDerives
  let d := secondCaseChecks tree (secondCasePrIn states)
  let [(_, p, before, info)] := fillsIn c fn | return false
  let site := s!"{pos}.0 call"
  if p != { fn, pos } || info.site != site || !d.unreadableContracts.isEmpty ||
      !d.incompleteFlow.isEmpty || !d.missingCalls.isEmpty || !d.unformedCalls.isEmpty then return false
  let some st := states.lookup p | return false
  let some count := info.values.lookup "count" | return false
  let here := st.applyAll before
  let (_, args) := callArgView here info
  let some actual := (info.contract.params.zip args).lookup "count" | return false
  let [.holds .requirement 0 (.rel (.cmp .le value (.lit 64 false 4))) none] :=
    owedAtCall info.contract args | return false
  if !value.beq actual || !observe c here count || d.accepts != passes then return false
  match callRejections c secondCaseDerives with
  | [] => return passes
  | [⟨atSite, .holds .requirement 0 (.rel (.cmp .le v (.lit 64 false 4))) none, .semantic⟩] =>
    return !passes && atSite == site && v.beq actual
  | _ => return false

private def countAt (st : CountState) (name : String) (took : String → Option Nat) : Option Int :=
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took, place := fun _ => none }
  intIn (evalAll secondCaseStateSetting v st) (st.canon name)

private def countIs (n : Int) (_ : CountCode) (st : CountState) (name : String) : Bool :=
  countAt st name (fun _ => none) == some n

private def indirectCount (n : Nat) (target : Option Nat := none)
    (write : List String := []) : Option Tree :=
  replaceFill (["  let n = " ++ toString n ++ "_u64;", "  let p = &n;"] ++
    (target.toList.flatMap fun m => ["  let m = " ++ toString m ++ "_u64;", "  set p = &m;"]) ++ write ++
    ["  fill(values: &values, count: p^, base: 3_u64);"])

#guard (indirectCount 4).any fun t => fillCheck t "main" [3] true (countIs 4)
#guard (indirectCount 5).any fun t => fillCheck t "main" [3] false (countIs 5)
#guard (indirectCount 4 (some 5)).any fun t => fillCheck t "main" [5] false (countIs 5)
#guard (indirectCount 5 (some 4)).any fun t => fillCheck t "main" [5] true (countIs 4)
#guard (indirectCount 4 (some 4) ["  set m = 5_u64;"]).any fun t =>
  fillCheck t "main" [6] false (countIs 5)

-- The rebind captures the index. The call reads the new contents at
-- that index even after the binding supplying the index has changed.
#guard (replaceFill [
  "  let counts = array_filled::<u64, 4>(value: 5_u64);",
  "  let n = 5_u64;", "  let p = &n;", "  let i = 1_u64;",
  "  set p = &counts[i];", "  set counts[i] = 4_u64;", "  set i = 0_u64;",
  "  fill(values: &values, count: p^, base: 3_u64);"]).any fun t =>
  fillCheck t "main" [8] true (countIs 4)

private def countRelay (params : String) (body : List String) : Option Tree := do
  let lines := secondCaseLines ++ ["fn relay(" ++ params ++ ") -> result: unit pure {",
    "  let a = array_filled::<u64, 4>(value: 0_u64);"] ++ body ++ ["  return unit;", "}"]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return tree

private def branchCount (n m : Nat) (between : List String := []) : Option Tree :=
  countRelay "flag: u64" ([
    "  let n = " ++ toString n ++ "_u64;", "  let m = " ++ toString m ++ "_u64;",
    "  let p = &n;", "  if flag <= 4_u64 {", "    set p = &m;", "  }"] ++ between ++
    ["  fill(values: &a, count: p^, base: 3_u64);"])

private def branchCounts (branch : Nat) (n m : Int) (c : CountCode) (st : CountState) (name : String) : Bool :=
  let site : SourcePt := { fn := "relay", pos := [branch + 1] }
  let readFrom := fun (pos : SPos) join inputs expected =>
    match c.arrive { fn := "relay", pos } site with
    | [edge] => edge.join.any fun (j, i) =>
      j == join && (inputs : List Nat).contains i &&
        countAt st name (fun q => if q == j then some i else none) == some expected
    | _ => false
  match c.joinOf site, st.joins with
  | some j, [([], actual, [i, k])] =>
    j == actual && (c.preds site).length == 2 &&
      readFrom [branch, 0, 0] j [i, k] m && readFrom [branch] j [i, k] n
  | _, _ => false

#guard (branchCount 2 4).isSome && (branchCount 4 5).isSome
#guard (branchCount 2 4).any fun t => fillCheck t "relay" [5] true (branchCounts 4 2 4)
#guard (branchCount 4 5).any fun t => fillCheck t "relay" [5] false (branchCounts 4 4 5)
-- The earlier read's type facts hold on only one input to the second join.
#guard (branchCount 2 4 ["  if flag <= 3_u64 {", "    let saved = p^;", "  }"]).any fun t =>
  fillCheck t "relay" [6] true

/-- Starting with a projected reference join, add joins where one edge
copies the reference and the other keeps its holder's previous version. -/
private def sharedReadState (layers m : Nat) : Option (CountState × String × String × Nat) := do
  let tree ← branchCount 2 m
  let c := secondCaseSymOf (readSource tree)
  let site : SourcePt := { fn := "relay", pos := [5] }
  let st ← (statesOf c secondCaseDerives).lookup (SPt.of site)
  let first ← c.joinOf site
  let [arm] := c.arrive { fn := "relay", pos := [4, 0, 0] } site | none
  let (j, rebind) ← arm.join
  guard (j == first)
  let root ← st.names.lookup "p"
  let st := (List.range layers).foldl (fun (st : CountState) i =>
    let j := s!"copy join {i}"
    let saved := j ++ " reference"
    let base := st.readInto saved root []
    let copies := base.write root [] (.value (base.canon saved)) (j ++ " version")
    join secondCaseStateSetting j base [copies, base]) st
  let st := st.readInto "shared reference" root []
  return (st, st.canon "shared reference", first, rebind)

private def sharedReadCheck (layers m : Nat) (passes : Bool) : Bool := Id.run do
  let some (st, ref, first, rebind) := sharedReadState layers m | return false
  let some (_, selection, reads) := st.refReads ref [] | return false
  let here := st.readThrough "shared count" ref []
  let call := callRejection secondCaseDerives (some here) []
    { callee := "fill", site := "shared call", result := "ret", resultTy := MT.owned .unit,
      contract := { params := ["count"], result := "out", ensures := [], requires := [countBound (.name "count")] },
      values := [("count", "shared count")] }
  if reads.length != 2 || selection.joins.length != layers + 1 then return false
  let verdict := match call with
    | none => passes
    | some ⟨"shared call", .holds .requirement 0 _ none, .semantic⟩ => !passes
    | _ => false
  if !verdict then return false
  return [0, 1].all fun edge =>
    let value := countAt here "shared count" (fun j => some (if j == first then edge else 0))
    value == some (if edge == rebind then m else 2) &&
    value == countAt here "shared count" (fun j => some (if j == first then edge else 1))

#guard sharedReadCheck 0 4 true
#guard sharedReadCheck 12 4 true
#guard sharedReadCheck 3 5 false

private def guardedCount (write : List String := []) : Option Tree :=
  countRelay "flag: u64, n: u64, m: u64" ([
    "  let p = &n;", "  if flag <= 4_u64 {", "    set p = &m;", "  }",
    "  if p^ <= 4_u64 {"] ++ write ++
    ["    fill(values: &a, count: p^, base: 3_u64);", "  }"])

private def aliasedCount (before after : Nat) : Option Tree :=
  countRelay "flag: u64" [
    "  let n = 2_u64;", s!"  let m = {before}_u64;", "  let p = &n;", "  let q = &m;",
    "  if flag <= 4_u64 {", "    set p = &m;", "  }",
    s!"  set q^ = {after}_u64;", "  fill(values: &a, count: p^, base: 3_u64);"]

private def singleAliasWrites (before after : Nat) : List String :=
  [ "  let n = 2_u64;", s!"  let m = {before}_u64;", "  let p = &n;", "  let q = &m;",
    "  set p = &m;", s!"  set q^ = {after}_u64;"]

private def singleAliasedCount (before after : Nat) (between : List String := []) : Option Tree :=
  replaceFill (singleAliasWrites before after ++ between ++
    ["  fill(values: &values, count: p^, base: 3_u64);"])

private def singleAliasAfterJoin (written : Nat) : Option Tree :=
  countRelay "flag: u64" (singleAliasWrites 5 written ++
    ["  if flag <= 4_u64 {", "    let saved = p^;", "  }",
      "  fill(values: &a, count: p^, base: 3_u64);"])

#guard (guardedCount []).any fun t => fillCheck t "relay" [3, 0, 0] true
#guard (guardedCount ["    set m = 5_u64;"]).any fun t => fillCheck t "relay" [3, 0, 1] false
#guard (aliasedCount 5 4).any fun t => fillCheck t "relay" [7] true (branchCounts 5 2 4)
#guard (aliasedCount 4 5).any fun t => fillCheck t "relay" [7] false (branchCounts 5 2 5)
#guard (singleAliasedCount 5 4).any fun t => fillCheck t "main" [7] true (countIs 4)
#guard (singleAliasedCount 4 5).any fun t => fillCheck t "main" [7] false (countIs 5)

#guard (singleAliasAfterJoin 4).any fun t => fillCheck t "relay" [8] true (branchCounts 7 4 4)
#guard (singleAliasAfterJoin 5).any fun t => fillCheck t "relay" [8] false (branchCounts 7 5 5)
#guard (singleAliasedCount 5 4 ["  set q^ = p^;"]).any fun t =>
  fillCheck t "main" [8] true (countIs 4)
#guard (singleAliasedCount 4 5 ["  set q^ = p^;"]).any fun t =>
  fillCheck t "main" [8] false (countIs 5)

-- The expression has no result when selection is absent or ambiguous.
#guard
  let target : RefTarget := { cond := [⟨"j", 0⟩], root := "n", ver := "first", path := [] }
  let read : RefRead := { target, version := "current", path := [] }
  let current : Held := .owned (u64V 5)
  let memo := [("first", some (.owned (u64V 4))), ("current", some current)]
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => some 0, place := fun _ => none }
  let selection : RefSelection := { root := "choice", joins := [("choice", ⟨"k", [(0, "")]⟩)] }
  let value := fun v reads => nodeContent secondCaseStateSetting v memo (fun _ => none)
    ⟨"count", .val (.refRead reads selection), MT.owned (.int 64 false)⟩
  value v [read] == some current &&
    (value { v with took := fun j => if j == "k" then none else some 0 } [read]).isNone &&
    (value { v with took := fun j => if j == "j" then none else some 0 } [read]).isNone &&
    (value v [read, read]).isNone

-- Keep the source and graph while removing the continuation from the REL-6 walk.
#guard (indirectCount 4).any fun t =>
  let src := readSource t
  let c := secondCaseSymOf src
  match fillsIn c "main" with
  | [(q, p, _, _)] =>
    let broken := { c with order := c.order.filter (· != q) }
    missingCalls secondCaseParams (secondCaseStateParams src) src broken == [(p, "fill")]
  | _ => false

-- A write through the rebound value must reach the join.
private def lostInput := replaceFill [
  "  let n = 4_u64;", "  let m = 5_u64;", "  let p = &n;",
  "  if n == 4_u64 {", "    set p = &m;", "    set n = p^;", "  }",
  "  fill(values: &values, count: n, base: 3_u64);"]

#guard lostInput.any fun t => fillCheck t "main" [5] false
#guard lostInput.any fun t =>
  let src := readSource t
  let c := secondCaseSymOf src
  let states := statesOf c secondCaseDerives
  let write : SourcePt := { fn := "main", pos := [4, 0, 1] }
  let call : SourcePt := { fn := "main", pos := [5] }
  let broken := { c with arrivals := c.arrivals.filter fun (edge, _) => edge.1 != write }
  !(c.arrive write call).isEmpty &&
    broken.arrivals.any (fun (edge, _) => edge.2 == call) &&
    missingCalls secondCaseParams (secondCaseStateParams src) src broken == [] &&
    incompleteFlow secondCaseParams src broken states == [write]

-- A rebound parameter no longer names its entry referent [REF-1].
private def parameterCall (rebind : Bool) : Option Tree := do
  let extra := ["fn relay(p: &u64) -> result: unit reads(p) contract {",
    "  requires p^ <= 4_u64;", "} {",
    "  let a = array_filled::<u64, 4>(value: 0_u64);"] ++
    (if rebind then ["  let m = 5_u64;", "  let t = &m;", "  set p = &t^;"] else []) ++
    ["  fill(values: &a, count: p^, base: 3_u64);", "  return unit;", "}"]
  let .derived tree _ := judgeRecord .source (linesBytes (secondCaseLines ++ extra)) | none
  return tree

#guard (parameterCall false).any fun t => fillCheck t "relay" [1] true
#guard (parameterCall true).any fun t => fillCheck t "relay" [4] false (countIs 5)

-- The first call writes a through p. The next call cannot use the
-- branch's pre-call bound on a[i] [CALL-6, STATE-3].
private def bareWrite := replaceFill [
  "  let a = array_filled::<u64, 4>(value: 0_u64);", "  let p = &a;", "  let i = 0_u64;",
  "  if p^[i] <= 4_u64 {",
  "    fill(values: p, count: 1_u64, base: 5_u64);",
  "    fill(values: &values, count: p^[i], base: 3_u64);", "  }"]

#guard bareWrite.isSome
#guard bareWrite.any fun t =>
  let c := secondCaseSymOf (readSource t)
  c.order.any fun q =>
    match SymCode.into c q with
    | .continuation p before info _ =>
      p.pos == [4, 0, 0] && (info.refs.lookup "values").isSome &&
        (stateAt c secondCaseDerives p).any fun st =>
          let here := st.applyAll before
          let a := binderName "a" [1]
          let edges := c.arrive { fn := p.fn, pos := p.pos } { fn := p.fn, pos := p.pos, phase := discardPhase }
          info.argumentsFormed here && (callWrites secondCaseStateSetting info here.canon).length == 1 &&
            (callContinuation secondCaseStateSetting here info).rootVer a != here.rootVer a &&
            edges.any fun e => e.writes.any (·.1 == info.writeName 0)
    | _ => false
#guard bareWrite.any fun t =>
  match callRejections (secondCaseSymOf (readSource t)) secondCaseDerives with
  | [⟨"[4, 0, 1].0 call", .holds .requirement 0 _ none, .semantic⟩] => true
  | _ => false
#guard bareWrite.any fun t =>
  let d := checkTree t
  !d.accepts && d.unformedCalls.isEmpty && d.missingCalls.isEmpty && d.incompleteFlow.isEmpty

-- An owned array cannot stand for the reference parameter.
private def wrongMode := replaceFill ["  fill(values: values, count: 4_u64, base: 3_u64);"]
#guard wrongMode.isSome
#guard wrongMode.any fun t =>
  let d := checkTree t
  !d.accepts && d.unformedCalls == [({ fn := "main", pos := [1] }, "fill")]

-- The value of q names the same path as p [REF-1]. The version made by
-- the substituted write must get its content from a on return [STATE-3].
private def aliasWrite := replaceFill [
  "  let a = array_filled::<u64, 4>(value: 0_u64);", "  let p = &a;", "  let q = p;",
  "  fill(values: q, count: 1_u64, base: 5_u64);"]

private def aliasSite : SPt := { fn := "main", pos := [4] }

#guard aliasWrite.any fun t => (checkTree t).accepts
#guard aliasWrite.any fun t =>
  let c := secondCaseSymOf (readSource t)
  c.order.any fun q =>
    match SymCode.into c q with
    | .continuation p before info _ =>
      p == aliasSite && (stateAt c secondCaseDerives p).any fun st =>
        let here := st.applyAll before
        let a := binderName "a" [1]
        info.argumentsFormed here && (callContinuation secondCaseStateSetting here info).rootVer a != here.rootVer a &&
          (c.arrive { fn := "main", pos := [4] } { fn := "main", pos := [4], phase := discardPhase }).any fun e =>
            e.writes.any (·.1 == info.writeName 0)
    | _ => false
-- Keep the argument and continuation intact, removing only the witness
-- for the array. A missing write must block the call judgment.
#guard aliasWrite.any fun t =>
  let c := secondCaseSymOf (readSource t)
  let broken := { c with arrivals := c.arrivals.map fun (key, arrivals) =>
    (key, if SPt.of key.1 == aliasSite then
      arrivals.map fun e => { e with writes := [] }
    else arrivals) }
  unformedCalls broken (statesOf broken secondCaseDerives) == [(aliasSite, "fill")]

-- A reassignment leaves the written root to the reference's value, whose
-- paths the arrival reads. Without its record the call is not usable.
private def reboundWrite := replaceFill ["  let a = array_filled::<u64, 4>(value: 0_u64);", "  let p = &a;",
  "  set p = &values;", "  fill(values: p, count: 1_u64, base: 5_u64);"]
#guard reboundWrite.any fun t =>
  let d := checkTree t
  d.unformedCalls.isEmpty && d.missingCalls.isEmpty && d.incompleteFlow.isEmpty
#guard reboundWrite.any fun t =>
  let c := secondCaseSymOf (readSource t)
  let broken := { c with arrivals := c.arrivals.map fun (key, arrivals) =>
    (key, arrivals.map fun e => if SPt.of key.1 == aliasSite then { e with writes := [] } else e) }
  unformedCalls broken (statesOf broken secondCaseDerives) == [(aliasSite, "fill")]

-- Only a call on a path to another iteration changes the header [STATE-5].
private def loopWrite (leaves : Bool) := replaceFill ([
  "  let a = array_filled::<u64, 4>(value: 0_u64);", "  let p = &a;", "  let i = 0_u64;",
  "  if p^[i] <= 4_u64 {", "    for (j in 0_u64..1_u64) {",
  "      fill(values: p, count: 1_u64, base: 5_u64);"] ++
  (if leaves then ["      break;"] else []) ++
  ["    }", "    fill(values: &values, count: p^[i], base: 3_u64);", "  }"])

private def loopWrites (t : Tree) : Option (List (String × SPath)) := do
  let c := secondCaseSymOf (readSource t)
  let pt : SPt := { fn := "main", pos := [4, 0, 0], tag := "header" }
  let .header _ _ h := SymCode.into c pt | none
  (h.writes.filter fun w => h.counted.map (·.root) != some w.1).mapM fun (r, c) => if c.word.isNone then some (r, c.path) else none

#guard (loopWrite true).bind loopWrites == some []
#guard (loopWrite false).bind loopWrites == some [(binderName "a" [1], [])]
#guard (loopWrite false).any fun t =>
  match callRejections (secondCaseSymOf (readSource t)) secondCaseDerives with
  | [⟨"[4, 0, 1].0 call", .holds .requirement 0 _ none, .semantic⟩] => true
  | _ => false
#guard (loopWrite false).any fun t =>
  let d := checkTree t
  !d.accepts && d.unformedCalls.isEmpty && d.missingCalls.isEmpty && d.incompleteFlow.isEmpty

-- The call precedes a write through q. Only a path back to the header
-- can make that write change the count seen by the call [STATE-5].
private def aliasLoop (leaves : Bool) := replaceFill [
  "  let n = 4_u64;", "  let p = &n;", "  let q = p;",
  "  for (j in 0_u64..2_u64) {",
  "    fill(values: &values, count: n, base: 3_u64);",
  "    set q^ = 5_u64;", if leaves then "    break;" else "    continue;", "  }"]

private def countVersionKept (t : Tree) : Option Bool := do
  let c := secondCaseSymOf (readSource t)
  let states := statesOf c secondCaseDerives
  let loopPt : SPt := { fn := "main", pos := [4] }
  let h := { loopPt with tag := "header" }
  let .header _ _ info := SymCode.into c h | none
  let n := binderName "n" [1]
  let before ← (← states.lookup loopPt).rootVer n
  let atHead ← (← states.lookup h).rootVer n
  let atCall ← (← states.lookup { fn := "main", pos := [4, 0, 0] }).rootVer n
  guard (atCall == atHead)
  guard (atHead == if info.writes.contains (n, { path := [] }) then info.name ++ " " ++ n else before)
  return atHead == before

#guard (aliasLoop true).bind countVersionKept == some true
#guard (aliasLoop true).any fun t => (checkTree t).accepts
#guard (aliasLoop false).bind countVersionKept == some false
#guard (aliasLoop false).any fun t =>
  let d := checkTree t
  !d.accepts && d.unformedCalls.isEmpty && d.missingCalls.isEmpty && d.incompleteFlow.isEmpty &&
    match callRejections (secondCaseSymOf (readSource t)) secondCaseDerives with
    | [⟨"[4, 0, 0].0 call", .holds .requirement 0 _ none, .semantic⟩] => true
    | _ => false

-- A header lists a direct assignment only when a path from it reaches a
-- next-header input of the loop: one that returns, or breaks out of the
-- loop, does not [STATE-5]. The loop is at position [3]; `m` is declared at
-- [1] and `k` at [2]. A counted loop lists its counter besides, which
-- `Fixtures/LoopStretches.lean` checks.
private def headerWritesAt (lines : List String) (loopPos : SPos) : Option (List (String × SPath)) := do
  let t ← replaceFill (["  let m = 0_u64;", "  let k = 0_u64;"] ++ lines)
  let c := secondCaseSymOf (readSource t)
  let .header _ _ h := SymCode.into c { fn := "main", pos := loopPos, tag := "header" } | none
  (h.writes.filter fun w => h.counted.map (·.root) != some w.1).mapM fun (r, c) => if c.word.isNone then some (r, c.path) else none

private def sameWrites (got? : Option (List (String × SPath))) (want : List (String × SPath)) : Bool :=
  got?.any fun got => got.length == want.length && want.all got.contains

private def leaveMain := "  return exit_status(code: 0_u8);"
private def mRoot := binderName "m" [1]
private def kRoot := binderName "k" [2]

-- An assignment followed by a return reaches no header, of either loop.
private def returnInInner := ["  loop {", "    loop {", "      set m = 2_u64;", leaveMain, "    }", "  }"]
#guard sameWrites (headerWritesAt returnInInner [3]) []
#guard sameWrites (headerWritesAt returnInInner [3, 0, 0]) []

-- A `break` leaves the inner loop and the outer one continues.
private def breakInInner := ["  loop {", "    loop {", "      set m = 2_u64;", "      break;", "    }", "  }"]
#guard sameWrites (headerWritesAt breakInInner [3, 0, 0]) []
#guard sameWrites (headerWritesAt breakInInner [3]) [(mRoot, [])]

-- The end of the body, a `continue` and a counted loop's body reach the header.
#guard sameWrites (headerWritesAt ["  loop {", "    set m = 2_u64;", "  }"] [3]) [(mRoot, [])]
#guard sameWrites (headerWritesAt ["  loop {", "    set m = 2_u64;", "    continue;", "  }"] [3]) [(mRoot, [])]
#guard sameWrites (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set m = 2_u64;", "  }"] [3]) [(mRoot, [])]
#guard sameWrites (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set m = 2_u64;", "    continue;", "  }"] [3]) [(mRoot, [])]
#guard sameWrites (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set m = 2_u64;", leaveMain, "  }"] [3]) []

-- One arm leaves and the other continues.
#guard sameWrites (headerWritesAt ["  loop {", "    if m == 0_u64 {", "      set m = 2_u64;", leaveMain,
  "    } else {", "      set k = 1_u64;", "    }", "  }"] [3]) [(kRoot, [])]

-- A `set` whose value is a call, and a `set` nested in a conditional and in
-- an inner loop, reach the header where a path from it reaches the loop's
-- next header and not before a `return`.
private def lists (got? : Option (List (String × SPath))) (root : String) : Bool :=
  got?.any fun got => got.contains (root, [])
private def omits (got? : Option (List (String × SPath))) (root : String) : Bool :=
  got?.any fun got => !got.contains (root, [])
private def callSet := "    set m = total(values: &values);"
private def effectSet := "    set r = fill(values: &values, count: 1_u64, base: 3_u64);"
private def rRoot := binderName "r" [3]
#guard lists (headerWritesAt ["  loop {", callSet, "  }"] [3]) mRoot
#guard omits (headerWritesAt ["  loop {", callSet, leaveMain, "  }"] [3]) mRoot
#guard lists (headerWritesAt ["  let r = unit;", "  loop {", effectSet, "  }"] [4]) rRoot
#guard omits (headerWritesAt ["  let r = unit;", "  loop {", effectSet, leaveMain, "  }"] [4]) rRoot
#guard lists (headerWritesAt ["  loop {", "    if m == 0_u64 {", callSet, "    }", "  }"] [3]) mRoot
#guard omits (headerWritesAt ["  loop {", "    if m == 0_u64 {", callSet, leaveMain, "    }", "  }"] [3]) mRoot
-- The arms of a `match` have edges, so a `set` in an arm is listed where a
-- path from it reaches the next header: the arm that returns writes nothing.
private def matchArms := ["  loop {", "    match m {", "      0_u64 => {", "        set k = 1_u64;",
  "      }", "      else => {", "        set m = 2_u64;", "      }", "    }", "  }"]
#guard lists (headerWritesAt matchArms [3]) kRoot && lists (headerWritesAt matchArms [3]) mRoot
private def matchReturns := ["  loop {", "    match m {", "      0_u64 => {", "        set k = 1_u64;", leaveMain,
  "      }", "      else => {", "        set m = 2_u64;", "      }", "    }", "  }"]
#guard omits (headerWritesAt matchReturns [3]) kRoot && lists (headerWritesAt matchReturns [3]) mRoot

-- A direct assignment keeps its field and payload steps: only a subscript
-- stands for any value [STATE-5]. `s` is declared at [3], its loop is at [4].
private def sRoot := binderName "s" [3]
private def fieldLoop (target : String) := ["  let s = 0_u64;", "  loop {", "    set " ++ target ++ " = 2_u64;", "  }"]
#guard sameWrites (headerWritesAt (fieldLoop "s.x") [4]) [(sRoot, [.field "x"])]
#guard sameWrites (headerWritesAt (fieldLoop "s.x[0_u64]") [4]) [(sRoot, [.field "x", .index "*"])]
#guard sameWrites (headerWritesAt (fieldLoop "s[1_u64].x") [4]) [(sRoot, [.index "*", .field "x"])]
#guard sameWrites (headerWritesAt (fieldLoop "s.Pair.x") [4]) [(sRoot, [.payload "Pair" "x"])]
#guard sameWrites (headerWritesAt (fieldLoop "s") [4]) [(sRoot, [])]

-- A `match` has an edge for each of its arms, or for none: where an arm
-- names a constant its point is incomplete, and where every arm has an edge
-- the match is complete and each arm's edge is needed to say so [STATE-1].
private def matchIn (arms : List String) : Option Tree :=
  replaceFill (["  let m = 0_u64;", "  let k = 0_u64;", "  match m {"] ++ arms ++ ["  }"])
private def matchPoint : SourcePt := { fn := "main", pos := [3] }
private def supportedArms := ["    0_u64 => {", "      set k = 1_u64;", "    }", "    else => {", "      set m = 2_u64;", "    }"]
private def emptyArms := ["    0_u64 => {", "    }", "    else => {", "    }"]
private def constArms := ["    limit => {", "      set k = 1_u64;", "    }", "    else => {", "      set m = 2_u64;", "    }"]
private def flowOf (t : Tree) (drop : Option Nat := none) : List SourcePt :=
  let src := readSource t
  let c := secondCaseSymOf src
  let states := statesOf c secondCaseDerives
  let broken := { c with arrivals := c.arrivals.map fun (key, es) =>
    (key, if key.1 == matchPoint then es.filter fun e => e.choice != drop else es) }
  incompleteFlow secondCaseParams src broken states
#guard (matchIn supportedArms).any fun t => (flowOf t).isEmpty
#guard (matchIn emptyArms).any fun t => (flowOf t).isEmpty
#guard (matchIn supportedArms).any fun t => flowOf t (some 1) == [matchPoint]
#guard (matchIn emptyArms).any fun t => flowOf t (some 0) == [matchPoint]
#guard (matchIn constArms).any fun t => (flowOf t).contains matchPoint
#guard (matchIn constArms).any fun t =>
  (secondCaseSymOf (readSource t)).arrivals.all fun (key, _) => key.1 != matchPoint
-- An inner counted loop can be left, so its body's write reaches both headers;
-- before a `return` in its body it reaches neither, and before a `continue`
-- of the outer loop it reaches the outer header only.
private def innerLoop (label : String) (body : List String) :=
  ["  loop" ++ label ++ " {", "    for (j in 0_u64..2_u64) {"] ++ body ++ ["    }", "  }"]
#guard lists (headerWritesAt (innerLoop "" ["      set m = 2_u64;"]) [3]) mRoot &&
  lists (headerWritesAt (innerLoop "" ["      set m = 2_u64;"]) [3, 0, 0]) mRoot
#guard omits (headerWritesAt (innerLoop "" ["      set m = 2_u64;", leaveMain]) [3]) mRoot &&
  omits (headerWritesAt (innerLoop "" ["      set m = 2_u64;", leaveMain]) [3, 0, 0]) mRoot
#guard lists (headerWritesAt (innerLoop " @outer" ["      set m = 2_u64;", "      continue @outer;"]) [3]) mRoot &&
  omits (headerWritesAt (innerLoop " @outer" ["      set m = 2_u64;", "      continue @outer;"]) [3, 0, 0]) mRoot

-- A binding the body declares is no root of the header, and a subscript
-- stands for any value.
#guard sameWrites (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    let b = 0_u64;", "    set b = 1_u64;", "  }"] [3]) []
#guard sameWrites (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set values[j] = 1_u64;", "  }"] [3])
  [(binderName "values" [0], [.index "*"])]

-- Direct assignments, a write through an alias and a call's write share one
-- reachability: all three reach the header on a `continue`, only the alias
-- write where the other arm leaves.
private def mixedLoop (body : List String) := headerWritesAt ([
  "  let n = 4_u64;", "  let p = &n;", "  let q = p;", "  for (j in 0_u64..2_u64) {"] ++ body ++ ["  }"]) [6]
private def nRoot := binderName "n" [3]
#guard sameWrites (mixedLoop ["    fill(values: &values, count: 1_u64, base: 3_u64);", "    set q^ = 5_u64;",
  "    set m = 1_u64;", "    continue;"]) [(mRoot, []), (binderName "values" [0], []), (nRoot, [])]
#guard sameWrites (mixedLoop ["    fill(values: &values, count: 1_u64, base: 3_u64);", "    set q^ = 5_u64;",
  "    set m = 1_u64;", leaveMain]) []
#guard sameWrites (mixedLoop ["    if m == 0_u64 {", "      set m = 1_u64;", leaveMain, "    } else {",
  "      set q^ = 5_u64;", "    }"]) [(nRoot, [])]

-- More paths from a `set` to the next header [STATE-5]. A `break @outer`
-- leaves both loops; a `break` of the inner loop lets the outer one go on; a
-- `break` of this loop leaves it on the arm that sets and the other arm goes
-- back; an inner loop that cannot be left cuts the outer header off.
private def listsAt (got? : Option (List (String × SPath))) (root : String) (path : SPath) : Bool :=
  got?.any fun got => got.contains (root, path)
private def valuesRoot := binderName "values" [0]
#guard omits (headerWritesAt (innerLoop " @outer" ["      set m = 2_u64;", "      break @outer;"]) [3]) mRoot &&
  omits (headerWritesAt (innerLoop " @outer" ["      set m = 2_u64;", "      break @outer;"]) [3, 0, 0]) mRoot
#guard lists (headerWritesAt ["  loop {", "    loop {", "      break;", "    }", "    set m = 2_u64;", "  }"] [3]) mRoot &&
  omits (headerWritesAt ["  loop {", "    loop {", "      break;", "    }", "    set m = 2_u64;", "  }"] [3, 0, 0]) mRoot
#guard lists (headerWritesAt ["  loop {", "    set m = 2_u64;", "    loop {", "      if k == 0_u64 {", "        break;",
  "      }", "    }", "  }"] [3]) mRoot
#guard omits (headerWritesAt ["  loop {", "    set m = 2_u64;", "    loop {", "      if k == 0_u64 {", leaveMain,
  "      }", "    }", "  }"] [3]) mRoot
#guard lists (headerWritesAt ["  loop {", "    set m = 2_u64;", "    if k == 0_u64 {", "      break;", "    }", "  }"] [3]) mRoot
#guard omits (headerWritesAt ["  loop {", "    if k == 0_u64 {", "      set m = 2_u64;", "      break;", "    }", "  }"] [3]) mRoot
-- A subscripted assignment is cut off by a `return` like any other.
#guard listsAt (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set values[j] = 1_u64;", "  }"] [3]) valuesRoot [.index "*"]
#guard !listsAt (headerWritesAt ["  for (j in 0_u64..2_u64) {", "    set values[j] = 1_u64;", leaveMain, "  }"] [3]) valuesRoot [.index "*"]

-- A written block can parse even though the relation reader cannot read
-- a unit literal. Losing the postcondition must not erase the requirement.
private def unreadableContractTree : Option Tree := do
  let lines := secondCaseLines.map fun l =>
    if l.startsWith "fn total(" then
      "fn total(values: &Array<u64, 4>) -> sum: u64 reads(values) contract { requires 5_u64 <= 4_u64; ensures unit == unit; } {"
    else l
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  let decl ← secondCaseDecl (readSource tree) "total"
  let block ← decl.kids.find? (·.prod == "contract_block")
  guard (RelRead.contractBlock block).isNone
  return tree

#guard unreadableContractTree.isSome
#guard unreadableContractTree.any fun tree =>
  let src := readSource tree
  let states := statesOf (secondCaseSymOf src) secondCaseDerives
  let decision := secondCaseChecks tree (secondCasePrIn states)
  !decision.accepts && decision.unreadableContracts == ["total"] &&
    (secondCaseDeclared src "total").isNone &&
    (src.fn? "total").any fun f => ((secondCaseStateParams src).entry f).isNone

/-! ## Chapter 7's reading -/

open OwnFixture SecondCaseBody

-- REF-1 keeps the upper endpoint of [0,3) when i changes to 1.
-- The lower endpoint of [1,4) is a new occurrence of the same binding.
private def endpointState : State secondCaseStateSetting :=
  let ty := MT.owned (.int 64 false)
  ({} : State secondCaseStateSetting).applyAll
    [.lit "three" (.int 64 false 3) ty, .declare "i" "i" "three" "v0",
     .read "old" "i" [], .lit "one" (.int 64 false 1) ty,
     .write "i" [] (.value "one") "v1", .read "new" "i" []]

private def endpointAnswers : Query String → Bool :=
  let b : Body String :=
    { syms := [(1, "i"), (2, "i")],
      nodes := [cNode [.formRange "left" (cWhole "values") 0 1] [1],
                cNode [.assign (cWhole "i") (.leaf (.lit (cU64 1)))] [2],
                cNode [.formRange "right" (cWhole "values") 2 3] []] }
  prOfStates secondCaseDerives noHeads [b] (fun _ _ => some endpointState) 0 2

#guard endpointState.canon "old" == "three" && endpointState.canon "new" == "one"
#guard endpointAnswers (.le 2 2)
#guard !endpointAnswers (.le 1 2)
#guard !rangesApart endpointAnswers 0 1 2 3

/-- The subscript bounds [OP-4] in the written form read by
`NoHoleObserved` and the resolved form on the reference parameter. -/
def secondCaseFacts : List (Nat × Query String) :=
  [(1, iSymF), (2, iSymT)].flatMap fun (fn, i) =>
    [(fn, .ltLen i (via "values")), (fn, .ltLen i ⟨.refParam "values", []⟩)]

/-- The integers parts hold, in order. -/
def partInts : Parts → List Int
  | .full (.int _ _ z) rest => z :: partInts rest
  | .full _ rest => partInts rest
  | _ => []

/-- A patch giving the value of an operation chapter 7 does not model
(`Src.op`): the aggregate of its operands the lowering writes in its place to
binding `x` (`srcValue`) becomes `op` of their integers, and every other
write stays. -/
def opPatch (x : String) (op : List Int → Owned) : Row Pt → Row Pt :=
  patchRow (fun p h =>
    match p.root, p.path, h with
    | .binding _ y, [], .owned (.agg _ _ ps) => if y == x then .owned (op (partInts ps)) else h
    | _, _, _ => h) id

/-- `a +wrap b` of `u64`s [OP-17]. -/
def wrapAdd : List Int → Owned
  | [a, b] => .int 64 false ((a + b) % 18446744073709551616)
  | _ => .unit

/-- `a +wrap b + 1`, a wrong sum the controls give `fill`. -/
def wrapAddOne : List Int → Owned
  | [a, b] => .int 64 false ((a + b + 1) % 18446744073709551616)
  | _ => .unit

/-- The loop's advance of its binder by one. -/
def succOf : List Int → Owned
  | [a] => .int 64 false ((a + 1) % 18446744073709551616)
  | _ => .unit

/-- A counted loop's test `a < b`. -/
def below : List Int → Owned
  | [a, b] => Owned.bool (decide (a < b))
  | _ => .unit

/-- The test `a == b`. -/
def same : List Int → Owned
  | [a, b] => Owned.bool (a == b)
  | _ => .unit

/-- The values of the operations of the transcription, at the nodes that
compute them, `fill`'s sum by `add`. -/
def secondCasePatches (add : List Int → Owned) : List (Pt × (Row Pt → Row Pt)) := [
  ((0, 3), opPatch testM same),
  ((1, 0), opPatch moreF below),
  ((1, 2), opPatch vF add),
  ((1, 4), opPatch iF succOf),
  ((1, 5), opPatch moreF below),
  ((2, 1), opPatch moreT below),
  ((2, 4), opPatch sumT wrapAdd),
  ((2, 5), opPatch iT succOf),
  ((2, 6), opPatch moreT below)]

/-- The transcription lowered, with the facts its judgment needs and the
values of its operations. -/
def secondCaseLowered : Lowered :=
  { prog := secondCaseProg, facts := secondCaseFacts, patch := secondCasePatches wrapAdd }

/-- The lowered run, checked at every step against the transcription under
the library's cells (`checkRun`). -/
def loweredReport : Report := checkRun secondCaseLowered 600 secondCaseCells

#eval show IO Unit from do
  let ended := loweredReport.machine.ended == some [(.owned (exitStatusValue 0))]
  unless loweredReport.findings.isEmpty && ended do
    throw (IO.userError s!"lowered run: ended with status 0: {ended}; findings: {loweredReport.findings}")

#guard loweredReport.findings.isEmpty
#guard loweredReport.machine.ended == some [(.owned (exitStatusValue 0))]

/-- The machines of the lowered run. -/
def loweredMachines : List (Machine Pt) := FirstCaseProbe.picked secondCaseLowered {} 600 (Machine.start secondCaseLowered)

-- `main` tests `sum == 18_u64` with `sum` holding 18, as the rows' run does.
#guard heldAt loweredMachines (0, 4) sumM == some (.owned (.int 64 false 18))

/-- Whether the analysis of each function under the fixtures' cells and the
facts list is the analysis under the library's cells and part L8's answers:
the same states on entry to and after each node, and the same rejections. -/
def analysesAgree (pr : Nat → Nat → Query String → Bool) (facts : List (Nat × Query String)) : Bool :=
  (List.range secondCaseProg.length).all fun fn =>
    match secondCaseProg[fn]? with
    | some b =>
      let a := analyzeBody cells (fun _ q => facts.contains (fn, q)) b
      let a' := analyzeBody secondCaseCells (pr fn) b
      a.pass.ins == a'.pass.ins && a.pass.outs == a'.pass.outs && a.rejections == a'.rejections
    | none => false

#eval show IO Unit from do
  let rs := checkOwnership secondCaseCells secondCasePr secondCaseProg
  unless rs.isEmpty && accepted secondCaseCells secondCasePr secondCaseProg do
    throw (IO.userError s!"part L4 under part L8's answers: {repr rs}")
  let fs := checkOwnership cells secondCaseLowered.pr secondCaseProg
  unless accepted cells secondCaseLowered.pr secondCaseProg do
    throw (IO.userError s!"part L4 under the facts list: {repr fs}")
  unless analysesAgree secondCasePr secondCaseFacts do
    throw (IO.userError "the analyses under the facts list and under part L8's answers differ")

-- Part L4 accepts the transcription under part L8's answers, as under the
-- facts list.
#guard accepted secondCaseCells secondCasePr secondCaseProg
#guard analysesAgree secondCasePr secondCaseFacts
#guard namesFormed secondCaseProg
#guard programFormed secondCaseCells secondCasePr secondCaseProg
#guard callsTyped secondCaseCells secondCaseProg
#guard writesFromRows secondCaseProg
#guard [(1, iSymF), (2, iSymT)].all fun (fn, i) =>
  let p := cElem "values" i
  boundedIn (secondCasePr fn 3) p && boundedIn (secondCaseLowered.pr fn 3) p

/-- Required answers are read from the two access sites, independently of the
lowering's facts. A mismatch identifies the node and the spelling [OP-4]. -/
def mismatches (facts : List (Nat × Query String)) : List (Pt × Query String) :=
  secondCaseIndices.flatMap fun u =>
    let pt := (u.fn, u.node)
    (u.questions.filter fun q => facts.contains (u.fn, q) != secondCasePr u.fn u.node q).map (pt, ·)

-- Each access has its written and resolved form. Both must translate
-- to the same constant-length comparison and both are needed at that node.
#guard secondCaseIndices.map (fun u => (u.fn, u.node, u.inTarget)) == [(1, 3, true), (2, 3, false)]
#guard secondCaseIndices.all fun u =>
  match secondCaseStateAt u.fn u.node, secondCaseProg[u.fn]? with
  | some st, some b =>
    u.questions.length == 2 && u.questions.all fun q =>
      secondCasePr u.fn u.node q &&
      match q.toObligation b u.node st with
      | some (.entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4)))) => true
      | _ => false
  | _, _ => false
#guard (mismatches secondCaseFacts).isEmpty
#guard analysesAgree (prOfStates secondCaseDerives noHeads secondCaseProg secondCaseStateAt) secondCaseFacts
#guard secondCaseDecision.accepts

-- The page-count question of OP-4 is the offset below the page count measure
-- of the base, only where the base's type has that measure [TYPE-12]. The
-- array of this program has `len` alone, so the question owes nothing there.
private def pageCountBase : Option (Term × MT) := some (.name "w", MT.owned (.int 64 false))

#guard match pageCountObligation { secondCaseStateSetting with hasMeasure := fun _ m => m == "pages.len" }
    (some (.name "k")) pageCountBase with
  | some (.entails [] (.rel (.cmp .lt (.name "k") (.measure (.name "w") "pages.len")))) => true
  | _ => false
#guard match pageCountObligation secondCaseStateSetting (some (.name "k")) pageCountBase with
  | none => true
  | _ => false
#guard match pageCountObligation { secondCaseStateSetting with hasMeasure := fun _ m => m == "pages.len" }
    none pageCountBase with
  | none => true
  | _ => false

/-! ## Read the ready activations of the lowered execution -/

/-- The frame, with the arrival read at its index in the walk [STATE-1]. -/
structure Visit where
  frame : Frame Pt
  arrival : ArrivalAt secondCaseStateSetting

/-- Build the records once, then require one record for every ready frame.
A missing activation or a missing state fails the whole traversal. -/
def visits? : Option (List Visit) := do
  let r := secondCaseReading (P := Pt)
  let records := arrivalRecords r.joinOf r.preds r.opens loweredMachines
  let visits ← loweredMachines.zipIdx.mapM fun (m, i) => do
    let w ← records[i]?
    (readyOf m).mapM fun (s, f) => do
      let a ← r.readAt w s f m
      guard (secondCaseStateAt f.point.1 f.point.2).isSome
      pure ({ frame := f, arrival := a } : Visit)
  pure visits.flatten

/-- The ready visits to one node, in order. -/
def visitsTo (p : Pt) : List Visit :=
  (visits?.getD []).filter (·.frame.point == p)

/-- The expected scalar in the recorded activation and in the relation's
named frame, after applying the transcription's hidden-name mapping. -/
def Visit.hasValue (v : Visit) (st : State secondCaseStateSetting) (x binding : String) (n : Nat) : Bool :=
  st.names.lookup x == some binding &&
  ((v.arrival.frameOf st).lookup x).map (·.held) == some (.owned (cU64 n)) &&
  v.arrival.store.get? (Place.binding v.frame.act binding) == some (.owned (cU64 n))

/-- The phase and entry values at every visit to a counted-loop node.
The two tests of the same header share each new iteration's binder and sum. -/
def loopValues (pt : Pt) (st : State secondCaseStateSetting) (expected : List (Nat × Nat)) : Bool :=
  let vs := visitsTo pt
  let fill := pt.1 == 1
  vs.length == expected.length && (vs.zip expected).all fun (v, i, sum) =>
    v.hasValue st "i" (if fill then iF else iT) i &&
    (fill || v.hasValue st "sum" sumT sum)

/-- The entry correspondence for the counted test or advance [STATE-5]. -/
def loopVisits (pt : Pt) (phase : Nat) (expected : List (Nat × Nat)) : Bool :=
  match secondCasePointOf pt, secondCaseStateAt pt.1 pt.2 with
  | some p, some st =>
    p.phase == phase && p.pos == (if pt.1 == 1 then [0] else [1]) && loopValues pt st expected
  | _, _ => false

/-- Check the return state against its source state and every ready return.
The branch returning 1 has a static state even though W does not take it. -/
def returnAligned (pt : Pt) (ended : List String) (cleanup : Bool) : Bool :=
  match (secondCasePointOf pt).bind (fun p => secondCaseStates.lookup p), secondCaseStateAt pt.1 pt.2 with
  | some before, some after =>
    let st := if cleanup then after else before
    let retained := fun r => !ended.contains r
    let vs := visitsTo pt
    st.roots == before.roots.filter (fun e => retained e.1) &&
    st.names == before.names.filter (fun e => retained e.2) &&
    st.facts.map (·.id) == before.facts.map (·.id) &&
    st.nodes.map (·.name) == before.nodes.map (·.name) &&
    vs.length == (if pt == (0, 8) then 0 else 1) &&
    vs.all fun v =>
      ended.all (fun x => (v.arrival.store.get? (Place.binding v.frame.act x)).isNone) &&
      st.roots.all (fun e => ((v.arrival.place e.1).bind v.arrival.store.get?).isSome) &&
      (pt.1 != 2 || v.hasValue st "sum" sumT 18)
  | _, _ => false

#guard secondCaseSym.joins.isEmpty && secondCaseStates.all (fun p => p.2.joins.isEmpty)
#guard visits?.isSome
#guard secondCaseProg.zipIdx.all fun (b, fn) =>
  b.nodes.zipIdx.all fun (_, j) => (secondCaseStateAt fn j).isSome
#guard [(0, 9), (1, 8), (2, 9), (3, 0)].all fun pt => (secondCasePointOf pt).isNone

def headers : List (Nat × Nat) := [(0, 0), (1, 3), (2, 7), (3, 12), (4, 18)]
def advances : List (Nat × Nat) := [(0, 3), (1, 7), (2, 12), (3, 18)]

#guard loopVisits (1, 1) 2 headers
#guard loopVisits (1, 4) 3 advances
#guard loopVisits (1, 5) 2 headers.tail
#guard loopVisits (2, 2) 2 headers
#guard loopVisits (2, 5) 3 advances
#guard loopVisits (2, 6) 2 headers.tail
#guard returnAligned (0, 6) [valuesM, sumM, testM] true
#guard returnAligned (0, 8) [valuesM, sumM, testM] true
#guard returnAligned (1, 7) [lowerF, upperF, iF, moreF, "count", "base"] true
#guard returnAligned (2, 8) [lowerT, upperT, iT, moreT] true

-- The preheader lacks the current iteration's binder, and the state
-- before cleanup still names the parameters that have left scope.
#guard match secondCaseStates.lookup { fn := "total", pos := [1] } with
  | some st => !loopValues (2, 5) st advances
  | none => false
#guard !returnAligned (1, 7) [lowerF, upperF, iF, moreF, "count", "base"] false

/-- The finite local soundness and agreement checks. Equal false answers
alone would not establish truth of a derived obligation. -/
def answersHold (u : IndexUse) (b : Body String) (st : State secondCaseStateSetting)
    (a : ArrivalAt secondCaseStateSetting) (act : ActId) (val : Valuation) : Bool :=
  u.questions.length == 2 &&
    (u.questions.all fun q =>
      secondCasePr u.fn u.node q &&
      match q.toObligation b u.node st with
      | some o => frameReads secondCaseStateSetting (a.frameOf st) o.rootReads &&
                  o.decideIn secondCaseRelSetting (a.frameOf st)
      | none => false) &&
    queryAgreesAt secondCaseCells b u.node st a val a.store act u.questions

/-- Both spellings of the bound must compare the same operands as the
translated obligation `i < 4`, even when two different offsets both fit. -/
def boundOperands (fr : RelFrame secondCaseRelSetting) (store : Store)
    (act : ActId) (val : Valuation) : Query String → Bool
  | .ltLen offset base =>
    evalInt secondCaseRelSetting fr (.name "i") == some (Int.ofNat (val offset)) &&
    lenOf secondCaseCells val store act base == some 4 &&
    (offset :: base.steps.flatMap StepR.syms).all fun i => !i.keyed
  | _ => false

def operandsMatch (u : IndexUse) (st : State secondCaseStateSetting)
    (a : ArrivalAt secondCaseStateSetting) (act : ActId) (val : Valuation) : Bool :=
  u.questions.all (boundOperands (a.frameOf st) a.store act val)

/-- Read the actual captured offset before testing both translations. -/
def checksAt (u : IndexUse) (v : Visit) (st : State secondCaseStateSetting) (i : Nat) : Bool := Id.run do
  let some b := secondCaseProg[u.fn]? | return false
  let some x := b.syms.lookup u.offset | return false
  let a := v.arrival
  let some (.owned (.int 64 false z)) := a.store.get? (Place.binding v.frame.act x) | return false
  let val : Valuation := fun s => if s == u.offset then z.toNat else s.own
  return z == (i : Int) && answersHold u b st a v.frame.act val && operandsMatch u st a v.frame.act val

/-- Require four actual visits per site, each in its own iteration. -/
def visitsAgree : Bool :=
  !secondCaseIndices.isEmpty && secondCaseIndices.all fun u =>
    let vs := visitsTo (u.fn, u.node)
    match secondCaseStateAt u.fn u.node with
    | some st => vs.length == 4 && vs.zipIdx.all fun (v, i) => checksAt u v st i
    | none => false

/-- Remove the named offset and supply an out-of-bounds valuation. Both
readers now answer false. The obligation must fail even though they agree. -/
def missingOffset : Option (Bool × Bool × Bool × Bool) := do
  let u ← secondCaseIndices.head?
  let b ← secondCaseProg[u.fn]?
  let st ← secondCaseStateAt u.fn u.node
  let v ← (visitsTo (u.fn, u.node)).head?
  let x ← st.names.lookup "i"
  let a := v.arrival
  let missing := { a with place := fun r => if r == x then none else a.place r }
  let q ← u.questions.head?
  let o ← q.toObligation b u.node st
  guard (secondCaseDerives st o)
  let val : Valuation := fun _ => 4
  return (frameReads secondCaseStateSetting (missing.frameOf st) o.rootReads,
          o.decideIn secondCaseRelSetting (missing.frameOf st),
          queryAgreesAt secondCaseCells b u.node st missing val a.store v.frame.act u.questions,
          answersHold u b st missing v.frame.act val)

/-- At the second write, retaining the first offset preserves the truth
of both bounds but changes which element is selected. -/
def staleOffset : Option (Bool × Bool) := do
  let u ← secondCaseIndices.head?
  let b ← secondCaseProg[u.fn]?
  let st ← secondCaseStateAt u.fn u.node
  let v ← (visitsTo (u.fn, u.node))[1]?
  guard (v.hasValue st "i" iF 1)
  let val : Valuation := fun s => if s == u.offset then 0 else s.own
  return (answersHold u b st v.arrival v.frame.act val, operandsMatch u st v.arrival v.frame.act val)

#guard visitsAgree
#guard staleOffset == some (true, false)
#guard missingOffset == some (false, false, true, false)
-- Even at the start, the current store cannot replace a missing record.
#guard match readyOf (Machine.start secondCaseLowered) with
  | [(s, f)] => ((secondCaseReading (P := Pt)).readAt [] s f (Machine.start secondCaseLowered)).isNone
  | _ => false

/-! ## Controls -/

-- (1) Removing the requirement loses only the OP-4 write proof.
#guard match judgeRecord .source (linesBytes secondCaseUnboundLines) with
  | .derived tree _ => tree.same secondCaseUnboundTree
  | _ => false
#guard secondCaseUnboundDecision.others
#guard !secondCaseUnboundDecision.accepts
#guard secondCaseUnboundDecision.onlyUnprovedAt [(1, 3, true)]

-- (2) Negative answers lose both bounds. Keep ownership and REL-6 fixed.
def noAnswers : Nat → Nat → Query String → Bool := fun _ _ _ => false
def noAnswerDecision : SecondCaseJudgment := secondCaseChecks secondCaseTree noAnswers

#guard noAnswerDecision.others
#guard !noAnswerDecision.accepts
#guard noAnswerDecision.onlyUnprovedAt [(1, 3, true), (2, 3, false)]

-- (3) Passing the count 5, the call's requirement is not derived, and the
-- rows' run stops at `fill`'s subscript, its fifth offset past the end, as the
-- assignment reads the value its target holds.
#guard match callRejections (secondCaseSymOf secondCaseOverSource) secondCaseDerives with
  | [⟨site, .holds .requirement 0 (.rel (.cmp .le (.lit 64 false 5) (.lit 64 false 4))) none, .semantic⟩] =>
    site == "[1].0 call"
  | _ => false
/-- The machines of the run of the variant passing 5. -/
def overMachines : List (Machine SourcePt) :=
  FirstCaseProbe.picked secondCaseOverCode {} 2000 (Machine.start secondCaseOverCode)
#guard match overMachines.getLast? with
  | some m =>
    match readyOf m, stepStrand secondCaseOverCode {} m [] with
    | [([], f)], .stop (.stuck why) =>
      !noneStuck secondCaseOverCode ({} : Env).unordered m &&
      f.point == FirstCaseProbe.sp "fill" [0, 0, 1] &&
      m.store.get? (Place.binding f.act iF) == some (.owned (cU64 4)) &&
      why == "a read of a place that does not exist, holds no value or does not admit it"
    | _, _ => false
  | none => false

-- (4) A state with a fact the run does not meet, `fill`'s requirement read
-- as `count <= 3_u64`: STATE-1 fails at `fill`'s arrivals only.
/-- The program's symbolic code with `fill`'s requirement read as
`count <= 3_u64`. -/
def wrongSym : SrcCode secondCaseStateSetting :=
  let sp := secondCaseStateParams secondCaseSource
  srcCode secondCaseParams
    { sp with entry := fun f => (sp.entry f).map fun e =>
        if f.name == "fill" then
          { e with contract := { e.contract with requires := [.rel (.cmp .le (.name "count") (.lit 64 false 3))] } }
        else e }
    secondCaseSource
/-- STATE-1 decided at every arrival, under the wrong requirement. -/
def wrongProblems : List String := walkCovers wrongSym
def falseEntryProblem : String :=
  "fill at [0], phase 0: the fact entry requirement 0 (a function's entry) is not true"

-- Isolate the inconsistent entry fact from other possible coverage errors.
#guard wrongProblems.head? == some falseEntryProblem
#guard wrongProblems.all fun p => p.startsWith "fill at" &&
  FirstCaseStates.has p "the fact entry requirement 0 (a function's entry) is not true"

-- (5) With `fill` computing `base +wrap i + 1`, the lowered run sums 22 and
-- ends with status 1.
/-- The lowered transcription with the wrong sum. -/
def wrongSumLowered : Lowered := { secondCaseLowered with patch := secondCasePatches wrapAddOne }
#guard (checkRun wrongSumLowered 600 secondCaseCells).machine.ended == some [(.owned (exitStatusValue 1))]
#guard heldAt (FirstCaseProbe.picked wrongSumLowered {} 600 (Machine.start wrongSumLowered)) (0, 4) sumM ==
  some (.owned (.int 64 false 22))

-- (6) Omit only the written bound of the write. Ownership still agrees.
def writtenFill : Query String := .ltLen iSymF (via "values")
def missingFill : List (Nat × Query String) := secondCaseFacts.filter (· != (1, writtenFill))

#guard analysesAgree secondCasePr missingFill
#guard mismatches missingFill == [((1, 3), writtenFill)]

/-! ## A `match`'s edges: patterns, arm numbers, joins and header writes

Independent of how the edges are built, STATE-2 says an arm's edge carries the
arm's variant or integer and, for `else`, the exclusion of the arms before it;
GRAM-12 gives the arm forms and GRAM-14 the arm set. The program's own
`fill` requirement, `count <= 4_u64`, is the oracle for facts that reach it. -/

private def patText : ArmPattern → String
  | .variant v => "V" ++ v
  | .literal (.lit b s z) => s!"L{b}{s}{z}"
  | .literal _ => "L?"
  | .other => "else"

/-- The arms the edge into the point at `pos` of `main` makes: the arm's
index and every arm's pattern, in order. -/
private def armsInto (t : Tree) (pos : SPos) : Option (List (Nat × String)) :=
  match SymCode.into (secondCaseSymOf (readSource t)) { fn := "main", pos := pos } with
  | .step _ acts => some (acts.filterMap fun a =>
      match a with
      | .arm _ pats k _ => some (k, ",".intercalate (pats.map patText))
      | _ => none)
  | _ => none

private def armArm (arms : List String) (pos : SPos) : Option (List (Nat × String)) :=
  (matchIn arms).bind (armsInto · pos)

private def litArms := ["    0_u8 => {", "      set k = 1_u64;", "    }", "    255_u8 => {", "      set k = 2_u64;", "    }",
  "    'B'_u8 => {", "      set k = 3_u64;", "    }", "    -128_i8 => {", "      set k = 4_u64;", "    }",
  "    else => {", "      set m = 2_u64;", "    }"]
private def litPats := "L8false0,L8false255,L8false66,L8true-128,else"
#guard armArm litArms [3, 0, 0] == some [(0, litPats)]
#guard armArm litArms [3, 1, 0] == some [(1, litPats)]
#guard armArm litArms [3, 2, 0] == some [(2, litPats)]
#guard armArm litArms [3, 3, 0] == some [(3, litPats)]
#guard armArm litArms [3, 4, 0] == some [(4, litPats)]

private def variantArms := ["    None() => {", "      set k = 1_u64;", "    }", "    Some(..) => {", "      set m = 2_u64;", "    }"]
#guard armArm variantArms [3, 0, 0] == some [(0, "VNone,VSome")]
#guard armArm variantArms [3, 1, 0] == some [(1, "VNone,VSome")]
#guard (matchIn variantArms).any fun t => (flowOf t).isEmpty

-- An arm that binds a payload has its variant's pattern, so both arms have
-- their edge and the match's point is complete [STATE-2, OWN-13]. `m` is a
-- `u64` here, so these say nothing of the payload's read, which the probes of
-- `Runs.lean` over a declared enum decide.
private def bindingArms := ["    None() => {", "      set k = 1_u64;", "    }", "    Some(value: v) => {",
  "      set m = 2_u64;", "    }"]
#guard armArm bindingArms [3, 0, 0] == some [(0, "VNone,VSome")]
#guard armArm bindingArms [3, 1, 0] == some [(1, "VNone,VSome")]
#guard (matchIn bindingArms).any fun t => (flowOf t).isEmpty
-- An arm that names a constant gives no pattern, and one such arm among arms
-- that have patterns leaves the whole match without edges.
private def lateConstArms := ["    0_u64 => {", "      set k = 1_u64;", "    }", "    1_u64 => {", "    }",
  "    limit => {", "    }", "    else => {", "      set m = 2_u64;", "    }"]
#guard armArm lateConstArms [3, 0, 0] == some []
#guard (matchIn lateConstArms).any fun t => (flowOf t).contains matchPoint

-- The scrutinee is any expression, not a name.
private def matchOn (scrutinee : String) (arms : List String) : Option Tree :=
  replaceFill (["  let m = 0_u64;", "  let k = 0_u64;", "  match " ++ scrutinee ++ " {"] ++ arms ++ ["  }"])
#guard (matchOn "m +wrap 1_u64" supportedArms).any fun t => (flowOf t).isEmpty
#guard ((matchOn "m +wrap 1_u64" supportedArms).bind (armsInto · [3, 1, 0])) == some [(1, "L64false0,else")]

-- Three empty arms, numbered by their arms, each at its own point; each arm's
-- edge is needed for the match to be complete [STATE-1].
private def threeEmpty := ["    0_u64 => {", "    }", "    1_u64 => {", "    }", "    else => {", "    }"]
#guard (matchIn threeEmpty).any fun t => (flowOf t).isEmpty
#guard [0, 1, 2].all fun k => (matchIn threeEmpty).any fun t => flowOf t (some k) == [matchPoint]
#guard (matchIn threeEmpty).any fun t =>
  ((secondCaseSymOf (readSource t)).arrivals.filter fun (key, _) => key.1 == matchPoint).flatMap
    (fun (_, es) => es.map (·.choice)) == [some 0, some 1, some 2]
-- With bodies, each arm's edge is numbered by its arm.
#guard (matchIn supportedArms).any fun t =>
  ((secondCaseSymOf (readSource t)).arrivals.filter fun (key, _) => key.1 == matchPoint).flatMap
    (fun (_, es) => es.map (·.choice)) == [some 0, some 1]
#guard (matchIn supportedArms).any fun t => flowOf t (some 0) == [matchPoint]
private def threeSet := ["    0_u64 => {", "      set k = 1_u64;", "    }", "    1_u64 => {", "      set k = 2_u64;", "    }",
  "    else => {", "      set m = 2_u64;", "    }"]
#guard (matchIn threeSet).any fun t => (flowOf t).isEmpty
#guard [0, 1, 2].all fun k => (matchIn threeSet).any fun t => flowOf t (some k) == [matchPoint]

-- A match on a call that enters a function of the source tests the result at
-- the point after the call (phase 1), where each arm needs its edge.
private def callMatch (arms : List String) : Option Tree :=
  replaceFill (["  let m = 0_u64;", "  let k = 0_u64;", "  match total(values: &values) {"] ++ arms ++ ["  }"])
private def afterCall : SourcePt := { fn := "main", pos := [3], phase := 1 }
private def flowAfterCall (t : Tree) (drop : Option Nat := none) : List SourcePt :=
  let src := readSource t
  let c := secondCaseSymOf src
  let states := statesOf c secondCaseDerives
  let broken := { c with arrivals := c.arrivals.map fun (key, es) =>
    (key, if key.1 == afterCall then es.filter fun e => e.choice != drop else es) }
  incompleteFlow secondCaseParams src broken states
#guard (callMatch supportedArms).any fun t => (flowAfterCall t).isEmpty
#guard (callMatch threeSet).any fun t => (flowAfterCall t).isEmpty
#guard [0, 1, 2].all fun k => (callMatch threeSet).any fun t => flowAfterCall t (some k) == [afterCall]
#guard (callMatch constArms).any fun t => (flowAfterCall t).contains afterCall
#guard (callMatch bindingArms).any fun t => (flowAfterCall t).isEmpty
#guard (callMatch threeSet).any fun t =>
  ((secondCaseSymOf (readSource t)).arrivals.filter fun (key, _) => key.1 == afterCall).flatMap
    (fun (_, es) => es.map (·.choice)) == [some 0, some 1, some 2]

-- The facts the arms give reach the requirement of `fill` [STATE-2, REL-6].
/-- Whether the flow of the program is complete and how many requirements it
owes at its calls. -/
private def flowOwes (t : Tree) : Option Nat :=
  let c := secondCaseSymOf (readSource t)
  let d := secondCaseChecks t (secondCasePrIn (statesOf c secondCaseDerives))
  if d.unreadableContracts.isEmpty && d.incompleteFlow.isEmpty && d.missingCalls.isEmpty && d.unformedCalls.isEmpty then
    some (callRejections c secondCaseDerives).length
  else none

private def relayOwes (params : String) (body : List String) : Option Nat :=
  (countRelay params body).bind flowOwes

/-- Three arms on `flag`, each with a line that gives `n` a value or leaves,
and `fill` called with `n` after the match. -/
private def threeWay (x y z : String) : List String :=
  ["  let n = 9_u64;", "  match flag {", "    0_u64 => {", x, "    }", "    1_u64 => {", y, "    }",
   "    else => {", z, "    }", "  }", "  fill(values: &a, count: n, base: 3_u64);"]
private def setN (v : Nat) := s!"      set n = {v}_u64;"
private def leaves := "      return unit;"

-- The join of three inputs keeps what every one of them proves, and a bad
-- value in any one arm is refused (the arm order is not the input order).
#guard relayOwes "flag: u64" (threeWay (setN 3) (setN 4) (setN 2)) == some 0
#guard relayOwes "flag: u64" (threeWay (setN 5) (setN 4) (setN 2)) == some 1
#guard relayOwes "flag: u64" (threeWay (setN 3) (setN 5) (setN 2)) == some 1
#guard relayOwes "flag: u64" (threeWay (setN 3) (setN 4) (setN 5)) == some 1
-- An empty arm leaves `n` at 9.
#guard relayOwes "flag: u64" (threeWay "" (setN 4) (setN 2)) == some 1
#guard relayOwes "flag: u64" (threeWay (setN 3) "" (setN 2)) == some 1
#guard relayOwes "flag: u64" (threeWay (setN 3) (setN 4) "") == some 1
-- An arm that returns gives the join no input, wherever it is.
#guard relayOwes "flag: u64" (threeWay leaves (setN 4) (setN 2)) == some 0
#guard relayOwes "flag: u64" (threeWay (setN 3) leaves (setN 2)) == some 0
#guard relayOwes "flag: u64" (threeWay (setN 3) (setN 4) leaves) == some 0
#guard relayOwes "flag: u64" (threeWay leaves (setN 5) (setN 2)) == some 1
#guard relayOwes "flag: u64" (threeWay (setN 3) leaves (setN 5)) == some 1
-- Two arms return and the third does not.
#guard relayOwes "flag: u64" (threeWay leaves leaves (setN 4)) == some 0
#guard relayOwes "flag: u64" (threeWay leaves leaves "") == some 1

-- The edge into an arm holds its scrutinee's value: the arm that equals 4
-- meets `count <= 4_u64`, the arm that equals 5 does not, and an `else` arm
-- holds only what the arms before it exclude.
private def armFill (arms : List (String × Bool)) : List String :=
  ["  match flag {"] ++ arms.flatMap (fun (h, calls) =>
    ["    " ++ h ++ " => {"] ++ (if calls then ["      fill(values: &a, count: flag, base: 3_u64);"] else []) ++ ["    }"]) ++
    ["  }"]
#guard relayOwes "flag: u64" (armFill [("4_u64", true), ("else", false)]) == some 0
#guard relayOwes "flag: u64" (armFill [("5_u64", true), ("else", false)]) == some 1
#guard relayOwes "flag: u64" (armFill [("9_u64", false), ("3_u64", true), ("else", false)]) == some 0
#guard relayOwes "flag: u64" (armFill [("3_u64", false), ("9_u64", true), ("else", false)]) == some 1
#guard relayOwes "flag: u64" (armFill [("0_u64", false), ("1_u64", false), ("2_u64", true), ("else", false)]) == some 0
#guard relayOwes "flag: u64" (armFill [("5_u64", false), ("6_u64", false), ("2_u64", false), ("else", true)]) == some 1
#guard relayOwes "flag: u64" (armFill [("0_u64", false), ("else", true)]) == some 1
#guard relayOwes "flag: u64" (armFill [("9_u64", false), ("else", true)]) == some 1

-- A match on a call's result and matches in matches join the same way.
private def callWay (x y z : String) : List String :=
  ["  let n = 9_u64;", "  match total(values: &a) {", "    0_u64 => {", x, "    }", "    1_u64 => {", y, "    }",
   "    else => {", z, "    }", "  }", "  fill(values: &a, count: n, base: 3_u64);"]
#guard relayOwes "flag: u64" (callWay (setN 3) (setN 4) (setN 2)) == some 0
#guard relayOwes "flag: u64" (callWay (setN 3) (setN 4) (setN 5)) == some 1
#guard relayOwes "flag: u64" (callWay (setN 3) leaves (setN 2)) == some 0
#guard relayOwes "flag: u64" (callWay "" (setN 4) (setN 2)) == some 1
private def nestedWay (inner : Nat) : List String :=
  ["  let n = 9_u64;", "  match flag {", "    0_u64 => {", "      match g {", "        0_u64 => {", "          set n = 3_u64;",
   "        }", "        else => {", s!"          set n = {inner}_u64;", "        }", "      }", "    }",
   "    else => {", setN 2, "    }", "  }", "  fill(values: &a, count: n, base: 3_u64);"]
#guard relayOwes "flag: u64, g: u64" (nestedWay 4) == some 0
#guard relayOwes "flag: u64, g: u64" (nestedWay 5) == some 1
-- A conditional in an arm and an arm in a conditional.
private def mixedWay (inner : Nat) : List String :=
  ["  let n = 9_u64;", "  match flag {", "    0_u64 => {", "      if g <= 4_u64 {", "        set n = 3_u64;", "      } else {",
   s!"        set n = {inner}_u64;", "      }", "    }", "    else => {", "      if g <= 4_u64 {", "        match g {",
   "          0_u64 => {", "            set n = 1_u64;", "          }", "          else => {", "            set n = 2_u64;",
   "          }", "        }", "      } else {", "        set n = 4_u64;", "      }", "    }", "  }",
   "  fill(values: &a, count: n, base: 3_u64);"]
#guard relayOwes "flag: u64, g: u64" (mixedWay 4) == some 0
#guard relayOwes "flag: u64, g: u64" (mixedWay 5) == some 1

-- The match's own judgment is acceptance, not only the absence of a flow gap.
#guard (countRelay "flag: u64" (threeWay (setN 3) (setN 4) (setN 2))).any fun t => (checkTree t).accepts
#guard (countRelay "flag: u64" (threeWay (setN 3) (setN 4) (setN 5))).any fun t => !(checkTree t).accepts

-- What a loop header lists, for a match with `break`, `continue` and `return`
-- in its arms, with matches in matches, and with a field path in an arm.
private def inLoop (arms : List String) : List String := ["  loop {", "    match m {"] ++ arms ++ ["    }", "  }"]
private def arm0 (hs : List String) := ["      0_u64 => {"] ++ hs ++ ["      }"]
private def armElse (hs : List String) := ["      else => {"] ++ hs ++ ["      }"]
private def setK := "        set k = 1_u64;"
private def setM := "        set m = 2_u64;"
-- `break` leaves the loop on its arm; `continue` reaches the header.
#guard sameWrites (headerWritesAt (inLoop (arm0 ["        break;"] ++ armElse [setK])) [3]) [(kRoot, [])]
#guard sameWrites (headerWritesAt (inLoop (arm0 [setK, "        break;"] ++ armElse [setM])) [3]) [(mRoot, [])]
#guard sameWrites (headerWritesAt (inLoop (arm0 [setK, "        continue;"] ++ armElse [])) [3]) [(kRoot, [])]
#guard sameWrites (headerWritesAt (inLoop (arm0 [setK, "        continue;"] ++ armElse [setM])) [3])
  [(kRoot, []), (mRoot, [])]
-- Where both arms leave, nothing reaches the header.
#guard sameWrites (headerWritesAt (inLoop (arm0 [setK, "        break;"] ++ armElse [setM, "        break;"])) [3]) []
#guard sameWrites (headerWritesAt (inLoop (arm0 [setK, leaveMain] ++ armElse [setM, leaveMain])) [3]) []
-- A match in an arm: the inner arm that returns writes nothing, and the
-- statements before the inner match are on every path through it.
private def innerMatch (inner : List String) : List String :=
  arm0 (["        match k {", "          0_u64 => {"] ++ inner ++ ["          }", "          else => {",
    "            set k = 1_u64;", "          }", "        }"]) ++ armElse []
#guard sameWrites (headerWritesAt (inLoop (innerMatch ["            set m = 1_u64;", leaveMain])) [3]) [(kRoot, [])]
#guard sameWrites (headerWritesAt (inLoop (innerMatch ["            set m = 1_u64;"])) [3]) [(kRoot, []), (mRoot, [])]
-- An assignment through a field in an arm keeps its field step.
#guard sameWrites (headerWritesAt (inLoop (arm0 ["        set k.x = 1_u64;"] ++ armElse [])) [3]) [(kRoot, [.field "x"])]
-- A statement after the match is on the path from an arm that does not leave.
#guard sameWrites (headerWritesAt (["  loop {", "    match m {"] ++ arm0 [setK] ++ armElse [] ++
  ["    }", "    set m = 3_u64;", "  }"]) [3]) [(kRoot, []), (mRoot, [])]

-- The join after a match forks at the match: at the point after the call
-- (phase 1) where the scrutinee is a call that enters a function of the
-- source, at the match's own point otherwise [STATE-4].
private def forkAfterMatch (t : Tree) : Option (Nat × SPos) :=
  match SymCode.into (secondCaseSymOf (readSource t)) { fn := "main", pos := [4] } with
  | .join _ fork _ => some (fork.phase, fork.pos)
  | _ => none
#guard (callMatch supportedArms).bind forkAfterMatch == some (1, [3])
#guard (callMatch threeSet).bind forkAfterMatch == some (1, [3])
#guard (matchIn supportedArms).bind forkAfterMatch == some (0, [3])
#guard (matchIn threeSet).bind forkAfterMatch == some (0, [3])

end SecondCaseRuns
