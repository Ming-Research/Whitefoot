import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.OwnProofs.PassedValid
import Whitefoot.ReadyArrivals
import Fixtures.StateJudgments
import Fixtures.CallForms

/-!
# The state chapter at a self-tail call (#2202)

FN-10 keeps every ordinary call and return judgment at a call marked
`musttail`: the callee's requirements at the call [REL-6] and the function's
own postconditions at the return [REL-3]. Each program is judged twice, as
written and with the mark taken away, where the call is an ordinary one in
the same place.
-/

namespace SelfTailStates

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe FirstCaseCorners

/-- What part L8's acceptance finds: calls the code lacks, points it does not
go on from, calls and steps that are not formed, requirements not derived, and
postconditions not derived. -/
structure Found where
  missing : Nat := 0
  stops : Nat := 0
  unformed : Nat := 0
  steps : Nat := 0
  requirements : Nat := 0
  exits : Nat := 0
  others : Nat := 0
  deriving DecidableEq, Repr

def found (text : String) (prm : RowParams := paramsFor []) : Option Found := do
  let tree ← DeclaredPlaces.treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let c := Kernel.srcCode prm sp src
  let states := statesOf c srcDerives
  let exits := (exitRejections sp src c srcDerives).length
  return { missing := (missingCalls prm sp src c).length
           stops := (incompleteFlow prm src c states).length
           unformed := (unformedCalls c states).length
           steps := (unformedSteps c srcDerives states).length
           requirements := (callRejections c srcDerives).length
           exits
           others := (stateRejections sp src c srcDerives).length - exits }

/-- A function that calls itself last, `marked` or not. -/
def walk (marked : Bool) (clause next : String) : String :=
  fnProgram "walk(n: u64) -> r: u64 pure" [clause]
    ["if n == 0_u64 {", "  return 0_u64;", "}", "let next = n - 1_u64;",
     s!"return {if marked then "musttail " else ""}walk(n: {next});"]

def differs (what text : String) (expected : Found) (prm : RowParams := paramsFor []) : List String :=
  let got := found text prm
  problem (got == some expected) s!"{what}: {reprStr got}"

/-- The clause, the argument passed and what the ordinary call is found to be. -/
def programs : List (String × String × String × Found) :=
  [("the requirement met", "requires n <= 10_u64", "next", {}),
   ("the requirement not met", "requires n <= 10_u64", "11_u64", { requirements := 1 }),
   ("the postcondition kept", "ensures r <= n", "next", {}),
   ("the postcondition not kept", "ensures r == n", "next", { exits := 1 })]

#eval expectNone "an ordinary call in the place of a self-tail call" <|
  programs.flatMap fun (what, clause, next, expected) => differs what (walk false clause next) expected

#eval expectNone "a self-tail call" <|
  programs.flatMap fun (what, clause, next, expected) => differs what (walk true clause next) expected

/-- How many edges at the return of `walk` hold a call and end the function at
once, which only a transfer to the function's own entry does. -/
private def terminalEdges (text : String) : Option Nat := do
  let tree ← DeclaredPlaces.treeOf text
  let src := readSource tree
  let f ← src.fn? "walk"
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let edges := [0, 1, 2].flatMap fun i => [0, afterPartMove, 16].flatMap fun phase =>
    symEdgesOf (paramsFor []) sp src f { fn := "walk", pos := [i], phase }
  return (edges.filter fun e => e.exit.isSome && e.call.isSome).length

private def walkInto (callee mark : String) : String := DeclaredPlaces.program (textOf
  ["fn other(n: u64) -> r: u64 pure {", "  return n;", "}", "",
   "fn walk(n: u64) -> r: u64 pure {", "  if n == 0_u64 {", "    return 0_u64;", "  }", "  let next = n - 1_u64;",
   s!"  return {mark}{callee}(n: next);", "}", ""]) []

#guard terminalEdges (walkInto "walk" "musttail ") == some 1
#guard terminalEdges (walkInto "walk" "") == some 0
#guard terminalEdges (walkInto "other" "musttail ") == some 0
#guard terminalEdges (walkInto "other" "") == some 0

/-! ## A returned referent [CALL-6, MSR-3, STATE-3] -/

private def fillDecl (marked : Bool) : String := textOf
  ["fn fill(n: u64, p: &u8) -> r: u8 writes(p) contract {", "  ensures p^ == 7_u8;", "} {",
   "  if n == 0_u64 {", "    set p^ = 7_u8;", "    return 0_u8;", "  }",
   s!"  return {if marked then "musttail " else ""}fill(n: 0_u64, p: p);", "}", ""]

private def fill (marked : Bool) : String := DeclaredPlaces.program (fillDecl marked) []

#eval expectNone "fill changes the caller's 3 to 7" <|
  CallForms.checkEnd (fillDecl true ++ textOf (CallForms.mainOf
    ["  let x = 3_u8;", "  let r = fill(n: 1_u64, p: &x);", CallForms.exits "x"])) [] 7

#eval expectNone "the returned content of p" <|
  differs "ordinary fill" (fill false) {} ++ differs "marked fill" (fill true) {}

/-- Check the substituted write independently of formation, which needs
no arrival record at all for a call with an empty write list. Remove only
the terminal record and check that formation then identifies this call. -/
private def terminalWrite : Bool := Id.run do
  let some tree := DeclaredPlaces.treeOf (fill true) | return false
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let c := Kernel.srcCode (paramsFor []) sp src
  let states := statesOf c srcDerives
  let [(p, before, info)] := c.continuations.filter (fun e => e.2.2.callee == "fill") | return false
  let some st := states.lookup p | return false
  let here := st.applyAll before
  let [(ref, _)] := callWrites (sourceStateSettingOf d) info here.canon | return false
  let atCall := fun (x : ExitPoint (sourceStateSettingOf d)) => SPt.of x.arrive.src == p
  let [x] := c.exits.filter atCall | return false
  -- The same obligation must fail when only the selected referent
  -- is put back at its pre-call version. Keep the call facts and result.
  let [target] := here.targetsOf here.nodes.length ref | return false
  let some old := here.rootVer target.root | return false
  let some finalState := states.lookup x.point | return false
  let some sig := (src.fn? x.point.fn).bind sp.entry | return false
  let stale := finalState.setRoot target.root old
  let result := finalState.canon x.value
  let clauses := owedAtExit sig.contract x.info false (fun _ => none)
  let readsWritten := clauses.any fun o =>
    match o with
    | .holds .postcondition 0 _ none =>
      srcDerives (exitState sig finalState result o) o &&
        !srcDerives (exitState sig stale result o) o
    | _ => false
  let strip := fun (e : ExitPoint (sourceStateSettingOf d)) =>
    if atCall e then { e with arrive := { e.arrive with writes := [] } } else e
  let stripped := { c with exits := c.exits.map strip }
  return readsWritten && finalState.isVer (State.writtenVersion (info.writeName 0) 0) &&
    finalState.rootVer target.root != some old && x.arrive.result == some info.result &&
    x.arrive.writes.any (fun (v, r) => v == info.writeName 0 && here.canon r == ref) &&
    (unformedCalls c states).isEmpty && unformedCalls stripped states == [(p, "fill")]

#guard terminalWrite

/-- A whole-statement start delays the argument walk. The join has
no call, and the terminal edge evaluates the arguments once, including
any part held across the join [FN-10, WAIT-3, STOR-3]. A row that moves a
part releases what remains of the root it moves from. -/
private def joinedTransfer (part : Bool) : List String := Id.run do
  let text := CallForms.afterStart part
  let some tree := DeclaredPlaces.treeOf text | return ["joined transfer did not parse"]
  let src := readSource tree
  let some f := src.fn? "go" | return ["missing go"]
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := { paramsFor [] with remaining := fun _ act ended => some (ended.map fun r => (Place.binding act r, fun _ => [])) }
  let pos := [if part then 4 else 3]
  let atPhase := fun phase => symEdgesOf prm sp src f { fn := "go", pos, phase }
  let [join] := atPhase (if part then afterPartMove else 0) | return ["missing join"]
  let [last] := atPhase 16 | return ["missing transfer after join"]
  let some call := last.call | return ["missing argument walk"]
  let c := Kernel.srcCode prm sp src
  let [p] := (c.continuations.filter (fun e => e.1.fn == "go" && e.2.2.callee == "go")).map (·.1)
    | return ["expected one call to go in go"]
  return problem (join.call.isNone && join.exit.isNone && join.acts.isEmpty && join.dst.phase == 16 &&
      last.exit.isSome && !last.acts.isEmpty && call.after.length == (if part then 1 else 0) &&
      p.pos == pos && p.phase == 16) "incorrect join, call, or release of a held argument" ++
    differs "joined transfer" text {} prm

#eval expectNone "the transfer after a whole-statement start" (joinedTransfer false ++ joinedTransfer true)

/-! ## Which reference the waiting caller passed [FN-10, MSR-3]

The return clause reads through `a`. The first activation's `a` selects
`x`, the last one's selects `y`. Neither the last binding of that name
nor the validity of the first binding identifies a live copy of the
caller's argument at the return.
-/

private def turn (lastArg : String) : String := textOf (
  ["fn turn(n: u64, a: &u8, b: &u8) -> r: u8 reads(a), reads(b) contract {",
   "  ensures a^ <= 255_u8;", "} {", "  if n == 0_u64 {", "    return a^;", "  }",
   "  let next = n - 1_u64;", s!"  return musttail turn(n: next, a: b, b: {lastArg});", "}", ""] ++
  CallForms.mainOf ["  let x = 3_u8;", "  let y = 7_u8;", "  let r = turn(n: 1_u64, a: &x, b: &y);",
    CallForms.exits "r"])

#eval expectNone "return through the exchanged reference" (CallForms.checkEnd (turn "a") [] 7)

private def exchangeTrace (omitFirst : Bool) : Bool := Id.run do
  let some l := CallForms.link (turn (if omitFirst then "b" else "a")) | return false
  let ms := picked l.code (CallForms.answering []) 100 (Machine.start l.code)
  let x := Place.binding ([], 0) (binderName "x" [0])
  let y := Place.binding ([], 0) (binderName "y" [1])
  let old := Root.binding ([], 1) (entryName "a")
  let new := Root.binding ([], 2) (entryName "a")
  let other := Root.binding ([], 2) (entryName "b")
  let selects := fun (m : Machine (Kernel.Prelude.CallPoint SourcePt)) (r : Root) (p : Place) =>
    m.store.root? r == some (.ref p) && (lastBind m.trace r).any (fun b => b.2.1 == [p]) &&
      refValid m.trace r
  let some first := ms.find? (fun m => selects m old x) | return false
  let some (index, targets, support) := lastBind first.trace old | return false
  let pending := ms.any fun n => (n.strand? []).any fun t =>
    match t.pending with
    | [.drop a] => a == ([], 1) && selects n old x && selects n new y
    | _ => false
  return pending && ms.any fun m =>
    match m.strand? [] with
    | some st =>
      match st.frames with
      | [f, caller] =>
        f.act == ([], 2) && caller.act == ([], 0) && st.pending.isEmpty &&
          selects m new y && selects m other (if omitFirst then y else x) &&
          refValid (ClauseReads.contractHistory ([], 1) f.act first.trace m.trace) old &&
          refValid (ClauseReads.contractHistory f.act f.act first.trace m.trace) new &&
          !refValid first.trace new &&
          !refValid m.trace old && (m.store.root? old).isNone &&
          lastBind m.trace old == some (index, targets, support) &&
          targets == [x] && targets != [y] &&
          (m.trace.toList.drop first.trace.size).all (CallWrites.selectionSurvives old targets support) &&
          m.store.get? x == some (.owned (CallForms.codeV 3)) &&
          m.store.get? y == some (.owned (CallForms.codeV 7)) &&
          match execRow st.reach (Code.rowAt l.code f.point f.act) m.store [] with
          | .ok _ _ (.ret [v]) => v == CallForms.codeV 7
          | _ => false
      | _ => false
    | none => false

#guard exchangeTrace false
#guard exchangeTrace true

/-! ## Transfers above a waiting frame and on another strand [FN-10, WAIT-3] -/

private def chain (child : Bool) (n : Nat) : String := textOf (
  ["fn down(n: u64) -> r: u8 pure waits {", "  if n == 0_u64 {", "    return 7_u8;", "  }",
   "  let next = n - 1_u64;", "  return musttail down(n: next);", "}", "",
   "fn outer(n: u64) -> r: u8 pure waits {",
   s!"  let r = {if child then "spawn " else ""}down(n: n);", "  return r;", "}", ""] ++
  CallForms.mainOf [s!"  let r = outer(n: {n}_u64);", CallForms.exits "r"] " waits")

/-- Count only actual steps of the transferring strand. A ready row may be
seen more than once while a different strand runs. Check the replacement
before the pending drop, including the inherited destinations. -/
private def chainProblems (child : Bool) (n : Nat) : List String := Id.run do
  let text := chain child n
  let some l := CallForms.link text | return ["could not link the chain"]
  let env := CallForms.answering []
  let ms := picked l.code env 100 (Machine.start l.code)
  let mut transfers := 0
  for (m, next) in ms.zip ms.tail do
    for st in m.strands do
      unless st.pending.isEmpty do continue
      let .run := st.mode | continue
      let f :: rest := st.frames | continue
      let .ok _ _ (.tail _ _ _) := execRow st.reach (Code.rowAt l.code f.point f.act) m.store [] | continue
      let some after := next.strand? st.id | continue
      if st.steps == after.steps then continue
      let g :: below := after.frames | return ["replacement lost the stack"]
      let [.drop old] := after.pending | return ["missing live-stack drop"]
      unless !(readyOf next).any (fun a => a.2.act == g.act) && old == f.act && g.act != old && f.dests == g.dests &&
          below.map (·.act) == rest.map (·.act) &&
          (if child then !st.id.isEmpty && rest.isEmpty && (m.strand? []).isSome
           else st.id.isEmpty && rest.length == 2 && !f.dests.isEmpty) do
        return ["incorrect replacement"]
      transfers := transfers + 1
  return problem (transfers == n) s!"expected {n} transfers, saw {transfers}" ++ CallForms.checkEnd text [] 7

#eval expectNone "direct return" (chainProblems false 0)
#eval expectNone "nested transfers" (chainProblems false 2)
#eval expectNone "transfers on a started strand" (chainProblems true 2)

end SelfTailStates
