import Fixtures.ArgumentStops
import Fixtures.InPlaceEnds

/-!
# Stopped return and propagation calls (#2124)

These are machine probes. The bad index deliberately fails its bound.
The external target is a synthetic instance, as in ArgumentStops.
Borrowing the last element by address keeps the subscript on the second
row even when the middle argument must be held before that row.
-/

namespace ReturnArgumentStops

open Kernel Fixture DeclaredPlaces

private def prm : RowParams :=
  let base := InPlaceResults.params
  let external : CallTarget := {
    name := "outside", copy := true, kind := .host "outside" [] false
    params := [("a", .ref), ("b", .owned), ("c", .ref)] }
  { base with
    callee := fun src path => if path == ["outside"] then .external "outside" else base.callee src path
    target := fun _ _ => some external }

private def text (expr : String) (many propagate : Bool) : String :=
  let result := if many then "(x: u64, y: u64)" else if propagate then "r: Sum" else "r: u64"
  let body := if propagate then "let v = propagate " ++ expr ++ ";\n  return Ok(value: v);"
    else "return " ++ expr ++ (if many then ", later();" else ";")
  program (pairDecl ++ sumDecl ++
    "fn later() -> y: u64 pure {\n  return 7_u64;\n}\n\n" ++
    "fn pick(a: &u64, b: u64, c: &u64) -> x: u64 reads(a), reads(c) {\n  return b;\n}\n\n" ++
    "fn attempt(a: &u64, b: u64, c: &u64) -> x: Sum reads(a), reads(c) {\n  return Ok(value: b);\n}\n\n" ++
    "fn probe() -> " ++ result ++ " pure {\n  let n = 4_u64;\n" ++
    "  let xs = array_filled::<u64, 4>(value: n);\n  let part = &xs[1_u64..3_u64];\n" ++
    "  let p = make_pair(first: 2_u64);\n  " ++ body ++ "\n}\n\n")
    [if many then "  let (x, y) = probe();" else "  let x = probe();"]

private def past := RowActsInstances.Subscripts.past

private def check (name : String) (moved many : Bool) : Option Bool := do
  let op := name == "wrapped"
  let expr := if op then "wrapped(a: n, b: part^[3_u64])" else
    name ++ "(a: &n, b: " ++ (if moved then "move p.left" else "n") ++ ", c: &part^[3_u64])"
  let tree ← treeOf (text expr many (name == "attempt"))
  let src := readSource tree
  let code : SourceCode := { source := src, params := prm }
  let ms := machines code
  let frames := ms.flatMap fun m => (readyOf m).map fun (s, f) => (m, s, f)
  guard (!frames.any fun (_, _, f) => f.point.fn == "later" ||
    (f.point.fn == "probe" && f.point.pos == [4] && f.point.phase == 22))
  let (m, s, f) ← frames.find? fun (_, _, f) => f.point.fn == "probe" && f.point.pos == [4] &&
    f.point.phase == (if moved then afterPartMove else 0)
  let strand ← m.strand? s
  guard (pointGroup prm (InPlaceResults.reading tree) src f.point == .returning)
  let .stuck why := execRow strand.reach (Code.rowAt code f.point f.act) m.store [] | none
  guard (why == past && (m.store.get? (listSlot f.act 0)).isNone)
  let fn ← src.fn? "probe"
  let (stmt, scope, fuel) ← statementRead prm src fn f.point
  let [e] := rowExprs stmt | none
  let [call] := e.kids | none
  let args := (callArgs call.kids).map (·.2)
  guard (args.length == (if op then 2 else 3))
  if name == "outside" then
    let (target, actual) ← instanceOf? prm src "probe" none e
    guard (target.params.length == actual.length && actual.length == 3)
  let walk := withAtoms (Q := SourcePt) prm src f.readAct scope fuel
  let done : List Held → Row SourcePt := fun
    | [h] => .finish (.endExecution "" [] h)
    | [h, .owned v] => .finish (.endExecution "" [v] h)
    | _ => .outside "unexpected prefix"
  let .ok mid events (.endExecution _ values first _) := execRow strand.reach
    (walk args.dropLast done) m.store [] | none
  if !op then
    let .ref p _ := first | none
    let [.int 64 false n] := values | none
    guard (p == Place.binding f.readAct (← scope.lookup "n") && mid.borrowedThere p &&
      n == (if moved then 2 else 4))
  let last ← args.getLast?
  let .stuck suffix := execRow strand.reach (walk [last] fun _ => .outside "late") mid events | none
  let .stuck full := execRow strand.reach (walk args fun _ => .finish (.ret [])) m.store [] | none
  let .stuck short := execRow strand.reach (walk args.dropLast fun _ => .outside "late") m.store [] | none
  return suffix == why && full == why && short == "late"

#guard check "pick" false false == some true
#guard check "pick" true false == some true
#guard check "attempt" false false == some true
#guard check "attempt" true false == some true
#guard check "pick" false true == some true
#guard check "outside" false true == some true
#guard check "wrapped" false true == some true

/-- An isolated call walk with a second subscript and a later move.
The cut ends where the first offset is given. Taking even the second
offset would require q, which is already invalid in this input. -/
private def exactCut : Option (Bool × Bool × Bool × Bool) := do
  let (src, rd, s, q) ← UnreachedReads.reading true "return f(a: c, b: p^[i][q^], d: move c);"
  let (st, a, v) ← UnreachedReads.third 5 true q
  let call ← s.stmt.own.find? (·.prod == "call")
  let [first, second, last] := (callArgs call.kids).map (·.2) | none
  let (head, _) ← atomActs rd "first" 60 first
  let (tail, _) ← atomActs rd "second" 60 second
  let (later, _) ← atomActs rd "last" 60 last
  let some (.write _ _ .consumed _) := later.getLast? | none
  let .stuck why := execRow {} (withAtoms (Q := SourcePt) Fixture.params src ArrayLayoutProbe.act rd.names 60
    [first, second, last] fun _ => .outside "finished") a.store [] | none
  guard (why == past)
  let site ← tail.getLast?
  let path ← site.place?
  let before := head ++ tail.dropLast
  let cut := evaluating (path.namesTo 1) before
  let (_, w) ← StatementInstances.takeActs v st cut a v
  let reached := st.applyAll cut
  let wrong ← head.getLast?
  let check := fun acts => OperationSites.lastGives acts site &&
    (StatementInstances.takeActs v st acts a v).isSome
  return (check cut && RowActsInstances.pastRun reached w site,
    RowActsInstances.pastRun reached w wrong, check before, check (cut ++ later))

#guard exactCut == some (true, false, false, false)

/-- Synthetic expression walk, independent of the function's declared
arity. The first move has happened when the second item stops. The
third item must still be present. -/
private def ordinaryCut : Option (Bool × Bool × Bool × Bool) := do
  let (src, rd, s, q) ← UnreachedReads.reading true "return move c, p^[i][q^], move b;"
  let (st, a, v) ← UnreachedReads.third 5 true q
  let [x, y, z] := rowExprs s.stmt | none
  let [first] := x.kids | none
  let [second] := y.kids | none
  let [third] := z.kids | none
  let (head, _) ← atomActs rd "first" 60 first
  let (tail, _) ← atomActs rd "second" 60 second
  let (last, _) ← atomActs rd "third" 60 third
  let some (.write _ _ .consumed _) := head.getLast? | none
  let some (.write _ _ .consumed _) := last.getLast? | none
  let act := ArrayLayoutProbe.act
  let walk := withExprs (Q := SourcePt) Fixture.params src act rd.names 60
  let .ok mid events (.ret [_]) := execRow {} (walk [x] fun
    | [.owned w] => .finish (.ret [w])
    | _ => .outside "wrong first item") a.store [] | none
  let c := Place.binding act (← rd.names.lookup "c")
  let b := Place.binding act (← rd.names.lookup "b")
  guard ((mid.get? c).isNone && (mid.get? b).isSome)
  let done : List Held → Row SourcePt := fun _ => .outside "completed"
  let .stuck full := execRow {} (walk [x, y, z] done) a.store [] | none
  let .stuck suffix := execRow {} (walk [y] done) mid events | none
  guard (full == past && suffix == full)
  let site ← tail.getLast?
  let path ← site.place?
  let before := head ++ tail.dropLast
  let cut := evaluating (path.namesTo 1) before
  let check := fun acts => OperationSites.lastGives acts site &&
    ((StatementInstances.takeActs v st acts a v).any fun (atCut, w) =>
      (atCut.store.get? c).isNone && (atCut.store.get? b).isSome &&
      RowActsInstances.pastRun (st.applyAll acts) w site)
  return (check cut, check (cut.drop head.length), check before, check (cut ++ last))

#guard ordinaryCut == some (true, false, false, false)

end ReturnArgumentStops
