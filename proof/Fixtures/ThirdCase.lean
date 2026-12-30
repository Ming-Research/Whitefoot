import Whitefoot.ViewsAgree
import Whitefoot.ThirdCaseStatements
import Fixtures.SuppliedCallStates

/-! Controls for the heap program's acceptance and execution. -/
namespace ThirdCaseTesting
open Kernel Kernel.HeapCase Kernel.Prelude

inductive Change where
  | original | longer | smaller | shorter | noHeader | noLocal | noRequirement | late | four | noRelease
  deriving BEq, Repr

def edit : Change → String × String
  | .longer => ("0_u64..4_u64", "0_u64..5_u64")
  | .smaller => ("capacity: 4_u64", "capacity: 3_u64")
  | .shorter => ("0_u64..4_u64", "0_u64..3_u64")
  | .noHeader => (",\n    invariant grown: built.inner.len == at", "")
  | .noLocal => ("  invariant complete: built.inner.len >= 4_u64;\n", "")
  | .noRequirement => (" contract {\n  requires run.inner.len >= 4_u64;\n}", "")
  | .late => ("  return exit_status(code: sum);", "  let late = built.inner[0_u64];\n  return exit_status(code: late);")
  | .four => ("value: 3_u8", "value: 4_u8")
  | _ => ("", "")

def source (v : Change) : Option Source := do
  if v == .original || v == .noRelease then return thirdCaseSource
  let (a, b) := edit v
  let [before, after] := (FirstCaseCorners.textOf thirdCaseLines).splitOn a | none
  FirstCaseCorners.sourceOf (before ++ b ++ after)

def callsFailed (c : SrcCode setting) : List String :=
  c.owedCalls.filterMap fun (q, acts, info) =>
    (callRejection derives (stateAt c derives q) acts info).map fun r =>
      match r.obligation with
      | .holds .requirement 0 .. => info.callee
      | _ => "other"

def faults (rs : List SiteRejection) : List (String × SPos × String) :=
  rs.map fun r => (r.point.fn, r.point.pos, match r.fault with
    | .obligation (.entails [] _) => "bound"
    | .obligation (.holds .localInvariant 0 ..) => "local"
    | _ => "other")

def check (v : Change) : IO Unit := do
  let some src := source v | throw (IO.userError "missing heap variant")
  let n : Int := if v == .four then 16 else 12
  let env := normal n
  let some l := link src env.inputs (v != .noRelease) | throw (IO.userError "heap link failed")
  let c := sym l
  let ms := FirstCaseCorners.picked l.code env 100 (Machine.start l.code)
  let some m := ms.getLast? | throw (IO.userError "empty execution")
  if v == .original then
    unless bundle.binds && canonical thirdCaseTree thirdCaseBytes && (giveFailures thirdCaseTree).isEmpty &&
        (sourceRejections l.prm src firstCaseTyping).isEmpty &&
        src.expand ["ExitStatus"] == ["std", "process", "ExitStatus"] &&
        src.expand ["exit_status"] == ["std", "process", "exit_status"] do
      throw (IO.userError "heap record, alias or context")
  let failed := callsFailed c
  let fs := faults (stateRejections (stateParams l) src c derives)
  let hs := headerChecks c (if v == .noHeader then 0 else 1)
  let ls := localChecks c
  let bs := (List.range 4).map (bound c)
  let ps := c.owedCalls.map fun (_, _, i) => i.callee
  let room := requirements c "place_back#1"
  let len := requirements c "total"
  let stopped := match stopsOf l.code env m with
    | [([], .stuck why)] => some why
    | _ => none
  let pts := (arrivals l ms.reverse).map (·.1)
  let expectedCalls := match v with
    | .longer | .smaller => ["place_back#1"]
    | .shorter => ["total"]
    | .noHeader => ["place_back#1", "total"]
    | _ => []
  let expectedFaults : List (String × SPos × String) := match v with
    | .shorter | .noHeader => [("main", [1], "local")]
    | .noRequirement => (List.range 4).map fun i => ("total", [i], "bound")
    | .late => [("main", [4], "bound")]
    | _ => []
  unless complete l c && ps == ["box_slots_new#0", "place_back#1", "total", exitFn.name] &&
      ps.all (fun name => (declared src name).isSome) && hs == [true] &&
      ls == (if v == .noLocal then [] else [v != .shorter && v != .noHeader]) &&
      bs == List.replicate 4 (v != .noRequirement) &&
      room == [!expectedCalls.contains "place_back#1"] &&
      len == [v != .noRequirement && !expectedCalls.contains "total"] &&
      failed == expectedCalls && fs == expectedFaults do
    throw (IO.userError s!"{repr v}: wrong obligations {failed} {fs} {hs} {ls} {bs} {room} {len}")
  let readFailure := "a read of a place that does not exist, holds no value or does not admit it"
  let stopOK := match v with
    | .longer | .smaller => (top m).any (·.point == .enter 1) &&
        stopped == some "window operation outside its domain"
    | .shorter => atPoint m "total" [3] && stopped == some readFailure
    | .late => atPoint m "main" [4] && stopped == some readFailure && frees m == [1]
    | .noRelease => atPoint m "total" [7] && allocations m == 1 && (frees m).isEmpty &&
        stopped == some "a return while a binding of the activation holds a value whose release does work"
    | _ => false
  if [.longer, .smaller, .shorter, .late, .noRelease].contains v then
    unless stopOK && m.ended.isNone && (replies m).isEmpty do
      throw (IO.userError s!"{repr v}: wrong stop {stopped} at {(top m).map (fun f => (LinkedPoints.pointOf f.point).phase)}")
  else
    let F : FactsSpec setting :=
      { src, sym := c, derives, hist := ValidityDigest.ofTrace, referent := referentBinding }
    let carries := SuppliedCallStates.linkedCarries ⟨src, l.prm, l.code⟩ F (ms.map LinkedPoints.machineOf)
    let some last := carries.getLast? | throw (IO.userError "missing fact monitor result")
    let problems := last.problems.filter (fun p => src.has p.point)
    unless problems.isEmpty do
      throw (IO.userError s!"{repr v}: source facts {problems.map (·.text)}")
    let movedAt := if v == .noLocal then [2] else [3]
    unless ownership ms movedAt && m.ended == some [(.owned (exitStatusValue n))] && !m.endedByHost &&
        replies m == [(exitFn.name, [.int 8 false n], 0, .owned (exitStatusValue n), [])] do
      throw (IO.userError s!"{repr v}: wrong ownership {ownership ms movedAt}, status or host call")
    unless pts.any (fun p => p.fn == "main" && p.pos == [0]) &&
        pts.contains (suppliedPt 0) && (pts.filter (· == suppliedPt 1)).length == 4 &&
        pts.any (fun p => p.fn == "total" && p.pos == [7]) &&
        pts.any (fun p => p.fn == "main" && p.pos == [movedAt.headD 0 + 1]) &&
        pts.all (fun p => !src.has p || (stateAt c derives (SPt.of p)).isSome) do
      throw (IO.userError s!"{repr v}: missing arrival or state {pts.map (fun p => (p.fn, p.pos, p.phase))}")

local instance : DecidableEq Ty := Ty.decEq
local instance : TypeSys Ty := L3.typeSys inv (fun _ _ _ => [])

/-- Block the call, the return's host effect or its ending effect. -/
def blockedAt (order ends : List StrandId) (doneCount : Nat) : Bool := Id.run do
  let env := { normal 12 with inputs := { (normal 12).inputs with hostOrder := order, firstEnd := ends } }
  let some l := link thirdCaseSource env.inputs | return false
  let some m := (FirstCaseCorners.picked l.code env 100 (Machine.start l.code)).getLast? | return false
  let .next _ effects := stepStrand l.code env m [] | return false
  return m.ended.isNone && !m.exhausted env && m.hostDone == doneCount &&
    (replies m).length == doneCount && m.ends == 0 && !stepInTurn env m [] effects && orderBlocked env m l.code

#guard blockedAt [[1]] [] 0
#guard blockedAt [[], [1]] [] 1
#guard blockedAt [] [[1]] 1

#guard writesFromRows (bodies false)

#guard (mainView.nodes[3]?).any fun n => match n with
  | .call site 0 => site.callee == "place_back#1"
  | _ => false

#guard (spec? "place_back#1").any fun app =>
  ((bodies false)[3]?).any fun b => overlap.sameRow app.fn.boundary.row b.row

#eval show IO Unit from do
  let some prog := HeapCase.functions | throw (IO.userError "missing chapter 9 view")
  let some (0, .owned inner) := input.field (.owned box) "inner" | throw (IO.userError "missing inner")
  let some (.owned elem) := input.element (.owned slots) | throw (IO.userError "missing element")
  unless decide (inner = slots) && decide (elem = HeapCase.u8) &&
      input.measurePath (.owned slots) "len" == some [Layout.len] &&
      input.measurePath (.owned slots) "cap" == some [Layout.cap] &&
      input.rowWrites "place_back#1" == [("window", { path := [], selection := .measure "len" }),
        ("window", { path := [], selection := .window "next" })] do
    throw (IO.userError "heap layout or selected writes")
  for f in prog do
    unless (fnCheck prog (fun _ => overlap) f).isNone do
      throw (IO.userError s!"chapter 9 refused {f.name}")
  let .accept := verdict 64 (fun xs => xs.head?.map (·.2)) | throw (IO.userError "heap module check")
  unless accepted cells answers (bodies false) &&
      (checkOwnership cells answers (bodies true)).map (fun r => (r.rule, r.node)) == [("OWN-17", 9)] do
    throw (IO.userError s!"ownership: {repr (checkOwnership cells answers (bodies false))} {repr (checkOwnership cells answers (bodies true))}")
  let mut failed := false
  for v in [Change.original, .longer, .smaller, .shorter, .noHeader, .noLocal, .noRequirement, .late, .four, .noRelease] do
    try check v catch err =>
      IO.println err.toString
      failed := true
  if failed then throw (IO.userError "heap control failed")

end ThirdCaseTesting
