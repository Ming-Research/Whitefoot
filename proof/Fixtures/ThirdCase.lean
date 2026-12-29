import Whitefoot.ThirdCaseBodies
import Fixtures.FirstCaseCorners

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
  let q := (top m).map fun f => LinkedPoints.pointOf f.point
  if v == .original then
    for x in ms do
      let some f := top x | continue
      let pt := LinkedPoints.pointOf f.point
      let roots := x.store.roots.filterMap fun (r, h) => match r, h with
        | .binding _ b, .owned w => if w.allocations != 0 then some b else none
        | _, _ => none
      IO.println s!"owner {pt.fn} {pt.pos} {pt.phase} {roots} {frees x}"
  IO.println s!"heap {repr v}: {complete l c} {ps} {failed} {fs} {hs} {ls} {bs} {room} {len} {ownership ms} {frees m} {stopped} {q.map (·.fn)} {q.map (·.pos)} {pts.length}"
  unless complete l c && ps.length == 4 && hs == [true] && ls == [true] &&
      bs.all id && room == [true] && len == [true] && failed.isEmpty && fs.isEmpty &&
      ownership ms && m.ended == some (.owned (exitStatusValue 12)) &&
      replies m == [(exitFn.name, [.int 8 false 12], 0, .owned (exitStatusValue 12), [])] do
    throw (IO.userError s!"heap positive control failed for {repr v}")

local instance : DecidableEq Ty := Ty.decEq

local instance : TypeSys Ty := L3.typeSys inv (fun _ _ _ => [])

#eval show IO Unit from do
  let some prog := HeapCase.functions | throw (IO.userError "missing chapter 9 view")
  for f in prog do
    IO.println s!"call view {f.name} {(fnCheck prog (fun _ => overlap) f).isNone}"
  for late in [false, true] do
    IO.println s!"own view {late} {accepted cells answers (bodies late)} {repr (checkOwnership cells answers (bodies late))}"
  let mut failed := false
  for v in [Change.original, .longer, .smaller, .shorter, .noHeader, .noLocal, .noRequirement, .late, .four, .noRelease] do
    try check v catch err =>
      IO.println err.toString
      failed := true
  if failed then throw (IO.userError "heap control failed")

end ThirdCaseTesting
