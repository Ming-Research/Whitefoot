import Fixtures.FirstCaseCorners
import Whitefoot.Summaries

/-! WAIT-3 releases a whole-statement start's result in the child before
the starter joins it. A bound result instead reaches the starter's binding. -/

namespace SpawnResultRelease

open Kernel FirstCaseCorners

private def handleFn : List String := [
  "fn new_handle() -> result: Shared<u8> pure waits {",
  "  let handle = shared_new::<u8>(value: 5_u8);",
  "  return move handle;",
  "}",
  ""]

private def program (callee : List String) (start : String) : String := textOf (callee ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  " ++ start,
  "  return std::process::exit_status(code: 0_u8);",
  "}"])

private def relevant (o : Option (Outcome SourcePt)) : List (StrandId × EvKind) :=
  (traceOf o).filterMap fun e =>
    match e.kind with
    | .create _ | .handleEnd _ | .endOfLife _ _ | .join _ => some (e.strand, e.kind)
    | _ => none

private def check (name text : String) (resultType : Ty) (params : Params)
    (expected : List (StrandId × EvKind)) : List String :=
  let drops := decideDrop (Inventory.of []) [] resultType
  let typing : SourceTyping := { viewTyping with resultDrops := fun _ => drops }
  let o := runText text params
  let events := relevant o
  problem (rulesOf text typing == some []) s!"{name}: expected the source to pass the views" ++
    problem (endsWith o 0) s!"{name}: {shown o}" ++
    problem (events == expected) s!"{name}: expected the ordered lifecycle and join events"

#eval expectNone "WAIT-3 result release" <|
  let obj : ObjId := ([0], 0)
  let primitive : Ty := .int 8 false
  let shared := Ty.prelude "Shared" [primitive]
  check "discarded Shared" (program handleFn "spawn new_handle();") shared (releasing [])
    [([0], .create obj), ([0], .handleEnd obj), ([0], .endOfLife obj false), ([], .join [0])] ++
  check "bound Shared" (program handleFn "let received = spawn new_handle();") shared
    (releasing [("main", binderName "received" [0])])
    [([0], .create obj), ([], .join [0]), ([], .handleEnd obj), ([], .endOfLife obj false)] ++
  check "discarded u8" (program giveBackLines "spawn give_back(x: 5_u8);") primitive (releasing [])
    [([], .join [0])]

end SpawnResultRelease
