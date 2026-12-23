import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners

/-! Probe: the forms the state model has no step for. Not to be merged. -/

namespace DeclaredPlaces.ProbeGaps

open Kernel Fixture

private def ends (text : String) : String :=
  match treeOf text with
  | some tree => FirstCaseCorners.shown (some (Kernel.run (codeOf (readSource tree)) {} 900))
  | none => "not parsed"

private def pair := "  let p = Pair(left: 1_u64, right: 2_u64);"
private def pairQ := "  let q = Pair(left: 5_u64, right: 6_u64);"
private def array := "  let v = array_filled::<u64, 3>(value: 1_u64);"
private def sumOf (body : List String) := "fn part_sum(part: &[u64]) -> made: u64 reads(part) {\n" ++
  String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"
private def bump := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n"

private def halves := "fn halves(n: u64) -> (a: u64, b: u64) pure {\n  return n, 4_u64;\n}\n\n"
private def checked := sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n  if n == 0_u64 {\n    return Err(error: Overflow());\n  }\n" ++
  "  return Ok(value: n);\n}\n\nfn attempt(n: u64) -> made: Sum pure {\n  let v = propagate checked(n: n);\n  return Ok(value: v);\n}\n\n"
private def named := "const low: u64 = 3_u64;\n\nconst high: u64 = 7_u64;\n\n"
private def startDecl := "fn renew(n: u64) -> made: u64 pure waits {\n  return n;\n}\n\n"
private def mainWaits (t : String) : String := t.replace "ExitStatus pure {" "ExitStatus pure waits {"
private def armsOf (k first : String) := [s!"  let k = {k};", "  let e = 0_u64;", "  match k {", s!"    {first} => \{", "      set e = 1_u64;", "    }",
  "    high => {", "      set e = 2_u64;", "    }", "    else => {", "      set e = 5_u64;", "    }", "  }", "  let y = e;"]

private def texts : List (String × String × Option (String × SPos × Int)) := [
  ("1 result list", program halves ["  let (a, b) = halves(n: 6_u64);", "  let y = a;"], some ("y", [1], 6)),
  ("2 propagate, success", program checked ["  let r = attempt(n: 6_u64);", "  let y = r.Ok.value;"], some ("y", [1], 6)),
  ("2 propagate, failure", program checked ["  let r = attempt(n: 0_u64);", "  let y = 1_u64;"], some ("y", [1], 1)),
  ("3 run bound", program "" [array, "  let part = &v[1_u64..3_u64];", "  let y = 1_u64;"], some ("y", [2], 1)),
  ("3 run read", program "" [array, "  let part = &v[1_u64..3_u64];", "  let y = part^[0_u64];"], some ("y", [2], 1)),
  ("3 run passed", program (sumOf ["return part^[0_u64];"]) [array, "  let y = part_sum(part: &v[1_u64..3_u64]);"], some ("y", [1], 1)),
  ("3 whole passed as elements", program (sumOf ["return part^[0_u64];"]) [array, "  let y = part_sum(part: &v);"], some ("y", [1], 1)),
  ("4 whole-statement start", mainWaits (program startDecl ["  spawn renew(n: 6_u64);", "  let y = 1_u64;"]), some ("y", [1], 1)),
  ("4 bound start", mainWaits (program startDecl ["  let t = spawn renew(n: 6_u64);", "  let y = t;"]), some ("y", [1], 6)),
  ("4 start given a part", movedToStart, some ("n", [2], 6)),
  ("5 rebound in a loop, set", program pairDecl [pair, "  let x = &p.left;", "  for (i in 0_u64..2_u64) {", "    set x^ = 9_u64;", "    set x = &p.right;",
    "  }", "  let y = p.right;"], some ("y", [3], 9)),
  ("5 rebound in a loop, call", program (pairDecl ++ bump) [pair, "  let x = &p.left;", "  for (i in 0_u64..2_u64) {", "    bump(slot: x);",
    "    set x = &p.right;", "  }", "  let y = p.right;"], some ("y", [3], 9)),
  ("5 rebound in a loop, whole roots", program "" ["  let a = 1_u64;", "  let b = 2_u64;", "  let x = &a;", "  for (i in 0_u64..2_u64) {",
    "    set x^ = 9_u64;", "    set x = &b;", "  }", "  let y = b;"], some ("y", [4], 9)),
  ("5 rebound in a loop, read after", program pairDecl [pair, "  let x = &p.left;", "  for (i in 0_u64..2_u64) {", "    set x = &p.right;", "  }",
    "  let y = x^;"], some ("y", [3], 2)),
  ("5 rebound in a loop to the same place", program pairDecl [pair, "  let x = &p.left;", "  for (i in 0_u64..2_u64) {", "    set x = &p.left;", "  }",
    "  let y = x^;"], some ("y", [3], 1)),
  ("8 swap", program pairDecl [pair, pairQ, "  swap(first: &p.left, second: &q.left);", "  let y = p.left;"], some ("y", [3], 5)),
  ("8 swap in a loop", program pairDecl [pair, pairQ, "  for (i in 0_u64..3_u64) {", "    swap(first: &p.left, second: &q.left);", "  }", "  let y = p.left;"],
    some ("y", [3], 5)),
  ("9 constant arm, the first taken", program named (armsOf "3_u64" "low"), some ("y", [3], 1)),
  ("9 constant arm, reached", program named (armsOf "9_u64" "3_u64"), some ("y", [3], 5)),
  ("9 constant arm, not reached", program named (armsOf "3_u64" "3_u64"), some ("y", [3], 1)),
  ("9 constant read", program named ["  let y = low;"], some ("y", [0], 3))]

private def sharedText (body : List String) := "fn main() -> status: std::process::ExitStatus pure {\n  let k = 3_u64;\n" ++
  String.join (body.map ("  " ++ · ++ "\n")) ++ "  return std::process::exit_status(code: 0_u8);\n}\n"

private def sharedTexts : List (String × String) := [
  ("7 let", sharedText ["let cell = shared_new::<u64>(value: 0_u64);"]),
  ("7 give new", sharedText ["let cell = if k == 3_u64 {", "  give shared_new::<u64>(value: 0_u64);", "} else {",
    "  give shared_new::<u64>(value: 1_u64);", "}"]),
  ("7 set new", sharedText ["let cell = shared_new::<u64>(value: 0_u64);", "set cell = shared_new::<u64>(value: 1_u64);"]),
  ("7 set share", sharedText ["let cell = shared_new::<u64>(value: 0_u64);", "let twin = shared_new::<u64>(value: 1_u64);",
    "set twin = shared_share::<u64>(shared: &cell);"])]

#eval show IO Unit from do
  let lines := texts.map fun (what, text, holds) =>
    let held := match holds with
      | some (x, pos, n) => s!"holds {endHolds text x pos n}"
      | none => ""
    s!"PROBE {what}: run {(ends text).take 300}; {held}; compared {(problems what text)}"
  let shared := sharedTexts.map fun (what, text) =>
    s!"PROBE {what}: run {(FirstCaseCorners.shown (FirstCaseCorners.runText text (FirstCaseCorners.releasing []))).take 300}"
  throw (IO.userError ("\n" ++ "\n".intercalate (lines ++ shared)))

end DeclaredPlaces.ProbeGaps
