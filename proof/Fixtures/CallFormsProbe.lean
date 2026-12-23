import Fixtures.Provisional
import Whitefoot.FirstCase

/-! Temporary probe of #1848: where the machine stops at each call form. -/

namespace CallFormsProbe

open Kernel

def show_ (name src : String) : String :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ =>
    match Kernel.run (Fixture.codeOf (readSource t)) {} 100000 false with
    | .ended h _ => s!"{name}: ended {repr (Fixture.statusOf h)}"
    | .stopped stops _ => s!"{name}: stopped {repr stops}"
    | .outOfFuel _ => s!"{name}: out of fuel"
  | _ => s!"{name}: not derived by the grammar"

def st : String := "std::process::ExitStatus"
def ex (n : String) : String := "  return std::process::exit_status(code: " ++ n ++ ");\n}\n"
def mainPure (body : String) : String := "fn main() -> status: " ++ st ++ " pure {\n" ++ body
def mainWaits (body : String) : String := "fn main() -> status: " ++ st ++ " pure waits {\n" ++ body
def two : String := "fn low(x: u8) -> r: u8 pure {\n  return x;\n}\n\n"

def cases : List (String × String) := [
  ("control: source call", two ++ mainPure ("  let a = low(x: 7_u8);\n" ++ ex "a")),
  ("control: list of values", "fn two() -> (a: u8, b: u8) pure {\n  return 3_u8, 4_u8;\n}\n\n" ++
    mainPure ("  let (a, b) = two();\n  let c = a +wrap b;\n" ++ ex "c")),
  ("prelude let", mainPure ("  let keys = key_set_new(capacity: 2_u64);\n" ++ ex "0_u8")),
  ("prelude statement", mainPure ("  let b = slots_new::<u8, 1>();\n  place_back(window: &b, value: 0_u8);\n" ++ ex "0_u8")),
  ("prelude return", "fn boxed(v: u64) -> r: Box<u64> pure {\n  return box_new::<u64>(value: v);\n}\n\n" ++
    mainPure ("  let b = boxed(v: 1_u64);\n" ++ ex "0_u8")),
  ("prelude set", mainPure ("  let b = 0_u8;\n  set b = box_new::<u64>(value: 1_u64);\n" ++ ex "0_u8")),
  ("host exit_now", "fn inner(exit: &std::process::ProcessExit) -> result: u8 writes(exit) waits {\n" ++
    "  let four = std::process::exit_status(code: 4_u8);\n" ++
    "  std::process::exit_now(exit: exit, status: move four);\n  return 5_u8;\n}\n\n" ++
    mainWaits ("  let e = 0_u8;\n  let code = inner(exit: &e);\n" ++ ex "code")),
  ("host exit_share", mainWaits ("  let e = 0_u8;\n  let f = std::process::exit_share(exit: &e);\n" ++ ex "0_u8")),
  ("musttail", "fn walk(n: u64) -> result: u64 pure {\n  if n == 0_u64 {\n    return n;\n  }\n" ++
    "  let next = n - 1_u64;\n  return musttail walk(n: next);\n}\n\n" ++
    mainPure ("  let r = walk(n: 4_u64);\n" ++ ex "0_u8")),
  ("return list with a call", two ++ "fn pair(x: u8, b: u8) -> (p: u8, q: u8) pure {\n  return low(x: x), b;\n}\n\n" ++
    mainPure ("  let (p, q) = pair(x: 3_u8, b: 4_u8);\n  let c = p +wrap q;\n" ++ ex "c")),
  ("spawn into a result list", "fn halves(x: u8) -> (low: u8, high: u8) pure waits {\n  return x, x;\n}\n\n" ++
    mainWaits ("  let (low, high) = spawn halves(x: 3_u8);\n  let s = low +wrap high;\n" ++ ex "s"))]

#eval (throw (IO.userError (String.intercalate "\n" (cases.map fun (n, s) => show_ n s))) : IO Unit)

end CallFormsProbe
