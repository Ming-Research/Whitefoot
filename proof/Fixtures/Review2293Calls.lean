import Fixtures.HeldSubscriptsTesting
import Fixtures.ProgramCalls

/-!
# Borrowed elements and runs beside moves, read from the source [GRAM-13, REF-4, EFF-5]

Each program passes a borrow whose offsets are fields beside a field that the call moves. The
expected lists follow the text of each argument: an offset under the moved field overlaps it
and a sibling does not [OWN-7].
-/

namespace Review2293.Runs

open HeldSubscriptsTesting

private def both : String :=
  "fn both(at: &u64, run: &[u64], token: Token) -> made: u64 reads(at), reads(run) {\n" ++
    "  let n = run^.len +wrap token.number;\n  return at^ +wrap n;\n}\n\n"

private def withBoth (source : String) : String := source.replace "fn main" (both ++ "fn main")

private def kept : List (String × String) := [
  ("a run of a run of a run", text "look(at: &v[s.lo..s.hi][s.lo..s.hi][s.k], token: move s.token)"),
  ("two runs of one array", withBoth (text "both(at: &v[s.lo..s.hi][s.k], run: &v[s.lo..s.hi][s.k..s.top], token: move s.token)")),
  ("two runs of one held run",
    withBoth (heldText "both(at: &r^[s.lo..s.hi][s.k], run: &r^[s.lo..s.hi][s.k..s.top], token: move s.token)")),
  ("a return", (parameterText false "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)").replace
    "  let x = look(at: &v^[s.lo..s.hi][s.k], token: move s.token);\n  return x;"
    "  return look(at: &v^[s.lo..s.hi][s.k], token: move s.token);"),
  ("a discarded call", (text "look(at: &v[s.lo..s.hi][s.k], token: move s.token)").replace
    "  let x = look(at: &v[s.lo..s.hi][s.k], token: move s.token);\n  let y = x;"
    "  look(at: &v[s.lo..s.hi][s.k], token: move s.token);")]

#eval show IO Unit from do
  let wrong := kept.filterMap fun (what, source) =>
    if judged source == some (true, true, true, 0, 0, 0) then none else some s!"{what}: {repr (judged source)}"
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))

/-- The run lies in the record whose part moves. The move ends the whole record [WIN-3], and
with it the run [REF-2]. -/
private def ownCells (borrow : String) : String :=
  ((text s!"look(at: {borrow}, token: move s.token)").replace "  token: Token;\n}" "  token: Token;\n  cells: Array<u64, 3>;\n}").replace
    "token: move t)" "token: move t, cells: v)"

#eval show IO Unit from do
  for borrow in ["&s.cells[s.lo..s.hi][s.k]", "&s.cells[0_u64..3_u64][1_u64]"] do
    let some (_, used, _, _, unformed, stopped) := judged (ownCells borrow)
      | throw (IO.userError s!"{borrow}: no source")
    if used && unformed == 0 && stopped == 0 then throw (IO.userError s!"{borrow}: accepted")

end Review2293.Runs

namespace Kernel.ReadProgram.Fixtures.Review2293

private def program (functions body : String) : SourceProgram := bundle
  ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
   "nocopy struct Slot {\n  lo: u64;\n  hi: u64;\n  k: u64;\n  token: Token;\n}\n\n" ++
   "fn look(at: &u64, token: Token) -> made: u64 reads(at) {\n  return at^ +wrap token.number;\n}\n\n" ++
   "fn both(a: &u64, b: &u64, token: Token) -> made: u64 reads(a), reads(b) {\n" ++
   "  let n = a^ +wrap b^;\n  return n +wrap token.number;\n}\n\n" ++ functions ++
   "fn main() -> result: u64 pure {\n  let v = array_filled::<u64, 3>(value: 1_u64);\n" ++
   "  let t = Token(number: 1_u64);\n  let s = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, token: move t);\n" ++
   "  let t2 = Token(number: 1_u64);\n  let s2 = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, token: move t2);\n" ++ body ++ "}\n")

private def one (call : String) : SourceProgram := program "" s!"  let x = {call};\n  return x;\n"

private def pair (first second : String) : SourceProgram := program
  ("fn pair(v: &Array<u64, 3>, s: Slot, s2: Slot) -> (a: u64, b: u64) reads(v) contract {\n" ++
    "  requires s.k <= 2_u64;\n  requires s2.k <= 2_u64;\n  requires s.token.number <= 2_u64;\n" ++
    "  requires s2.token.number <= 2_u64;\n} {\n  return " ++ first ++ ", " ++ second ++ ";\n}\n\n")
  "  let (x, y) = pair(v: &v, s: move s, s2: move s2);\n  return x;\n"

private def firstRead := "look(at: &v^[s.k], token: move s.token)"
private def firstTaken := "look(at: &v^[s.token.number], token: move s.token)"
private def secondRead := "look(at: &v^[s2.k], token: move s2.token)"
private def secondTaken := "look(at: &v^[s2.token.number], token: move s2.token)"

private def cases : List (String × SourceProgram × List String) := [
  ("two borrows", one "both(a: &v[s.k], b: &v[s.lo], token: move s.token)", []),
  ("the first of two borrows", one "both(a: &v[s.token.number], b: &v[s.k], token: move s.token)",
    ["EFF-5 both(a: &v[s.token.number], b: &v[s.k], token: move s.token);"]),
  ("the second of two borrows", one "both(a: &v[s.k], b: &v[s.token.number], token: move s.token)",
    ["EFF-5 both(a: &v[s.k], b: &v[s.token.number], token: move s.token);"]),
  ("another record of the same type", one "look(at: &v[s2.token.number], token: move s.token)", []),
  ("an endpoint under the moved part", one "look(at: &v[s.lo..s.token.number][s.lo], token: move s.token)",
    ["EFF-5 look(at: &v[s.lo..s.token.number][s.lo], token: move s.token);"]),
  ("a run of a run", one "look(at: &v[s.lo..s.hi][s.lo..s.token.number][s.lo], token: move s.token)",
    ["EFF-5 look(at: &v[s.lo..s.hi][s.lo..s.token.number][s.lo], token: move s.token);"]),
  ("an assignment", program "" "  let x = 0_u64;\n  set x = look(at: &v[s.token.number], token: move s.token);\n  return x;\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a discarded call", program "" "  look(at: &v[s.token.number], token: move s.token);\n  return 0_u64;\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a return", program "" "  return look(at: &v[s.token.number], token: move s.token);\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a return of a sibling", program "" "  return look(at: &v[s.k], token: move s.token);\n", []),
  -- The two calls of a result list hold their offsets under one name, one after the other.
  ("a list, neither", pair firstRead secondRead, []),
  ("a list, the first", pair firstTaken secondRead, [s!"EFF-5 {firstTaken}, {secondRead};"]),
  ("a list, the second", pair firstRead secondTaken, [s!"EFF-5 {secondTaken};"])]

#eval Kernel.Modules.Fixtures.Forms.demand <| cases.flatMap fun (what, src, want) =>
  let got := callVerdicts src
  let errors := typingRefusals src
  if errors.isEmpty && got == some want then []
  else [s!"{what}: typing {errors}, calls {reprStr got}, expected {want}, unread {reprStr (unreadIn src)}"]

end Kernel.ReadProgram.Fixtures.Review2293
