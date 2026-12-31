import Fixtures.MemberResultCases

/-! # Preconditions inside iterations [OP-17, PAR-2]

Check the actual call or row that needs a result, including cases in
which a guard or an operand is deliberately wrong. -/

namespace MemberClauses
open Kernel MemberResults

def check (args req : String) (body : List String) (want : String) : List String := Id.run do
  let lines := ["fn limit(x: i64, y: i64) -> result: unit pure contract {",
    "  requires x <= y;", "} {", "  return unit;", "}",
    "fn bounded(x: u64, y: u64) -> result: unit pure contract {",
    "  requires x <= y;", "} {", "  return unit;", "}",
    "fn equal(x: u64, y: u64) -> result: unit pure contract {",
    "  requires x == y;", "} {", "  return unit;", "}",
    "fn probe(" ++ args ++ ") -> result: unit pure contract {", "  requires " ++ req ++ ";",
    "} {", "  for (i in 0_u64..8_u64) {"] ++ body.map ("    " ++ ·) ++ ["  }", "  return unit;", "}"]
  let src := readSource (.node "program" (judgedItems (linesBytes lines)))
  let some f := src.fn? "probe" | return ["missing probe"]
  let m := SoloMember.iteration [0]
  let owed := m.unproved params src f (soloCode params src f [m])
  if (if want.isEmpty then owed.isEmpty else owed.length == 1 && owed.all (·.startsWith want)) then return []
  return [s!"{body} expected [{want}], owed {owed}"]

def remainder (same : Bool) : List String :=
  check "a: u64" "a < 1000_u64"
    ["let r = a % 3_u64;", if same then "let q = a / 3_u64;" else "let q = a / 2_u64;",
     "let v = q * 3_u64;", "let sum = v + r;", "bounded(x: sum, y: a);"]
    (if same then "" else "a requirement of bounded")

end MemberClauses
