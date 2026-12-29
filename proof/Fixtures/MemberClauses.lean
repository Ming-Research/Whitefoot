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

def guardCases (strong : Bool) : List String :=
  check "a: i64, d: i64" "1_i64 <= d"
    ["let q = a / d;", if strong then "if a >= 0_i64 {" else "if a >= -1_i64 {",
     "  limit(x: q, y: a);", "}"] (if strong then "" else "a requirement of limit")

def power (same reverse : Bool) : List String :=
  check "a: u64, s: u32, t: u32" "a <= 1000_u64;\n  requires s <= 20_u32;\n  requires t <= 20_u32"
    [if same then "let p = ishl(1_u64, s);" else "let p = ishl(1_u64, t);",
     "let q = ishr(a, s);", if reverse then "let product = p * q;" else "let product = q * p;",
     "bounded(x: product, y: a);"] (if same then "" else "a requirement of bounded")

def remainder (same : Bool) : List String :=
  check "a: u64" "a < 1000_u64"
    ["let r = a % 3_u64;", if same then "let q = a / 3_u64;" else "let q = a / 2_u64;",
     "let v = q * 3_u64;", "let sum = v + r;", "bounded(x: sum, y: a);"]
    (if same then "" else "a requirement of bounded")

def checkedDomain (arm : Nat) : List String :=
  let step := fun k => if arm == k then ["let y = x + 1_u64;"] else []
  check "x: u64" "1_u64 <= x"
    (["let z = x +checked 1_u64;", "match z {", "  Ok(value: k) => {"] ++ step 0 ++
     ["  }", "  Err(error: err) => {"] ++ step 1 ++ ["  }", "}"] ++ step 2)
    (if arm == 0 then "" else "an obligation at")

def shiftQuotient (same : Bool) : List String :=
  check "a: u64, s: u32, t: u32" "a <= 1000_u64;\n  requires s <= 20_u32;\n  requires t <= 20_u32"
    ["let m = ishl(1_u64, s);", if same then "let q = ishr(a, s);" else "let q = ishr(a, t);",
     "let d = a / m;", "let p1 = q * m;", "let p2 = d * m;", "equal(x: p1, y: p2);"]
    (if same then "" else "a requirement of equal")

def quotientChain (strong : Bool) : List String :=
  check "n: u64, d: u64" ("1_u64 <= d;\n  requires d <= 16_u64;\n  requires n < " ++
    (if strong then "4" else "5") ++ "_u64 * d")
    ["let q = n / d;", "let k = q / 2_u64;", "let a = array_filled::<u64, 2>(value: 0_u64);",
     "let v = a[k];"] (if strong then "" else "an obligation at [0, 0, 3]")

def unary (op : String) (ok : Bool) : List String :=
  let step := "  let y = " ++ op ++ "(x);"
  check "x: i32" "x == x"
    (["let z = " ++ op ++ ".checked(x);", "match z {", "  Ok(value: k) => {"] ++
     (if ok then [step] else []) ++ ["  }", "  Err(error: err) => {"] ++
     (if ok then [] else [step]) ++ ["  }", "}"])
    (if ok then "" else "an obligation at")

#eval show IO Unit from do
  let faults := ([true, false].flatMap fun same =>
    shiftQuotient same ++ quotientChain same ++ unary "iabs" same ++ unary "ineg" same ++
    guardCases same ++ remainder same ++ power same false ++ power same true) ++
    [0, 1, 2].flatMap checkedDomain ++
    -- A third family round would prove this bound, which DER-1 does not grant.
    check "n: u64, d: u64" "1_u64 <= d;\n  requires d <= 16_u64;\n  requires n < 8_u64 * d"
      ["let q = n / d;", "let k = q / 2_u64;", "let h = k / 2_u64;",
       "let a = array_filled::<u64, 2>(value: 0_u64);", "let v = a[h];"]
      "an obligation at [0, 0, 4]" ++
    check "d: u64" "d <= 1_u64" ["let q = i / d;"] "an obligation at [0, 0, 0]" ++
    check "n: u64, d: u64" "1_u64 <= d;\n  requires d <= 16_u64;\n  requires n < 5_u64 * d"
      ["let q = n / d;", "let a = array_filled::<u64, 4>(value: 0_u64);", "let x = a[q];"]
      "an obligation at [0, 0, 2]"
  unless faults.isEmpty do throw <| IO.userError ("\n".intercalate faults)

end MemberClauses
