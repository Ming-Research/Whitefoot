import Fixtures.CallForms
import Whitefoot.SourceSites

/-! # Overlap of calls with linked declarations [PAR-1] -/

namespace SuppliedSites

open Kernel Kernel.Prelude

/-- Keep a failed link distinct from a denied permission. -/
def together (lines : List String) (picks : List CallForms.Pick) (fn : String) (i : Nat) : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf lines) picks
  let f ← l.src.fn? fn
  guard (stmtAt f.body [i + 1]).isSome
  return (sitesOf l.prm l.src).any fun s =>
    s.fn == fn && s.form == .run && s.positions.contains [i] && s.positions.contains [i + 1]

/-- Either window can take both values in order. Only distinct windows
separate the two writes of length and next slot. -/
def appendPair (other : String) : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let make : CallForms.Pick := ("slots_new", [byte], [.lit 2])
  let put : CallForms.Pick := ("place_back", [slots, byte], [])
  together (CallForms.mainOf [
    "  let a = slots_new::<u8, 2>();",
    "  let b = slots_new::<u8, 2>();",
    "  place_back(window: &a, value: 7_u8);",
    s!"  place_back(window: &{other}, value: 8_u8);",
    CallForms.exits "0_u8"]) [make, make, put, put] "main" 2

/-- A clock reading writes the clock. Another reading of the same clock
must follow it, but an independent binding need not. -/
def clockPair (rhs : String) : Option Bool :=
  together (["fn sample(c: &std::time::Clock) -> result: unit writes(c) {",
    "  let a = std::time::now(clock: c);", s!"  let b = {rhs};",
    "  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]) [] "sample" 0

#eval show IO Unit from do
  let cases := [("same window", appendPair "a", false),
    ("same clock", clockPair "std::time::now(clock: c)", false),
    ("distinct windows", appendPair "b", true),
    ("clock and literal", clockPair "0_u8", true)]
  let errors := cases.filterMap fun (label, actual, expected) =>
    match actual with
    | none => some (label ++ ": missing linked pair")
    | some got => if got == expected then none else some s!"{label}: expected {expected}, got {got}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors))

end SuppliedSites
