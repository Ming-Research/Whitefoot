import Fixtures.CallForms
import Whitefoot.SiteSelection
import Whitefoot.SourceSites

/-! # Runs containing supplied calls [PAR-1] -/

namespace SuppliedRuns

open Kernel Kernel.Prelude

private def overlaps (body : List String) (picks : List CallForms.Pick) (last : Nat) :
    Option Bool := do
  let lines := body ++ ["  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]
  let l ← CallForms.link (FirstCaseCorners.textOf lines) picks
  let f ← l.src.fn? "sample"
  guard (stmtAt f.body [last]).isSome
  return (sitesOf l.prm l.src).any fun s =>
    s.fn == f.name && s.form == .run && s.positions.contains [0] && s.positions.contains [last]

/- Appendix B gives both calls reads(exit). The returned capabilities
are independent bindings even when the input is the very same place. -/
private def shares := overlaps [
  "fn sample(e: &std::process::ProcessExit) -> result: unit reads(e) {",
  "  let a = std::process::exit_share(exit: e);",
  "  let b = std::process::exit_share(exit: e);"] [] 1

/-- Each take is legal even in sequence on a single full window. Appendix A
writes last and len. The intervening clock write conflicts with neither,
so checking adjacent pairs alone would allow the same-window triple. -/
private def takes (other : String) (last : Nat) : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let take : CallForms.Pick := ("take_back", [slots, byte], [])
  overlaps [
    "fn sample(a: &Slots<u8, 2>, b: &Slots<u8, 2>, c: &std::time::Clock) -> result: unit writes(a), writes(b), writes(c) contract {",
    "  requires a^.len == 2_u64;",
    "  requires b^.len == 2_u64;",
    "} {",
    "  let x = take_back(window: a);",
    "  let t = std::time::now(clock: c);",
    s!"  let y = take_back(window: {other});"] [take, take] last

#eval show IO Unit from do
  let cases := [("shared reads", shares, true), ("same window", takes "a" 2, false),
    ("mixed prefix", takes "a" 1, true), ("distinct windows", takes "b" 2, true)]
  let errors := cases.filterMap fun (label, actual, expected) =>
    match actual with
    | none => some (label ++ " failed to link or find the statements")
    | some got => if got == expected then none else some s!"{label} expected {expected}, got {got}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors))

end SuppliedRuns
