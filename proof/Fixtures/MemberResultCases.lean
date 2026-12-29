import Whitefoot.SourceSites
import Whitefoot.Walk

/-! # Operation results used by both permission and separation [OP-17, PAR-1..3]

The new checker's companion cases are in driver/rule_tests/permissions.rs.
The runtime quotient needs the subscript bound of four to select an instance.
For the other rows each read is below 16. Moving the writes down from 16..24 to 0..8
puts at least one write at another iteration's read. -/

namespace MemberResults
open Kernel

def params : RowParams :=
  { secondCaseParams with
    callee := fun src path =>
      match src.expand path with
      | [name] => if (OpFamily.ofSpelling? name).isSome then .operation name else secondCaseParams.callee src path
      | [name, ".", mode] =>
        let op := name ++ "." ++ mode
        if (OpFamily.ofSpelling? op).isSome then .operation op else secondCaseParams.callee src path
      | _ => secondCaseParams.callee src path }

def probe (expr : String) (apart high : Bool) : Source :=
  let head := ["fn probe(a: &Array<u64, 24>, n: u64, d: u64) -> result: unit writes(a) contract {",
    "  requires 1_u64 <= d;", "  requires d <= 16_u64;", "  requires n < 4_u64 * d;", "} {"]
  let loopHead := if apart then
    ["  for (", "    i in 0_u64..8_u64,", "    apart(p, q) {", "    }", "  ) {"]
    else ["  for (i in 0_u64..8_u64) {"]
  let accesses := ["let seen = a^[k];", if high then "let w = i + 16_u64;" else "let w = i;", "set a^[w] = i;"]
  let body := if expr == "n / d" then
    ["    let k = n / d;", "    let small = array_filled::<u64, 4>(value: 0_u64);",
     "    let seen = small[k];", if high then "    set a^[i] = i;" else "    set a^[0_u64] = i;"]
    else if expr.contains "checked" then
    ["    let z = " ++ expr ++ ";", "    match z {", "      Ok(value: k) => {"] ++
    accesses.map ("        " ++ ·) ++ ["      }", "      Err(error: err) => {", "      }", "    }"]
    else ["    let k = " ++ expr ++ ";"] ++ accesses.map ("    " ++ ·)
  readSource (.node "program" (judgedItems (linesBytes (head ++ loopHead ++ body ++ ["  }", "  return unit;", "}"]))))

def problems (expr : String) (apart high : Bool) : List String := Id.run do
  let src := probe expr apart high
  let label := s!"{expr}, apart={apart}, high={high}"
  let some f := src.fn? "probe" | return [label ++ ": no function"]
  let m := SoloMember.iteration [0]
  let owed := m.unproved params src f (soloCode params src f [m])
  -- The loop comes first. Its judgment precedes the search for runs inside it.
  let granted := (loopSite params src f [] [] [0]).any fun s =>
    s.first == [0] && s.form == (if apart then .certified else .loop)
  let verdict := (certifiedOf src).map fun l => l.verdict params src
  let right := match apart, verdict with
    | false, [] => true
    | true, [.holds] => high
    | true, [.rejected r] => !high && r.rule == "PAR-3"
    | _, _ => false
  if owed.isEmpty && granted == high && right then return []
  let ctx := ({ f, loop := [0] } : CertifiedAt).ctx params src
  let missing := (m.positions f).filter fun p => (ctx.statementAccesses p).any (·.place.isNone)
  let gaps := (certifiedOf src).flatMap fun l => (l.alone params src).unfollowed params src
  return [s!"{label}: owed {owed}, granted {granted}, certificate {reprStr verdict}, missing {missing}, gaps {gaps}"]

def checkRows (rows : List String) : IO Unit := do
  let mut allFailures := []
  for row in rows do
    let start ← IO.monoMsNow
    let failures := [false, true].flatMap fun cert => [false, true].flatMap (problems row cert)
    allFailures := allFailures ++ failures
    IO.println s!"{row} took {(← IO.monoMsNow) - start} ms"
  unless allFailures.isEmpty do throw <| IO.userError ("\n".intercalate allFailures)

end MemberResults
