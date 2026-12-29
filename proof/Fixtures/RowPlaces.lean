import Fixtures.MemberProbe
import Fixtures.SiteViews

/-! # Two conditions on a source under which rows name their own places

`RowsStayLocalIn` asks that a row names only places of its own frame, or places
the references its frame holds lead to. The rows of the construct table keep
to this where two things hold of the source and its sites, and each program
here breaks one of them:

- no reference names a reference variable, which [REF-1] refuses. A row that
  follows such a reference in a callee reads the caller's variable and reaches
  what it leads to, which no binding of the callee selects;
- no member of a site binds a reference variable that a later member names. A
  call launched outside any member reads the variable in the launching
  activation, and its own frame holds the value from before the launch. The
  judgment permits no such site, so only one written by hand has it, and
  `SitesFormed` alone admits it.

Each stands beside a program that differs in the broken part alone. -/

namespace RowPlaces

open Kernel DerivedSites MemberProbe

/-- Whether an execution of a code ends, with no race and in order, and whether
each row on the way named places of its frame. -/
def inOrder (c : SiteCode) : Option (Bool × Bool) :=
  (along c ({} : Env).unordered (fun _ _ => 0) (rowsStayLocalAt c ({} : Env).unordered) ⟨[], []⟩ fuel true []
    (Machine.start c)).map fun (ok, _, m) => (m.ended.isSome && !racesE m.trace.toList, ok)

/-- `middle` passes `argument` to `inner`, which copies what its parameter
leads to. -/
def passing (header argument : String) : SiteCode := siteCodeOf (codeOf (programOf [
  "alias exit_status = std::process::exit_status;",
  s!"fn inner(p: {header}) -> result: unit reads(p) \{", "  let v = p^;", "  return unit;", "}",
  "fn middle(r: &u64) -> result: unit reads(r) {", s!"  inner(p: {argument});", "  return unit;", "}",
  "fn main() -> status: std::process::ExitStatus pure {", "  let x = 1_u64;", "  middle(r: &x);",
  "  return exit_status(code: 0_u8);", "}"]))

#guard inOrder (passing "&u64" "r") == some (true, true)
-- `&r` names the variable `r`, so `p^` is the reference `r` holds.
#guard inOrder (passing "&u64" "&r") == some (true, false)

/-- A statement, then a call that reads what `r` leads to. -/
def before (statement : String) : Source :=
  programOf ["alias exit_status = std::process::exit_status;",
    "fn take(v: u64) -> result: unit pure {", "  return unit;", "}",
    "fn main() -> status: std::process::ExitStatus pure {", "  let x = 1_u64;", "  let y = 2_u64;", "  let r = &x;",
    statement, "  take(v: r^);", "  return exit_status(code: 0_u8);", "}"]

/-- That statement and the call as a run written by hand. -/
def byHand (statement : String) : SiteCode :=
  ⟨codeOf (before statement), [{ fn := "main", first := [3], count := 2 }]⟩

#guard Probe.SiteViews.formedB (byHand "  set y = 3_u64;")
#guard inOrder (byHand "  set y = 3_u64;") == some (true, true)
#guard Probe.SiteViews.formedB (byHand "  set r = &y;")
#guard inOrder (byHand "  set r = &y;") == some (true, false)
-- The judgment permits no site with that assignment, and the derived ones are in order.
#guard !((byHand "  set r = &y;").sites.all (sitePermitted DerivedSites.params (before "  set r = &y;")))
#guard inOrder (siteCodeOf (codeOf (before "  set r = &y;"))) == some (true, true)

end RowPlaces
