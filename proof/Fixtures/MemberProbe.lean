import Fixtures.MemberProbe.Programs

/-! # Derived and explicit sites on the machine

Each program is run from its whole source, with derived sites or explicit
sites for reference transfers, under the choice that takes no site and the one that
takes every site. Each execution ends as the source without sites does, with
the same store apart from ended member-local references, the same end and
external history, and its bindings held the values
listed before their scope ended, each reference among them as valid as the
source's (`refValid`). The short programs run on every schedule, the
others on three: the first strand that can step, the last one, and the two in
turn. At each machine the rows a member runs name places of its own frame or
that it was given (`rowsStayLocalAt`, `soloRowsAt`), and no two accesses race.

The controls make members that write one place overlap by a site written by
hand, which the judgment refuses, and end otherwise on some schedule. Others
hand back a reference that no selected site may (`losesValidity`): the values
agree there, and only whether the reference is valid tells the site from the
source, in order as well where the member's last step alone makes the
difference.

A member is given the reference variables it names by their values, read before
the launch. That asks nothing of what they refer to (`moved`): a member that
does not use one runs, whatever became of its referent, and one that does stops
where the source stops. -/

namespace MemberProbe

open Kernel DerivedSites

#eval show IO Unit from do
  let problems := programs.flatMap wrong ++
    (if stops (moved 0) then [] else ["a use of a reference to a moved value does not stop"]) ++
    ((controls.filter fun (p, s) => !differs p s).map fun (p, _) => s!"{p.name}: no schedule ends otherwise") ++
    (invalid.filter fun ((p, s), overlapped) => !losesValidity p s overlapped).map
      fun ((p, _), _) => s!"{p.name}: the site is selected, or its references are as valid as the source's"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- [PAR-1, PAR-2, WAIT-2] The upper bound is captured before either
iteration marks it. Each iteration has its own run of two identical marks.
When only the outer site is taken the inner statements write an initially
unmarked copy in order. When only the inner site is taken they join into
the original binding. Check that both levels actually ran as requested. -/
def nestedMarks : Program :=
  { name := "a loop that marks its upper bound twice per iteration",
    source := mainOf ["  let s = 2_u64;", "  for (i in 0_u64..s) {",
      "    set s = 7_u64;", "    set s = 7_u64;", "  }"],
    watch := [("s", [0], u64V 7)] }

#eval show IO Unit from do
  let p := nestedMarks
  let c := p.code
  let ps := p.watching
  let start := Machine.start c
  let some (expected, ref) := reference p | throw <| IO.userError "no reference execution of the marks"
  unless ref.ended.isSome && expected.values == p.watch.map (fun (_, _, v) => some v) do
    throw <| IO.userError "the source must end with s equal to 7"
  for (outer, inner) in [(true, false), (false, true), (true, true), (false, false)] do
    let env : Env := { overlap := fun origin _ => if origin.isEmpty then outer else inner }
    let some (ok, vs, m) := along c env.unordered (fun _ k => k - 1) (staysLocal c env.unordered)
        ps fuel true (last ps ps.none start) start
      | throw <| IO.userError "nested marks ran out of steps"
    let levels := m.members.map fun (_, k) => (k.origin.length, k.taken)
    unless levels.count (0, outer) == 2 && levels.count (1, inner) == 4 && levels.length == 6 &&
        ok && vs == expected && endsAlike (some ref) m && !racesE m.trace.toList do
      throw <| IO.userError s!"marks, outer {outer}, inner {inner}: members {reprStr levels}, ended {m.ended.isSome}"

end MemberProbe
