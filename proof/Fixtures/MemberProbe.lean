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

/-- The first binding must come from the declaration. The private
argument for the root of the operand is not that binding. -/
private def declaredAndReturned (act : ActId) (x : String) (events : List EvKind) : Bool := Id.run do
  let root := Root.binding act x
  let outer := Root.binding ([], 0) x
  let relevant := events.filter fun
    | .refBind r _ _ => r == root || r == outer
    | .access a => a.place.root == root || (a.place.root == outer && a.kind == .write)
    | _ => false
  let [.access put, .refBind localRoot [target] support, .access read, .access write,
      .refBind returned [dest] saved] := relevant | return false
  return put.kind == .write && put.place == Place.binding act x && localRoot == root &&
    target == Place.binding ([], 0) (binderName "x" [0]) && support == (Held.ref target).support &&
    read.kind == .read && read.place == put.place && write.kind == .write &&
    write.place == Place.binding ([], 0) x && returned == outer && dest == target && saved == support

private def checkFirstDeclaration : Except String Unit := do
  let p := firstDeclaration
  let c := p.code
  let x := binderName "r" [2]
  let val := refTo "x" [0]
  let mut m := Machine.start c
  let mut seen := p.watching.none
  let mut entry : Option ActId := none
  let mut returned := false
  for _ in [:fuel] do
    let some next := (nextMachines c {} m).head? | break
    if let some st := m.strand? [] then
      if let f :: _ := st.frames then
        if let some w := f.point.inside then
          if w.region == [2] && st.pending.isEmpty then
            let key := Root.binding f.act x
            if entry.isNone then
              unless !w.given.contains x && w.bound.contains x && (m.store.root? key).isNone &&
                  (lastBind m.trace key).isNone do throw "r already bound at entry"
              entry := some f.act
            if f.point.phase == memberReturnPhase then
              unless entry == some f.act && m.store.root? key == some val && refValid m.trace key &&
                  next.store.root? (.binding ([], 0) x) == some val do throw "wrong handback value"
              let events := next.trace.toList.map (·.kind)
              let noBinding := events.filter fun
                | .refBind r _ _ => r != key
                | _ => true
              let noRead := events.filter fun
                | .access a => !(a.kind == .read && a.place.root == key)
                | _ => true
              unless declaredAndReturned f.act x events && !declaredAndReturned f.act x noBinding &&
                  !declaredAndReturned f.act x noRead && !declaredAndReturned f.act ("%arg." ++ x) events do
                throw "wrong declaration or return trace"
              returned := true
    seen := last p.watching seen next
    m := next
  unless returned && m.ended.isSome && seen.values == p.watch.map (fun item => some item.2.2) do
    throw "missing declaration, return or continuation"

#eval show IO Unit from do
  if let .error why := checkFirstDeclaration then throw (IO.userError why)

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
