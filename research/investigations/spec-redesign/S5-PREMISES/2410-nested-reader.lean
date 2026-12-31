/- Research record for #2410, not part of the build. Run as
`Fixtures/NestedReader.lean` on a trial above #2173's bcea720267 at
2a0879d9fd, run 53016442686. See 2410.md. -/
import Fixtures.ProgramReader
import Fixtures.StatementCover

/-! # Nested programs under the complete reader

A later child writes before its looping sibling returns. The program is
read, judged and run by the same reader. -/

namespace NestedReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open ProgramReader DerivedSites MemberProbe

/-- One child spins or returns. The next one writes. -/
def around (returns : Bool) (rest : String) : SourceProgram := bundle (
  "fn spin() -> result: unit pure {\n" ++ (if returns then "  return unit;\n" else "  loop {\n  }\n") ++
  "}\n\nfn put(s: &u64, v: u64) -> result: unit writes(s) {\n  set s^ = v;\n  return unit;\n}\n\n" ++ rest)

def mainOf (body : String) := "fn main() -> result: unit pure {\n" ++ body ++ "  return unit;\n}\n"

/-- The nested statements: their function, the outer site, which of its
members to follow, the inner run and the statement that writes. -/
structure Case where
  name : String
  text : Bool → SourceProgram
  fn : String
  outer : SPos
  form : SiteForm
  index : Nat
  inner : SPos
  later : SPos

def branch : Case :=
  { name := "branch", fn := "main", outer := [2], form := .run, index := 0, inner := [2, 0, 0], later := [2, 0, 1]
    text := fun r => around r (mainOf ("  let x = 0_u64;\n  let y = 0_u64;\n  if 0_u64 < 1_u64 {\n" ++
      "    spin();\n    put(s: &x, v: 1_u64);\n  } else {\n    let z = 0_u64;\n  }\n  put(s: &y, v: 2_u64);\n")) }

/-- Each iteration writes its own element of a filled array. -/
def elements : Case :=
  { name := "elements", fn := "main", outer := [1], form := .loop, index := 1, inner := [1, 0, 0], later := [1, 0, 1]
    text := fun r => around r (mainOf ("  let a = array_filled::<u64, 2>(value: 0_u64);\n" ++
      "  for (i in 0_u64..2_u64) {\n    spin();\n    put(s: &a[i], v: i);\n  }\n")) }

/-- The same through a reference parameter. -/
def passed : Case :=
  { name := "passed", fn := "work", outer := [0], form := .loop, index := 1, inner := [0, 0, 0], later := [0, 0, 1]
    text := fun r => around r ("fn work(a: &Array<u64, 2>) -> result: unit writes(a) {\n" ++
      "  for (i in 0_u64..2_u64) {\n    spin();\n    put(s: &a^[i], v: i);\n  }\n  return unit;\n}\n\n" ++
      mainOf ("  let a = array_filled::<u64, 2>(value: 0_u64);\n  work(a: &a);\n")) }

def plainCycle (m : Machine SourcePt) : Bool :=
  m.walks.isEmpty && m.strands.all fun x =>
    x.pending.isEmpty && x.resultRelease.isNone && x.mode.sameB x.mode

/-- One step that keeps the machine's key repeats for ever, since the solo
environment always lets this strand go on. The reader renames functions, so no name is compared. -/
def repeats (m u : Machine SourcePt) : Bool :=
  plainCycle m.forget && plainCycle u.forget && m.forget.sameKeyB u.forget

/-- Some true at the statement, some false at a repeat, none if neither comes. -/
def soloProbeAt (fn : String) (x : Case) (c : Started SiteCode) (env : Env) (y : StrandId) : Nat → Machine SourcePt → Option Bool
  | 0, _ => none
  | n + 1, m =>
    if standsAt y fn x.later m then some true
    else match stepBy c env.solo m y with
      | none => none
      | some u => if repeats m u then some false else soloProbeAt fn x c env y n u

/-- Step the starter up to the launch of one member. Where it waits, let the
members of earlier sites go on. -/
def launchOf (c : Started SiteCode) (s : StrandId) (pos : SPos) (index : Nat) :
    Nat → Machine SourcePt → Option (Machine SourcePt × Machine SourcePt × StrandId × MemberKey × Bool)
  | 0, _ => none
  | n + 1, m => do
    let u ← (stepBy c taking.unordered m s).or (m.strands.findSome? fun z => stepBy c taking.unordered m z.id)
    let here := (rowFrame? m (.strand s)).filter fun f => f.point.pos == pos
    match here, u.members.find? (fun e => !m.members.contains e && e.2.index == index && e.2.origin == s) with
    | some f, some (y, k) =>
      return (m, u, y, k, k.taken && (c.code.launchView f.point).permits c.code.judges)
    | _, _ => launchOf c s pos index n u

/-- Follow the later child to its first write outside the outer member.
Give the place, the told writing candidates and whether a race came first. -/
def outsideWrite (c : Started SiteCode) (env : Env) (y z : StrandId) :
    Nat → Machine SourcePt → ExecutingStatements → Option (Kernel.Access × Bool × Option SourcePt × List (Option (String × SPos)))
  | 0, _, _ => none
  | n + 1, m, tab => do
    let post ← stepBy c env m z
    let some a := (memberStepAccesses m post y).find? (fun a => a.writes && !ownRootB y (m.standsFor a.place).root)
      | return ← outsideWrite c env y z n post (tab.after y m z)
    let told := (tab.next y m z).toList.flatMap fun pt => (c.code.ctxOf? m y).toList.flatMap fun ctx =>
      ((c.code.tells ctx pt).filter fun u => !u.own && u.use.writes).map fun u => u.place.map fun q => (q.fn, q.here)
    return (a, races m.trace, tab.next y m z, told)

#eval show IO Unit from do
  for x in [branch, elements, passed] do
    for returns in [true, false] do
      let p := x.text returns
      let a := R p
      let c : Started SiteCode := ⟨a.code p, {}, EntryStart.formed_empty⟩
      let tag := s!"NESTED {x.name} returns={returns}"
      IO.println s!"{tag} readable={a.readable p} accepts={checksPass a p} entry={SafetyControls.entryChecked a p {}}"
      for s in c.code.sites do
        IO.println s!"{tag} site fn={s.fn} first={s.first} count={s.count} loop={s.form == .loop} within={s.outer.length} permitted={sitePermitted c.code.base.params c.code.base.source s}"
      let some (origin, start, y, _, outerTaken) := launchOf c [] x.outer x.index 600 (Machine.start c) |
        IO.println s!"{tag} the outer member did not start"
        continue
      let fn := ((rowFrame? origin (.strand [])).map (·.point.fn)).getD ""
      let some (before, children, z, _, innerTaken) := launchOf c y x.inner 1 64 start |
        IO.println s!"{tag} the inner member did not start"
        continue
      IO.println s!"{tag} outerTaken={outerTaken} innerTaken={innerTaken} raceBefore={races children.trace}"
      let empty : ExecutingStatements := fun _ => none
      let tab : ExecutingStatements := ExecutingStatements.after empty y before y
      for ordinary in [true, false] do
        let env := if ordinary then taking.unordered else taking.unordered.solo
        match outsideWrite c env y z 24 children tab with
        | none => IO.println s!"{tag} ordinary={ordinary} no outside write"
        | some (acc, race, pt, told) =>
          IO.println s!"{tag} ordinary={ordinary} write={(reprStr acc.place).replace "\n" " "} race={race} statement={pt.map (·.pos)} told={told}"
      IO.println s!"{tag} aloneReaches={soloProbeAt fn x c taking.unordered y 64 start}"

end NestedReader
