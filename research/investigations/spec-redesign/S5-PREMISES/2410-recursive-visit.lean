/- Research record for #2410, not part of the build. Run as
`Fixtures/NestedReader.lean` on a trial above #2173's bcea720267 at
fe6b0865f1, run 53019640073. See 2410.md. -/
import Fixtures.ProgramReader
import Fixtures.StatementCover

/-! # Nested programs under the complete reader

A later child writes before its looping sibling returns. The program is
read, judged and run by the same reader. -/

namespace NestedReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open ProgramReader StatementCover.NestedStall DerivedSites MemberProbe

/-- One child spins or returns. The next one writes. -/
def around (returns : Bool) (rest : String) : SourceProgram := bundle (
  "fn spin() -> result: unit pure {\n" ++ (if returns then "  return unit;\n" else "  loop {\n  }\n") ++
  "}\n\nfn put(s: &u64, v: u64) -> result: unit writes(s) {\n  set s^ = v;\n  return unit;\n}\n\n" ++ rest)

def mainOf (body : String) := "fn main() -> result: unit pure {\n" ++ body ++ "  return unit;\n}\n"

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

def recursive (body : String) : SourceProgram := around true (
  "fn walk(p: &u64, n: u64) -> result: unit writes(p) {\n" ++ body ++ "  return unit;\n}\n\n" ++
  mainOf "  let x = 0_u64;\n  walk(p: &x, n: 2_u64);\n")

/-- The recursive call is itself the first member. -/
def flat := recursive ("  let y = 0_u64;\n  if n == 0_u64 {\n    return unit;\n  }\n" ++
  "  let m = n - 1_u64;\n  walk(p: p, n: m);\n  put(s: &y, v: n);\n")

/-- The recursive call is a member inside a member. -/
def nested := recursive ("  let w = 0_u64;\n  let y = 0_u64;\n  if 0_u64 < n {\n    let m = n - 1_u64;\n" ++
  "    walk(p: p, n: m);\n    put(s: &w, v: n);\n  } else {\n    let z = 0_u64;\n  }\n  put(s: &y, v: 2_u64);\n")

/-- What the reading takes of a strand that stands at a statement: the value of
`n`, and whether every frame is of the member's own statements. -/
def seenAtStand (fn param : String) (here : SPos) (m : Machine SourcePt) (y : StrandId) : Option String :=
  if standsAt y fn here m then
    let own := (m.strand? y).any fun st => st.frames.all (·.point.memberRole)
    let act := (rowFrame? m (.strand y)).map (·.act)
    some s!"strand={y} stands at={here} act={reprStr act} n={offsetAt y fn m (.value param here)} own={own}"
  else none

/-- All that is taken of one strand's own run. -/
def soloSeen (c : Started SiteCode) (fn param : String) (here : SPos) (y : StrandId) :
    Nat → Machine SourcePt → List String
  | 0, _ => ["fuel"]
  | n + 1, m =>
    let rest := match stepBy c taking.unordered.solo m y with
      | some u => soloSeen c fn param here y n u
      | none => ["end"]
    (seenAtStand fn param here m y).toList ++ rest

/-- The same over every strand under the member, all sites taken. -/
def treeSeen (c : Started SiteCode) (fn param : String) (here : SPos) (y : StrandId) :
    Nat → Machine SourcePt → List String
  | 0, _ => ["fuel"]
  | n + 1, m =>
    let ids := (m.strands.map (·.id)).filter fun z => y.isPrefixOf z
    let now := ids.filterMap (seenAtStand fn param here m)
    match ids.findSome? fun z => stepBy c taking.unordered m z with
      | some u => now ++ treeSeen c fn param here y n u
      | none => now ++ ["end"]

#eval show IO Unit from do
  for (name, p, outer, heres) in [("flat", flat, ([3] : SPos), [([3] : SPos), [4]]),
      ("nested", nested, [2], [[2], [2, 0, 1], [2, 0, 2]])] do
    let a := R p
    let c : Started SiteCode := ⟨a.code p, {}, EntryStart.formed_empty⟩
    let tag := s!"RECURSIVE {name}"
    IO.println s!"{tag} readable={a.readable p} accepts={checksPass a p} entry={SafetyControls.entryChecked a p {}}"
    for s in c.code.sites do
      IO.println s!"{tag} site fn={s.fn} first={s.first} count={s.count} within={s.outer.length} permitted={sitePermitted c.code.base.params c.code.base.source s}"
    let some site := c.code.sites.find? (fun s => s.outer.isEmpty && s.first == outer && s.fn != "main") |
      IO.println s!"{tag} no outer site"
      continue
    let some f := c.code.base.source.fn? site.fn | continue
    let some param := f.params[1]? | continue
    let some (_, start, y, _, taken) := launchOf c [] outer 0 200 (Machine.start c) |
      IO.println s!"{tag} the first member did not start"
      continue
    IO.println s!"{tag} fn={site.fn} param={param} member={y} taken={taken}"
    for here in heres do
      for l in soloSeen c site.fn param here y 400 start do
        IO.println s!"{tag} solo {here}: {l}"
      for l in (treeSeen c site.fn param here y 400 start).eraseDups do
        IO.println s!"{tag} tree {here}: {l}"

end NestedReader
