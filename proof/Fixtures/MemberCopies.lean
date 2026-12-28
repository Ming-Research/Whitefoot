import Fixtures.MemberProbe
import Whitefoot.SourceSiblings

/-! # A call beside a mark in each iteration [PAR-1, PAR-4] -/

namespace MemberProbe.CopyCases

open Kernel DerivedSites

def mixed : Program :=
  { name := "an element passed to a call beside a nested mark"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 0_u64;"] ++ times 2 ["    put(s: &a[i], v: i);", "    set s = 7_u64;"] ++
      ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 7)]
    among := [([2], 1, .loop), ([2, 0, 0], 2, .run)] }

/-- Identify the statement from the actual member's launch and index.
An iteration containing a call is not itself a call member. -/
def isCall (c : SiteCode) (m : Machine SourcePt) (k : MemberKey) : Option Bool := do
  let (_, pt) ← m.launches.find? (fun entry => entry.1 == (k.origin, k.site))
  let site ← c.siteAt pt
  if site.form != .run then return false
  let f ← c.base.source.fn? site.fn
  let pos ← site.positions[k.index]?
  let info ← posInfo f pos
  return c.wholeCall site.fn info.stmt

def writes (m : Machine SourcePt) (who : StrandId) (root : Root) : Bool :=
  m.trace.toList.any fun e => e.strand == who && match e.kind with
    | .access a => a.kind == .write && a.place.root == root
    | _ => false

/-- With both sites taken, the assignment writes its own copy and
the inner join writes its starter's copy. The call writes the array.
Only the outer join sends the mark to the original binding. -/
def checkLayers (c : SiteCode) (m : Machine SourcePt) : Bool :=
  let mark := Root.binding ([], 0) (binderName "s" [1])
  let arr := Root.binding ([], 0) (binderName "a" [0])
  -- The two declarations also launch from the root strand.
  let iterations := m.members.filter fun (_, k) =>
    k.origin.isEmpty && m.launches.any fun (key, pt) =>
      key == (k.origin, k.site) && (c.siteAt pt).any fun site =>
        site.form == .loop && site.first == [2]
  iterations.length == 2 && writes m [] mark && iterations.all fun (y, k) =>
    let children := m.members.filter fun (_, l) => l.origin == y
    let copy := (copyPlace (y, 0) 0).root
    isCall c m k == some false && k.taken && writes m y copy && !writes m y mark &&
      children.length == 2 && children.any (fun (_, l) => l.index == 0) &&
      children.any (fun (_, l) => l.index == 1) && children.all fun (z, l) =>
        let call := l.index == 0
        let target := if call then arr else (copyPlace (z, 0) 0).root
        l.taken && isCall c m l == some call && writes m z target &&
          !writes m z copy && !writes m z mark && ownRootB z target == !call &&
          ownRootB y target == !call

#eval show IO Unit from do
  let errors := wrong mixed
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c := mixed.code
  let start := Machine.start c
  for pick in picks do
    let some (_, _, m) := along c taking.unordered pick (fun _ => true) [] fuel true [] start
      | throw <| IO.userError "nested call ran out of steps"
    unless checkLayers c m do
      let events := m.trace.toList.filterMap fun e => match e.kind with
        | .access a => if a.writes then some (e.strand, a.place.root) else none
        | _ => none
      throw <| IO.userError s!"unexpected nested writes {reprStr events}"

end MemberProbe.CopyCases
