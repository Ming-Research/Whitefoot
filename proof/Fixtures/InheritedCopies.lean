import Fixtures.MemberCopies
import Whitefoot.StatementCover

/-! # A call that accumulates an outer cell beside another call [PAR-1, PAR-4]

Each iteration adds to `s` through `add` and writes its element through `put`.
[PAR-4] permits the loop, reading the body of `add`. The two calls access disjoint
places, so [PAR-1] permits them too, and `s` is no cell of theirs. With both sites
taken, `add` writes the copy of the iteration that launched it, through the
redirection that iteration has. No entry of the inner launch names the copy. The
entry of `add` covers the access once it is read as one of the cell. -/

namespace MemberProbe.InheritedCopies

open Kernel DerivedSites CopyCases

def addFn : List String :=
  ["fn add(p: &u64, v: u64) -> result: unit writes(p) {", "  set p^ = p^ +wrap v;", "  return unit;", "}"]

def nested : Program :=
  { name := "a call that adds to an outer sum beside a call that writes an element"
    source := programOf (addFn ++ putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 10_u64;"] ++ times 2 ["    add(p: &s, v: i);", "    put(s: &a[i], v: i);"] ++
      ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 11)]
    among := [([2], 1, .loop), ([2, 0, 0], 2, .run)] }

/-- Check the actor's redirection and the starter's entry at the same access. -/
def hits (starter actor : Strand SourcePt) (cell actual : Place) : Bool :=
  cell.outsideCopies && cell.redirectBy actor.reach.redirect == actual &&
    starter.redirect.any fun entry => entry.1.covers cell

theorem hits_excludes_apart {m : Machine SourcePt} {s : StrandId} {starter actor : Strand SourcePt}
    {cell actual : Place} (look : m.strand? s = some actor) (hit : hits starter actor cell actual = true) :
    ¬ CallProof.InheritedApart m starter s actual := by
  simp only [hits, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hit
  obtain ⟨⟨plain, eq⟩, entry, mem, covers⟩ := hit
  exact fun apart => apart actor look cell plain eq.symm entry mem covers

/-- A write of a taken whole-call member that lands in a copy the member does
not own: whether the redirection of the starter has the cell the write names,
whether the launch lists the place of the copy, whether it lists the cell, and
whether it lists the cell for the other member. -/
structure Inherited where
  starterHasCell : Bool
  listsCopy : Bool
  listsCell : Bool
  otherListsCell : Bool
  deriving Repr, BEq

structure Sample where
  seen : Inherited
  cell : Place
  actual : Place
  viaStarter : Place
  deriving Repr

def inherited (c : Started SiteCode) (steps : List Turn) (m : Machine SourcePt) : List Sample :=
  steps.flatMap fun t => (stepAccesses t.pre t.post).flatMap fun (s, a) =>
    m.members.filterMap fun (y, k) => do
      guard (a.kind == .write && k.taken && y.isPrefixOf s && isCall c.code m k == some true)
      guard (!a.place.outsideCopies && !ownRootB y a.place.root)
      let (launch, g) ← starts steps y k
      let starter ← launch.pre.strand? launch.who
      let actor ← t.pre.strand? s
      let cell := t.pre.standsFor a.place
      let other ← m.members.find? fun (_, l) => l.origin == k.origin && l.site == k.site && l.index != k.index
      let lists := fun y k a => checkedWrite c taking.unordered m launch.pre launch.post g y k a
      let seen : Inherited :=
        { starterHasCell := hits starter actor cell a.place
          listsCopy := lists y k a
          listsCell := lists y k (t.pre.asCell a)
          otherListsCell := lists other.1 other.2 (t.pre.asCell a) }
      return ⟨seen, cell, a.place, cell.redirectBy starter.reach.redirect⟩

/-- Matching just the original would also accept exchanging the two copies. -/
def paired (a b : Sample) : Bool :=
  a.cell == b.cell && a.viaStarter == a.actual && b.viaStarter == b.actual &&
    !a.actual.overlaps b.actual && a.actual.overlaps a.viaStarter && b.actual.overlaps b.viaStarter &&
    a.viaStarter != b.actual && b.viaStarter != a.actual

/-- The writes of `inherited` on each schedule. -/
def observed (p : Program) : Except String (List (List Inherited)) := do
  unless (wrong p).isEmpty do throw (reprStr (wrong p))
  let c : Started SiteCode := ⟨p.code, {}, EntryStart.formed_empty⟩
  picks.mapM fun pick => do
    let some steps := traceOf c pick fuel (Machine.start c) | throw "out of steps"
    let some last := steps.getLast? | throw "no step"
    let samples := inherited c steps last.post
    if let [a, b] := samples then
      unless paired a b do throw (reprStr samples)
    return samples.map Sample.seen

/-- Each of the two iterations makes one such write. -/
def expected : List (List Inherited) :=
  picks.map fun _ => List.replicate 2 { starterHasCell := true, listsCopy := false, listsCell := true, otherListsCell := false }

#eval show IO Unit from do
  match observed nested with
  | .error e => throw <| IO.userError e
  | .ok found => unless found == expected do throw <| IO.userError (reprStr found)

-- The control writes an array element beside a mark of the outer cell.
#eval show IO Unit from do
  match observed mixed with
  | .error e => throw <| IO.userError e
  | .ok found => unless found == (picks.map fun _ => []) do throw <| IO.userError (reprStr found)

end MemberProbe.InheritedCopies
