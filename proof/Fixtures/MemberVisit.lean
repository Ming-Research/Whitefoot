import Fixtures.MemberProbe.Programs
import Fixtures.PreviousVisit

/-! # Visits to a statement that enter an inner site or stay

Each control launches a member, follows its visits (`MemberVisit.stages`) and
compares every arrival with what is written here: whether a member of an inner
site made it, and what it read of the offsets. A visit found is one of the
definition (`stages_sound`). -/

namespace MemberVisitControls

open Kernel Kernel.MemberVisit DerivedSites MemberProbe

/-- Whether another strand than the member's own arrived, and what it read. -/
abbrev Arrival := Bool × List (Option Nat)

structure Case where
  name : String
  lines : List String
  fn : String := "main"
  /-- The statement to arrive at. -/
  here : SPos
  /-- Which member of the launched site to follow, the first that has the
  statement if none is given. -/
  index : Option Nat := none
  /-- How many offsets the followed place of the statement has. -/
  offsets : Nat := 0
  /-- A parameter to read at the statement beside them. -/
  parameter : Option Nat := none
  env : Env := MemberProbe.taking.unordered
  expected : List Arrival

/-- A launched member, the ledger after its birth and a place of the
statement. -/
structure Birth where
  child : StrandId
  start : Machine SourcePt
  ledger : Ledger
  place : SitePlace

/-- Run to the first launch of a member whose view has a place of the
statement. -/
def birth (c : Started SiteCode) (x : Case) : Nat → Ledger → Machine SourcePt → Option Birth
  | 0, _, _ => none
  | n + 1, L, m => do
    let (s, u) ← m.strands.findSome? fun st => (stepBy c x.env m st.id).map (st.id, ·)
    let after := L.step c.code m (.strand s) u
    let found := (rowFrame? m (.strand s)).bind fun f => u.members.findSome? fun (y, k) =>
      if f.point.fn == x.fn && k.taken && !m.members.contains (y, k) && x.index.all (· == k.index) then
        ((c.code.launchView f.point).member k.index).accesses.findSome? fun a =>
          (a.place.filter fun q => q.fn == x.fn && q.here == x.here && q.offsets.length == x.offsets).map
            fun q => { child := y, start := u, ledger := after, place := q }
      else none
    found.or (birth c x n after u)

def read (c : Started SiteCode) (os : List SiteOffset) (a : Stage) : List (Option Nat) :=
  os.zipIdx.map fun (o, i) =>
    memberOffset c.code.base.params c.code.base.source a.machine a.ledger a.strand a.seen i o

/-- The arrivals at the statement. `own` is the test asked of a strand that
launches an inner site. -/
def arrivals (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (x : Case) (os : List SiteOffset)
    (regions : List SPos) (b : Birth) : List Arrival :=
  let first : Stage := ⟨b.child, b.start, seenAt b.child x.fn os b.start [], b.ledger⟩
  ((stages own c x.env x.fn os regions 200 first).filterMap fun a =>
    if standsAt a.strand x.fn x.here a.machine then some (a.strand != b.child, read c os a) else none).eraseDups

/-- What `PreviousVisit.Value` takes of the member's own run. -/
def present (c : Started SiteCode) (x : Case) (os : List SiteOffset) (b : Birth) : List (List (Option Nat)) :=
  ((stages (fun _ _ => false) c x.env x.fn os [] 200 ⟨b.child, b.start, [], b.ledger⟩).filterMap fun a =>
    if PreviousVisit.standsAt a.strand x.fn x.here a.machine then some (os.map (PreviousVisit.offsetAt a.strand x.fn a.machine)) else none).eraseDups

/-- The code, the birth, the offsets to read and the inner regions. -/
def opened (x : Case) : Except String (Started SiteCode × Birth × List SiteOffset) := do
  let c : Started SiteCode := ⟨siteCodeOf (codeOf (programOf x.lines)), {}, EntryStart.formed_empty⟩
  let some b := birth c x 200 {} (Machine.start c) |
    throw s!"{x.name}: no launch, sites={reprStr c.code.sites}"
  let named := (c.code.base.source.fn? x.fn).bind fun f => x.parameter.bind fun i => f.params[i]?
  return (c, b, b.place.offsets ++ (named.map fun r => SiteOffset.value r x.here).toList)

def sameArrivals (xs ys : List Arrival) : Bool := xs.all ys.contains && ys.all xs.contains

def wrong (x : Case) : Except String Unit := do
  let (c, b, os) ← opened x
  let found := arrivals ownStatements c x os b.place.nestedRegions b
  unless sameArrivals found x.expected do
    throw s!"{x.name}: arrivals {found}, inner regions {b.place.nestedRegions}, child {b.child}"

/-! ## The programs -/

/-- `spin` never returns, or does. -/
def helpers (returns : Bool) : List String :=
  ["fn spin() -> result: unit pure {"] ++ (if returns then ["  return unit;"] else ["  loop {", "  }"]) ++ ["}", ""] ++
    putFn ++ [""]

def mainOf (body : List String) : List String :=
  ["fn main() -> result: unit pure {"] ++ body ++ ["  return unit;", "}"]

/-- An outer run whose first member is a conditional with an inner run. -/
def branch (returns : Bool) : List String :=
  helpers returns ++ mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  if 0_u64 < 1_u64 {", "    spin();",
    "    put(s: &x, v: 1_u64);", "  } else {", "    let z = 0_u64;", "  }", "  put(s: &y, v: 2_u64);"]

/-- The last write of the conditional comes after the inner run has joined. -/
def joined : List String :=
  helpers true ++ mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  if 0_u64 < 1_u64 {", "    spin();",
    "    put(s: &x, v: 1_u64);", "    put(s: &x, v: 3_u64);", "  } else {", "    let z = 0_u64;", "  }",
    "  put(s: &y, v: 2_u64);"]

/-- The inner run writes at an index that the conditional computes. -/
def computed : List String :=
  helpers true ++ mainOf [array "a" 3, array "b" 3, "  let y = 0_u64;", "  if 0_u64 < 1_u64 {", "    let k = 1_u64;",
    "    put(s: &a[k], v: 1_u64);", "    put(s: &b[k], v: 2_u64);", "  } else {", "    let z = 0_u64;", "  }",
    "  put(s: &y, v: 2_u64);"]

/-- Each iteration has an inner run that writes at the iteration's index. -/
def iterations (returns : Bool) : List String :=
  helpers returns ++ mainOf ([array "a" 2] ++ times 2 ["    spin();", "    put(s: &a[i], v: i);"])

def walking (body : List String) : List String :=
  helpers true ++ ["fn walk(p: &u64, n: u64) -> result: unit writes(p) {"] ++ body ++ ["  return unit;", "}", ""] ++
    mainOf ["  let x = 0_u64;", "  walk(p: &x, n: 2_u64);"]

/-- The recursive call is the first member itself. -/
def flat : Case :=
  { name := "flat recursion", fn := "walk", here := [3], parameter := some 1, expected := [(false, [some 2])]
    lines := walking ["  let y = 0_u64;", "  if n == 0_u64 {", "    return unit;", "  }", "  let m = n - 1_u64;",
      "  walk(p: p, n: m);", "  put(s: &y, v: n);"] }

/-- The recursive call is a member inside a member. -/
def nested : Case :=
  { name := "nested recursion", fn := "walk", here := [2, 0, 2], parameter := some 1
    expected := [(false, [some 2]), (true, [some 2])]
    lines := walking ["  let w = 0_u64;", "  let y = 0_u64;", "  if 0_u64 < n {", "    let m = n - 1_u64;",
      "    walk(p: p, n: m);", "    put(s: &w, v: n);", "  } else {", "    let z = 0_u64;", "  }",
      "  put(s: &y, v: 2_u64);"] }

def takenWhere (f : StrandId → Bool) : Env := { MemberProbe.taking.unordered with overlap := fun s _ => f s }

def programs : List Case := [
  flat, nested,
  { name := "a sibling that loops", lines := branch false, here := [2, 0, 1], expected := [(true, [])] },
  { name := "a sibling that returns", lines := branch true, here := [2, 0, 1], expected := [(false, []), (true, [])] },
  { name := "the inner site in order", lines := branch true, here := [2, 0, 1], env := takenWhere (· == [])
    expected := [(false, [])] },
  { name := "the inner site in order after a loop", lines := branch false, here := [2, 0, 1]
    env := takenWhere (· == []), expected := [] },
  { name := "the outer site in order", lines := branch false, here := [2, 0, 1], env := takenWhere (· != [])
    expected := [(false, [])] },
  { name := "after the inner join", lines := joined, here := [2, 0, 2], expected := [(false, [])] },
  { name := "an index the member computes", lines := computed, here := [3, 0, 1], offsets := 1
    expected := [(false, [some 1]), (true, [some 1])] },
  { name := "the first iteration", lines := iterations true, here := [1, 0, 1], index := some 0, offsets := 1
    expected := [(false, [some 0]), (true, [some 0])] },
  { name := "the second iteration", lines := iterations true, here := [1, 0, 1], index := some 1, offsets := 1
    expected := [(false, [some 1]), (true, [some 1])] },
  { name := "the second iteration beside a loop", lines := iterations false, here := [1, 0, 1], index := some 1
    offsets := 1, expected := [(true, [some 1])] }]

#eval show IO Unit from do
  let failures := programs.filterMap fun x => match wrong x with
    | .error why => some why
    | .ok _ => none
  unless failures.isEmpty do throw <| IO.userError ("\n".intercalate failures)

/-- A visit takes no value of a deeper activation at the same statement.
`PreviousVisit.Value` takes one where the member itself is the recursive call. An entry
that does not ask that the launching strand is in the member's own statements
takes one where the call is a member inside the member. An entry by the region of
the sibling does not reach the statement. -/
def refused : Except String Unit := do
  let (c, b, os) ← opened flat
  let old := present c flat os b
  unless old.contains [some 1] do throw s!"{flat.name}: the member's own run reads {old}"
  let (c, b, os) ← opened nested
  let loose := arrivals (fun y u => (u.strand? y).isSome) c nested os b.place.nestedRegions b
  unless loose.contains (true, [some 1]) do throw s!"without the test of the launching strand: {loose}"
  let beside := arrivals ownStatements c nested os [[2, 0, 1]] b
  unless beside == [(false, [some 2])] do throw s!"entering the sibling's region: {beside}"

#eval show IO Unit from do
  if let .error why := refused then throw <| IO.userError why

end MemberVisitControls
