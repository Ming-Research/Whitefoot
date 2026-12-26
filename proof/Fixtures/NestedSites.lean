import Fixtures.DerivedSites

/-! # Sites inside sites

The members of a site inside a member of another begin with what the outer one's
launch and they themselves establish, and not with what an earlier member of the
inner site does [PAR-1]. Where an outer site is permitted by what the inner
members lose, the outer one is granted and the inner one is not (`fits`). Each
program that shows this stands beside one in which nothing is lost, and both are
granted. The programs are those of the compiler's tests of the same rule
(`kernel_permission/resting.rs`, `alone.rs`), over arrays. -/

namespace NestedSites

open Kernel DerivedSites

/-- `name` returns its argument, where `test` holds of it. -/
def returning (name test : String) (states : List String) : List String :=
  [s!"fn {name}(value: u64) -> result: u64 pure contract \{"] ++ states.map ("  ensures " ++ · ++ ";") ++
    ["} {", "  loop {", s!"    if {test} \{", "      return value;", "    }", "  }", "}"]

/-- Each iteration writes the first of its own four elements, and reads, in a
loop inside it, the element `at` after that of its own four. That `at` is below
four its call says where `limit` is four, and else only the inner loop's invariant,
which the inner iterations before it establish. The bounds come from calls and
from requirements, not from branches: the inner loop's invariant is derived for
each member that holds the loop, and of the facts that hold in one branch only the
derivation tries each case. -/
def spread (clause : List String) (limit : Nat) : Source :=
  programOf (returning "small" "value < 4_u64" ["result == value", "result < 4_u64"] ++
    returning "capped" s!"value < {limit}_u64" ["result == value", s!"result < {limit}_u64"] ++
    ["fn spread(count: u64, steps: u64, seen: &Array<u64, 8>, out: &Array<u64, 68>) -> result: unit " ++
      "reads(seen), writes(out) contract {",
    "  requires count <= 16_u64;", "  requires steps <= 8_u64;", "  requires 1_u64 <= steps;",
    "  requires seen^[0_u64] < 4_u64;", "} {"] ++ clause ++ ["    let base = k * 4_u64;",
    "    set out^[base] = k;", "    for (", "      j in 1_u64..steps,",
    "      invariant forall low(x in 0_u64..j): seen^[x] < 4_u64", "    ) {", "      let before = j - 1_u64;",
    "      let seat = seen^[before];", "      let at = capped(value: seat);", "      let p = base + at;",
    "      let v = out^[p];", "      let next = seen^[j];", "      let near = small(value: next);", "    }", "  }",
    "  return unit;", "}"])

def counted : List String := ["  for (k in 0_u64..count) {"]
def certified : List String := ["  for (", "    k in 0_u64..count,", "    apart(a, b) {", "    }", "  ) {"]

/-- Two conditionals write the elements `x` and `y`, each after a call. Either
call separates the two writes, and without both nothing does but `clause`. -/
def belowAbove (clause : List String) : Source :=
  programOf (returning "below" "value < 10_u64" ["result == value", "result < 10_u64"] ++
    returning "above" "10_u64 < value" ["result == value", "10_u64 < result"] ++
    ["fn alone(cells: &Array<u64, 64>, x: u64, y: u64, f: u64, g: u64) -> result: unit writes(cells) contract {",
      "  requires x <= 10_u64;", "  requires 10_u64 <= y;", "  requires y < 64_u64;"] ++ clause ++
    ["} {", "  if f == 1_u64 {", "    let a = below(value: x);", "    set cells^[x] = 1_u64;", "  }",
      "  if g == 1_u64 {", "    let b = above(value: y);", "    set cells^[y] = 2_u64;", "  }", "  return unit;", "}"])

/-- Each iteration has the lines `body`, which read the element `x` after a call
that places it past those the iterations write, as `clause` may too. -/
def past (clause body : List String) : Source :=
  programOf (["fn high(k: u64) -> result: unit pure contract {", "  ensures 8_u64 <= k;", "} {", "  if 8_u64 <= k {",
    "    return unit;", "  }", "  loop {", "  }", "}",
    "fn read(a: &Array<u64, 64>, x: u64) -> result: unit writes(a) contract {", "  requires x < 64_u64;"] ++ clause ++
    ["} {", "  for (i in 0_u64..8_u64) {"] ++ body.map ("    " ++ ·) ++ ["  }", "  return unit;", "}"])

/-- The write comes after the call too, so an iteration that writes has the
bound whatever the reading one has. -/
def callFirst : List String := ["high(k: x);", "let v = a^[x];", "set a^[i] = i;"]
/-- Only the read comes after the call. -/
def writeFirst : List String :=
  ["let u = i;", "set a^[u] = u;", "set u = x;", "high(k: u);", "let v = a^[x];"]
def bound : List String := ["  requires 8_u64 <= x;"]

/-- The run inside the inner loop, which takes nothing from either. -/
def inside : Listed := ([0, 0, 2, 0, 4], 2, .run)

def expected : List (String × Source × List Listed) := [
  ("an outer loop that rests on its inner loop's invariant", spread counted 8, [([0], 1, .loop), inside]),
  ("one that a call in the inner loop separates", spread counted 4,
    [([0], 1, .loop), ([0, 0, 2], 1, .loop), inside]),
  ("a certified loop that rests on its inner loop's invariant", spread certified 8,
    [([0], 1, .certified), inside]),
  ("one that a call in the inner loop separates", spread certified 4,
    [([0], 1, .certified), ([0, 0, 2], 1, .loop), inside]),
  ("two runs that together take the separation of the run around them", belowAbove [],
    [([0], 2, .run), ([0, 0, 0], 2, .run)]),
  ("the same where a requirement separates it", belowAbove ["  requires x < y;"],
    [([0], 2, .run), ([0, 0, 0], 2, .run), ([1, 0, 0], 2, .run)]),
  ("a loop that rests on what the first statement of a run inside it ensures", past [] writeFirst,
    [([0], 1, .loop)]),
  ("the same where a requirement says so", past bound writeFirst, [([0], 1, .loop), ([0, 0, 3], 2, .run)]),
  ("a loop whose iterations each write after that statement", past [] callFirst,
    [([0], 1, .loop), ([0, 0, 0], 2, .run)]),
  ("the same where a requirement says so", past bound callFirst, [([0], 1, .loop), ([0, 0, 0], 3, .run)])]

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, sites) =>
    let got := derived src
    if got == sites then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- Whether the granted sites are each still permitted with those inside them,
which is what the grant of an inner one asks. -/
def keptAll (src : Source) : Bool := (sitesOf secondCaseParams src).all (sitePermitted secondCaseParams src)

#guard keptAll (belowAbove [])
-- The refused one of the two runs would take the permission of the run around
-- them, which is permitted with either alone.
#guard (sitesOf secondCaseParams (belowAbove [])).any fun s => s.count == 2 && s.outer.isEmpty &&
  let first := [SoloMember.statement [0] [0]]
  let second := [SoloMember.statement [0] [1]]
  let inFirst := [0, 1].map fun k => first ++ [SoloMember.statement [0, 0, 0] [0, 0, k]]
  let inSecond := [0, 1].map fun k => second ++ [SoloMember.statement [1, 0, 0] [1, 0, k]]
  let permitted := fun inner => sitePermitted secondCaseParams (belowAbove []) { s with inner }
  permitted inFirst && permitted inSecond && !permitted (inFirst ++ inSecond)

end NestedSites
