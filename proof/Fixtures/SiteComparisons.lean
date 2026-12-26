import Fixtures.SiteCertificates

/-! # Certificates that rest on the branches taken

Each program holds one loop with a separation certificate, and its verdict is
listed as in `SiteCertificates.lean`. What separates two iterations here is what
each has established where it makes its access: the value an offset has in either
case of a branch, or the conditions of the branches the access lies in [PAR-1].
Each stands beside one that differs in a line and does not separate them. The
state two accesses are compared in (`pairMerged`) has to be formed for every two of
each program, in either order of the two iterations. -/

namespace SiteComparisons

open Kernel SiteCertificates

/-- Reads and writes at `c`, which the cases of a branch give. -/
def chosen (first second : List String) : List String :=
  ["let c = 0_u64;", "if i < 10_u64 {"] ++ first ++ ["} else {"] ++ second ++ ["}"]
def sum : List String := ["  let m = i + 0_u64;", "  set c = m;"]
/-- Each iteration writes twice its number and reads at `c`. -/
def evens : List String := ["let e = i * 2_u64;"] ++ guarded "e" ++ ["if c < 64_u64 {", "  let seen = a^[c];", "}"]
/-- `same` returns its argument. -/
def same : List String :=
  ["fn same(k: u64) -> result: u64 pure contract {", "  ensures result == k;", "} {", "  return k;", "}"]
/-- The lines `body` where `test` holds. -/
def where_ (test : String) (body : List String) : List String := ["if " ++ test ++ " {"] ++ body ++ ["}"]

/-- The binder's element of a run whose first end the cases of a branch on `x`
give. Each iteration has its own value of that end [STATE-3], so its run is no
other iteration's. -/
def runFrom (x : String) : List String :=
  ["let k = 0_u64;", "if " ++ x ++ " < 10_u64 {", "  set k = 1_u64;", "}", "let q = &c[k..64_u64];",
    "if i < 60_u64 {", "  set q^[i] = i;", "}"]

def expected : List (String × Source × List (String × Bool)) := [
  ("a run from an end that the cases of a branch give", fill [] (runFrom "i") (first := outer),
    [("PAR-3: write c[k][64][i], write c[k][64][i]", false)]),
  ("the same where every iteration takes one case", fill [] (runFrom "words") (first := outer),
    [("PAR-3: write c[k][64][i], write c[k][64][i]", false)]),
  ("an offset that is the binder's by the cases of a branch", fill [] (chosen ["  set c = i;"] sum ++ guarded "c"),
    [("holds", true)]),
  ("the binder's by one sum in both cases", fill [] (chosen sum sum ++ guarded "c"), [("holds", true)]),
  ("the binder's in one case by what a call ensures",
    fill [] (chosen ["  set c = i;"] ["  let m = same(k: i);", "  set c = m;"] ++ guarded "c") (before := same),
    [("holds", true)]),
  ("one of two odd elements beside the even ones",
    fill [] (chosen ["  set c = 1_u64;"] ["  set c = 3_u64;"] ++ evens), [("holds", true)]),
  ("an odd one beside an even one",
    fill [] (chosen ["  set c = 1_u64;"] ["  set c = 4_u64;"] ++ evens), [("PAR-3: write a[e], read a[c]", false)]),
  ("an odd element that one case computes beside the even ones",
    fill [] (chosen ["  set c = 1_u64;"] ["  let d = words * 2_u64;", "  let m = d + 1_u64;", "  set c = m;"] ++ evens),
    [("holds", true)]),
  ("an element a reference was formed for before a branch and an inner loop",
    fill [] ["let k = i + 1_u64;", "if k < 64_u64 {", "  let r = &a^[k];", "  set k = 0_u64;", "  if i == 3_u64 {",
      "    set k = 1_u64;", "  }", "  for (q in 0_u64..2_u64) {", "    set r^ = i;", "  }", "}"], [("holds", true)]),
  ("one element written in a branch one iteration takes", fill [] (where_ "i == 1_u64" ["  set a^[0_u64] = i;"]),
    [("holds", true)]),
  ("the same in a branch two iterations take", fill [] (where_ "i < 2_u64" ["  set a^[0_u64] = i;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("one element through a reference formed before the branch",
    fill [] ("let r = &a^[0_u64];" :: where_ "i == 1_u64" ["  set r^ = i;"]), [("holds", true)]),
  ("the same in a branch two iterations take",
    fill [] ("let r = &a^[0_u64];" :: where_ "i < 2_u64" ["  set r^ = i;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("one element of a run formed before the branch",
    fill [] ("let q = &c[0_u64..64_u64];" :: where_ "i == 1_u64" ["  set q^[0_u64] = i;"]) (first := outer),
    [("holds", true)]),
  ("a computed element through a reference formed before the branch",
    fill [] ["let k = i - i;", "let r = &a^[k];", "if i == 1_u64 {", "  set r^ = i;", "}"], [("holds", true)]),
  ("a binding declared outside, written in a branch one iteration takes",
    fill [] (where_ "i == 1_u64" ["  set s = i;"]) (first := ["  let s = 0_u64;"]), [("holds", true)]),
  ("the same in a branch two iterations take",
    fill [] (where_ "i < 2_u64" ["  set s = i;"]) (first := ["  let s = 0_u64;"]), [("PAR-3: write s, write s", false)]),
  ("a whole array written in a branch one iteration takes, beside a read of one element there",
    fill [] (where_ "i == 1_u64" ["  let seen = c[0_u64];", "  set c = array_filled::<u64, 64>(value: seen);"])
      (first := outer), [("holds", true)])]

/-- Whether the state of every two accesses that a certificate's verdict compares
is formed. -/
def statesFormed (src : Source) : Bool :=
  (certifiedOf src).all fun l => (l.view secondCaseParams src).any fun v =>
    let places := v.iteration.accesses.filterMap fun a => if a.own then none else a.place.map (a.use.writes, ·)
    places.all fun (w, p) => places.all fun (w', q) => !(w || w') ||
      (pairMerged (memberReads secondCaseParams src) true p q).any fun m =>
        [false, true].all fun o => (m.ordered o).WellFormed

#eval show IO Unit from do
  let unformed := expected.filterMap fun (what, src, _) =>
    if statesFormed src then none else some s!"{what}: a state of two accesses is not formed"
  let problems := differing expected ++ unformed
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteComparisons
