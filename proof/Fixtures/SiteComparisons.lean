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

/-! ## What the state of two leaves out

`mergeSide` keeps the launch's roots, names and carried forms, and leaves each
member's own out. A form or a version that is left out may cost an answer and
never gives one: what the state of two says apart, it says with the roots, names
and forms of either member in it too. -/

/-- The state `st` of two members with what `mergeSide` left out of one of them,
whose state `here` is: its roots, each at the version the member has it at, its
names and its carried forms. -/
def withOwn {src : Source} (names : String → Option String) (second : Bool) (launch here st : State (siteStateSetting src)) :
    State (siteStateSetting src) :=
  let given := launch.roots.map (·.1) ++ launch.nodeRoots
  let root := fun (r : String) => if given.contains r then r else sideTag second ++ r
  let st := here.roots.foldl (init := st) fun st (r, ver) => ((names ver).map (st.setRoot (root r))).getD st
  let own := here.names.filterMap fun (x, r) =>
    if launch.names.contains (x, r) then none else some (sideTag second ++ x, root r)
  let forms := here.carried.filter fun c => !launch.carried.any (·.id == c.id)
  let st := forms.foldl (init := st) fun st c =>
    st.carry (sideTag second ++ c.id) (c.rel.substMany (c.rel.names.filterMap fun x => (names x).map fun y => (x, .name y)))
  { st with names := st.names ++ own }

/-- The relations OWN-7's judgment may ask of the offsets of two places. -/
def asked (p q : SitePlace) : List Rel :=
  (List.range p.offsets.length).flatMap fun i => (List.range q.offsets.length).flatMap fun j =>
    let a : Sym := .at (2 * i)
    let b : Sym := .at (2 * j + 1)
    ([.ne a b, .lt a b, .lt b a] : List (Query String)).filterMap (questionRel p q)

/-- The relations that one state gives and another does not. -/
def onlyFirst {src : Source} (st st' : State (siteStateSetting src)) (rels : List Rel) : List Rel :=
  rels.filter fun r => siteDerives src st (.entails [] (.rel r)) && !siteDerives src st' (.entails [] (.rel r))

/-- For two places of two members and one order of them, three numbers for each
member: the relations their state gives and does not give with what was left out
of the member; the roots, names and forms left out; and, as a control, the first
number again where the state is told besides that the first offsets differ. -/
def leftOut {src : Source} (R : SoloReader src) (p q : SitePlace) (lower : Bool) :
    Option (List (Nat × Nat × Nat)) := do
  let m ← pairMerged R true p q
  let s ← sitePairOf src p q
  let launch ← (← R (s.key false)).launch.get
  let st := m.ordered lower
  let told := match offsetTerm p q (.at 0), offsetTerm p q (.at 1) with
    | some a, some b => st.addFact "%told" [] (.rel (.cmp .ne a b)) .row
    | _, _ => st
  [false, true].mapM fun second => do
    let x := if second then q else p
    let here ← (← R (s.key second)).states.get.lookup x.point
    let more := withOwn (m.names second) second launch.1 here st
    guard more.WellFormed
    let added := (more.roots.length - st.roots.length) + (more.names.length - st.names.length) +
      (more.carried.length - st.carried.length)
    return ((onlyFirst st more (asked p q)).length, added, (onlyFirst told more (asked p q)).length)

/-- Every two places that the certified loops of a source access and one of them
writes. -/
def compared (src : Source) : List (SitePlace × SitePlace) :=
  (certifiedOf src).flatMap fun l => ((l.view secondCaseParams src).map fun v =>
    let places := v.iteration.accesses.filterMap fun a => if a.own then none else a.place.map (a.use.writes, ·)
    places.flatMap fun (w, p) => places.filterMap fun (w', q) => if w || w' then some (p, q) else none).getD []

#eval show IO Unit from do
  let programs := [
    ("a value two branches give", fill [] (chosen ["  set c = i;"] sum ++ guarded "c")),
    ("one that is another in a case", fill [] (chosen ["  set c = 1_u64;"] ["  set c = 4_u64;"] ++ evens)),
    ("a reference the member forms",
      fill [] ["let k = i - i;", "let r = &a^[k];", "if i == 1_u64 {", "  set r^ = i;", "}"])]
  let problems := programs.flatMap fun (what, src) =>
    let pairs := compared src
    let table := readTable secondCaseParams src (pairs.map (·.1.key)).eraseDups
    let got := pairs.flatMap fun (p, q) => [false, true].map (leftOut (table.look secondCaseParams src) p q)
    let rows := (got.filterMap id).flatten
    (if got.isEmpty || got.any (·.isNone) then [s!"{what}: a state is not formed"] else []) ++
      (if rows.all (·.1 == 0) then [] else [s!"{what}: the state says more than with what it leaves out"]) ++
      (if rows.any (·.2.1 > 0) then [] else [s!"{what}: nothing is left out"]) ++
      if what != "one that is another in a case" || rows.any (·.2.2 > 0) then []
      else [s!"{what}: a fact that is not the members' is not seen"]
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

#eval show IO Unit from do
  let unformed := expected.filterMap fun (what, src, _) =>
    if statesFormed src then none else some s!"{what}: a state of two accesses is not formed"
  let problems := differing expected ++ unformed
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteComparisons
