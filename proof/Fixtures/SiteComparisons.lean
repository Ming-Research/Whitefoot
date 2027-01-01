import Fixtures.CertificatePrograms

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

/-- The row writes the whole array. A certificate counts no accumulation
through a call [PAR-3], so the two-iteration control has a definite verdict. -/
def replaceWhere (test : String) : Source :=
  fill [] (where_ test ["  let seen = a^[0_u64];", "  replace(dst: a, v: seen);"])
    (before := ["fn replace(dst: &Array<u64, 64>, v: u64) -> result: unit writes(dst) {",
      "  set dst^ = array_filled::<u64, 64>(value: v);", "  return unit;", "}"])

-- The permission needs the declared boundary too. An array of words has
-- no one-word cell, but the same length alone says nothing about its elements.
#guard boundaryNodesOf (replaceWhere "i == 1_u64") "replace" == []
#guard !boundaryFree (replaceWhere "i == 1_u64") ["Array", "<", "DecisionCell", ",", "64", ">"]
#guard !boundaryFree (replaceWhere "i == 1_u64") ["DecisionCell"]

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
  ("the same computed element written by two iterations",
    fill [] ["let k = i - i;", "let r = &a^[k];", "if i < 2_u64 {", "  set r^ = i;", "}"],
    [("PAR-3: write a[k], write a[k]", false)]),
  ("a binding declared outside, written in a branch one iteration takes",
    fill [] (where_ "i == 1_u64" ["  set s = i;"]) (first := ["  let s = 0_u64;"]), [("holds", true)]),
  ("the same in a branch two iterations take",
    fill [] (where_ "i < 2_u64" ["  set s = i;"]) (first := ["  let s = 0_u64;"]), [("PAR-3: write s, write s", false)]),
  ("a whole array written in a branch one iteration takes, beside a read of one element there",
    fill [] (where_ "i == 1_u64" ["  let seen = c[0_u64];", "  set c = array_filled::<u64, 64>(value: seen);"])
      (first := outer), [("holds", true)]),
  ("a call replacing the whole array after reading an element", replaceWhere "i == 1_u64", [("holds", true)]),
  ("the same call in two iterations", replaceWhere "i < 2_u64", [("PAR-3: read a[0], write a", false)])]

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

/-- For each member, count the answers lost on restoring its roots, names and
forms and count what was restored. As a control, check whether assuming the
first offsets differ gives an answer the restored state cannot give. Offset
names denote bindings, so the premise goes through the same lookup as the goal. -/
def leftOut {src : Source} (R : SoloReader src) (p q : SitePlace) (lower : Bool) :
    Option (List (Nat × Nat × Bool)) := do
  let m ← pairMerged R true p q
  let s ← sitePairOf src p q
  let launch ← (← R (s.key false)).launch.get
  let st := m.ordered lower
  let proved := (asked p q).filter fun r => siteDerives src st (.entails [] (.rel r))
  let control := questionRel p q (.ne (.at 0) (.at 1))
  [false, true].mapM fun second => do
    let x := if second then q else p
    let here ← (← R (s.key second)).states.get.lookup x.point
    let more := withOwn (m.names second) second launch.1 here st
    guard more.WellFormed
    let added := (more.roots.length - st.roots.length) + (more.names.length - st.names.length) +
      (more.carried.length - st.carried.length)
    let lost := proved.filter fun r => !siteDerives src more (.entails [] (.rel r))
    let detected := control.any fun r => !siteDerives src more (.entails [] (.rel r)) &&
      siteDerives src st (.entails [.rel r] (.rel r))
    return (lost.length, added, detected)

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
      if what != "one that is another in a case" || rows.any (·.2.2) then []
      else [s!"{what}: a fact that is not the members' is not seen"]
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

#eval show IO Unit from do
  let unformed := expected.filterMap fun (what, src, _) =>
    if statesFormed src then none else some s!"{what}: a state of two accesses is not formed"
  let problems := differing expected ++ unformed
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-! ## Conditional results on each side [OP-17, DER-1, PAR-2]

The two iterations share the divisor. Each has its own dividend n and only
iteration zero runs the rows. Probe the merged state directly so an answer
on the other side cannot hide a missing or unconditional fact. -/

def memberRows (src : Source) (related discard : Bool) : Option (SitePair.Merged (siteStateSetting src)) := do
  let ty := MT.owned (.int 64 false)
  let initial : SiteState src := {}
  let start := siteActs initial [.own "d" ty, .own "i" ty]
  let start := start.addFact "positive" [] (.rel (rLe (tK 1) (.name "d"))) .entry
  let start := start.addFact "limit" [] (.rel (rLe (.name "d") (tK 16))) .entry
  let start := start.addFact "two" [] (.rel (rLe (.name "i") (tK 1))) .header
  let launch := start.declare "index" "index" "i" "iv"
  let fork := siteAct launch (.own "n" ty)
  let fork := fork.addFact "bound" [] (.rel (rLt (.name "n") (.mul (tK 4) (.name "d")))) .branch
  let fork := fork.declare "out" "out" "n" "initial out"
  let left := fork.addFact "zero" [] (.rel (rEq (.name "i") (tK 0))) .branch
  let right := fork.addFact "one" [] (.rel (rEq (.name "i") (tK 1))) .branch
  let left := if related then
      siteActs left [.lit "three" (.int 64 false 3) ty, .row "r" "%" ["n", "three"] ty,
        .row "q" "/" ["n", "three"] ty]
    else siteAct left (.row "q" "/" ["n", "d"] ty)
  let left := left.write "out" [] (.value "q") "assigned out"
  let left := if discard then left.addFact "dead" [] (.rel falsumRel) .branch else left
  let here := join (siteStateSetting src) "choice" fork [left, right]
  -- As at an access guarded by out < 64, read the joined version.
  -- DER-1 opens a choice when the problem reaches a joined value.
  let here := here.readInto "observed" "out" []
  let here := here.addFact "access" [] (.rel (rLt (here.termOf "observed") (tK 64))) .branch
  let m := SitePair.merge (launch, some ("i", "iv")) here here
  guard (m.names false "q" != m.names true "q" && m.names false "d" == some "d" &&
    m.names true "d" == some "d")
  return m

def rowAnswers (src : Source) (m : SitePair.Merged (siteStateSetting src)) (related lower second : Bool) :
    Option (Bool × Bool) := do
  let st := m.ordered lower
  guard st.WellFormed
  let st := boundTo st "quot" (← m.names second "q")
  let st := boundTo st "dividend" (← m.names second "n")
  let st ← if related then do
      pure (boundTo st "rem" (← m.names second "r"))
    else some st
  let goal := if related then
      rEq (.add (.name "rem") (.mul (tK 3) (.name "quot"))) (.name "dividend")
    else rLe (.name "quot") (tK 3)
  let ask := fun (s : SiteState src) => siteDerives src s (.entails [] (.rel goal))
  -- The two bounds for division by three also identify its unique
  -- quotient. Remove the remainder equation that references that row,
  -- leaving those bounds and the other member's equation intact.
  let without := st.facts.filter fun f =>
    !(f.id.startsWith (sideTag second) && (if related then
      f.stated matches .rel (.cmp .eq _ (.sub _ (.mul _ (.row "/" ..))))
      else (rowFamily f).isSome))
  guard (without.length + 1 == st.facts.length)
  -- The successful quotient comparison needs a concrete instance
  -- of this side's conditional row, with no change of route.
  if !related && second == lower then
    let family ← st.facts.find? fun f => f.id.startsWith (sideTag second) && (rowFamily f).isSome
    let selected ← rowProblem st (.entails [] (.rel goal))
    guard (!selected.facts.any fun f => f.id == family.id)
    guard (selected.facts.any fun f =>
      f.id.startsWith (family.id ++ " at ") && f.cond == family.cond && f.route == family.route &&
        f.source == .row && (match f.stated with
          | .range c => c.binders.isEmpty
          | _ => false))
  return (ask st, ask { st with facts := without })

#eval show IO Unit from do
  let src := fill [] []
  let mut problems := []
  for related in [false, true] do
    let some m := memberRows src related false | throw <| IO.userError "member row names"
    for lower in [false, true] do
      for second in [false, true] do
        let got := rowAnswers src m related lower second
        unless got == some (second == lower, false) do
          problems := s!"related={related} lower={lower} second={second} got {reprStr got}" :: problems
    let some dead := memberRows src related true | throw <| IO.userError "discarded row names"
    unless dead.state.facts.all (fun f => f.source != .row) do
      problems := "a discarded input supplied a row fact" :: problems
  let first := List.range 200
  let second := List.range 256 |>.drop 100
  unless quotientIndices first second == some (List.range 256) &&
      (quotientIndices first (256 :: second)).isNone do
    problems := "DER-2 must count the union of both rounds" :: problems
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteComparisons
