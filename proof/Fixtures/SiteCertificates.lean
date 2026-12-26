import Whitefoot.SiteViewsFormed

/-! # The certificates of whole programs

Each program holds one loop with a separation certificate. Its verdict
(`CertifiedAt.verdict`) is compared with the one listed: that it holds, the rule
a rejection cites and under [PAR-3] the two accesses it names, or none where
this reading does not form what [PAR-3] judges. "Left out" is listed where it
forms all of that and withholds the verdict for what it leaves out
(`onlyLeftOut`). A holding certificate makes its loop a site unless another of
[PAR-1]'s conditions refuses it. An entry marked #2148 is a limit of the model:
the draft judges its certificate, and this reading gives no verdict. The loop
with the invariant is a site nevertheless, since what separates its iterations
is proved without it, and it can only add facts. The entries marked #2115 are
the same limit for writes that may accumulate.

`rowSites_separate` is the race statement's part on what the judges separate,
of the program whose pair only its step separates. Of its conditions this
program leaves three: that the derivation's answers are true, that what the row
keeps apart is apart, and that references are well formed. -/

namespace SiteCertificates

open Kernel

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `first` stand before the loop, `clause` is one more
line of the contract, and `second` adds a parameter `b` that the row reads. -/
def fill (steps body : List String) (before after first clause : List String := []) (second : Bool := false) :
    Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: &Array<u64, 64>, " ++ (if second then "b: &Array<u64, 64>, " else "") ++
      "words: u64, count: u64) -> result: unit " ++ (if second then "reads(b), " else "") ++ "writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    "    i in 0_u64..count,",
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {"] ++ body.map ("    " ++ ·) ++ [
    "  }",
    "  return unit;",
    "}"] ++ after))))

def row : List String := ["use words times (p + 1_u64 <= q);"]
def guarded (x : String) (r : String := "a") : List String :=
  ["if " ++ x ++ " < 64_u64 {", "  set " ++ r ++ "^[" ++ x ++ "] = i;", "}"]
/-- `r` leads to an array that is no parameter's. -/
def outer : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);", "  let r = &c;"]
/-- `r` leads to the run of all its elements. -/
def run : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);", "  let r = &c[0_u64..64_u64];"]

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

/-- An access as the source writes it: whether it writes, the binding it goes
to and what it indexes that by. -/
def accessText (a : FootAccess SitePlace) : String :=
  let named := fun (x : String) => ((x.splitOn "@").head?).getD x
  let place := match a.place with
    | none => "no place"
    | some p =>
      let root := match p.place.root with
        | .binding x | .refParam x | .constant x | .state x => named x
      let offsets := p.offsets.map fun
        | .lit n => toString n
        | .value x _ | .captured x .. => named x
      root ++ String.join (offsets.map fun o => "[" ++ o ++ "]")
  (if a.use.writes then "write " else "read ") ++ place

/-- The two accesses a [PAR-3] rejection names, the lower iteration's first. -/
def pairNamed (src : Source) (l : CertifiedAt) (r : PermissionRejection) : List String :=
  let accesses := ((l.view secondCaseParams src).map (·.iteration.accesses)).getD []
  accesses.zipIdx.flatMap fun (a, i) => accesses.zipIdx.filterMap fun (b, j) =>
    if r.payload == s!"the accesses {i} and {j} of two iterations are left overlapping: unproved" then
      some (accessText a ++ ", " ++ accessText b)
    else none

/-- Whether everything a verdict needs is formed, and it is withheld only for
what the reading leaves out (`CertifiedAt.leavesOut`). -/
def onlyLeftOut (src : Source) (l : CertifiedAt) : Bool :=
  match memberOf secondCaseParams src l.f l.outer (.iteration l.loop), l.view secondCaseParams src,
      l.judge secondCaseParams src with
  | some (m, true), some v, some _ => m.accesses.all (·.place.isSome) && l.leavesOut secondCaseParams src v
  | _, _, _ => false

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict secondCaseParams src with
      | .unread => if onlyLeftOut src l then "left out" else "none"
      | .holds => "holds"
      | .rejected r => if r.rule == "PAR-3" then "PAR-3: " ++ "; ".intercalate (pairNamed src l r) else r.rule,
     (sitesOf secondCaseParams src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

def expected : List (String × Source × List (String × Bool)) := [
  ("the binder's element", fill [] (guarded "i"), [("holds", true)]),
  ("one element", fill [] ["set a^[0_u64] = i;"], [("PAR-3: write a[0], write a[0]", false)]),
  ("the next iteration's element",
    fill [] ["if i < 64_u64 {", "  set a^[i] = i;", "  let k = i + 1_u64;", "  if k < 64_u64 {",
      "    let seen = a^[k];", "  }", "}"],
    [("PAR-3: read a[k], write a[i]", false)]),
  ("a step where the basis decides", fill ["use (p + 1_u64 <= q);"] (guarded "i"), [("PRF-1", false)]),
  ("a row's first element, by its step", fill row ("let o = words * i;" :: guarded "o"), [("holds", true)]),
  ("the same without the step", fill [] ("let o = words * i;" :: guarded "o"),
    [("PAR-3: write a[o], write a[o]", false)]),
  ("the next row's first element",
    fill row ["let o = words * i;", "if o < 64_u64 {", "  set a^[o] = i;", "  let e = o + words;",
      "  if e < 64_u64 {", "    let seen = a^[e];", "  }", "}"], [("PAR-3: read a[e], write a[o]", false)]),
  ("an iteration that returns",
    fill [] (guarded "i" ++ ["if i == 9_u64 {", "  return unit;", "}"]), [("holds", false)]),
  ("the binder's element after an invariant of the function, a limit of the model (#2148)",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words;"]), [("none", true)]),
  ("an element of one parameter from one of another",
    fill [] ["if i < 64_u64 {", "  let x = b^[i];", "  set a^[i] = x;", "}"] (second := true), [("holds", true)]),
  ("the binder's element through an outer reference",
    fill [] (guarded "i" "r") (first := outer), [("holds", true)]),
  ("one element through the reference", fill [] ["set r^[0_u64] = i;"] (first := outer),
    [("PAR-3: write c[0], write c[0]", false)]),
  ("the binder's element of a run",
    fill [] (guarded "i" "r") (first := run), [("holds", true)]),
  ("one element of a run", fill [] ["set r^[0_u64] = i;"] (first := run),
    [("PAR-3: write c[0][64][0], write c[0][64][0]", false)]),
  ("the binder's element of a run each iteration forms alike",
    fill [] ["let m = 1_u64 + 1_u64;", "let q = &c[m..64_u64];", "if i < 62_u64 {", "  set q^[i] = i;", "}"]
      (first := outer), [("holds", true)]),
  ("one element of runs that start apart",
    fill [] ["if i < 60_u64 {", "  let m = i + 1_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]
      (first := outer), [("PAR-3: write c[m][64][0], write c[m][64][0]", false)]),
  ("a run from an end that the cases of a branch give (#2148)",
    fill [] ["let k = 0_u64;", "if i < 10_u64 {", "  set k = 1_u64;", "}", "let q = &c[k..64_u64];",
      "if i < 60_u64 {", "  set q^[i] = i;", "}"] (first := outer), [("left out", false)]),
  ("one constant written to one element, which may accumulate (#2115)", fill [] ["set a^[0_u64] = 7_u64;"],
    [("left out", false)]),
  ("a sum of a binding declared outside, which may accumulate (#2115)",
    fill [] ["set sum = sum +wrap i;"] (first := ["  let sum = 0_u64;"]), [("left out", false)]),
  ("the same operation with nothing accumulated", fill [] ("let s = i +wrap 1_u64;" :: guarded "i"),
    [("holds", true)]),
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
      (first := outer), [("holds", true)]),
  ("a step that names a range fact (#2148)",
    fill (row ++ ["use small(p);"]) ("let o = words * i;" :: guarded "o")
      (clause := ["  requires forall small(k in 0_u64..count): k < count;"]), [("left out", false)]),
  ("an element no fact bounds", fill [] ["set a^[i] = i;"], [("none", false)])]

/-- The code of the loop that needs its step, with its derived sites. -/
def rowCode : SiteCode :=
  siteCodeOf { source := fill row ("let o = words * i;" :: guarded "o"), params := secondCaseParams }

/-- What the judges separate at the certified loop's launch is apart, given that
the derivation's answers are true (#2088, at the states #1881 describes), that
what the row keeps apart is apart (#1967) and that the references are
well formed (#814). -/
theorem rowSites_separate (env : Env) (answers : SiteAnswersHold rowCode env)
    (parameters : SiteParametersApart rowCode env) (references : SiteReferencesHold rowCode env) :
    LaunchesSeparate rowCode env rowCode.judges rowCode.launchView (launchDenotes (siteReading rowCode env)) :=
  siteCode_launchesSeparate answers parameters references

/-- Its views are of its sites' forms. -/
theorem rowSites_views : ViewsHaveTheirMembers rowCode rowCode.judges rowCode.launchView :=
  siteCode_viewsHaveTheirMembers _ _

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, listed) =>
    let got := outcome src
    if got == listed then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict secondCaseParams src)
      some s!"{what}: {got}, {full}"
  -- The state two accesses are compared in is formed for every two.
  let unformed := expected.filterMap fun (what, src, listed) =>
    if ["none", "left out"].contains ((listed.head?.map (·.1)).getD "none") then none
    else
      let formed := (certifiedOf src).all fun l => (l.view secondCaseParams src).any fun v =>
        let places := v.iteration.accesses.filterMap fun a => if a.own then none else a.place.map (a.use.writes, ·)
        places.all fun (w, p) => places.all fun (w', q) => !(w || w') ||
          (pairMerged secondCaseParams src true p q).any fun m => [false, true].all fun o => (m.ordered o).WellFormed
      if formed then none else some s!"{what}: a state of two accesses is not formed"
  let problems := problems ++ unformed
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCertificates
