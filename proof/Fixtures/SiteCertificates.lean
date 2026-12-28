import Fixtures.DerivedSites
import Whitefoot.SiteViewsFormed

/-! # The certificates of whole programs

Each program holds one loop with a separation certificate. Its verdict
(`CertifiedAt.verdict`) is compared with the one listed: that it holds, the rule
a rejection cites and under [PAR-3] the two accesses it names, or none where
this reading does not form what [PAR-3] judges. "Left out" is listed where it
forms all of that and withholds the verdict for what it leaves out
(`onlyLeftOut`). A holding certificate makes its loop a site unless another of
[PAR-1]'s conditions refuses it. An entry marked #2148, #2167 or #2190 is a
limit of the model: the draft judges its certificate, and this reading gives no verdict. The loop
with the invariant is a site nevertheless, since what separates its iterations
is proved without it, and it can only add facts. The entry marked #2150 is the
same limit for a write that may accumulate an element.

`rowSites_separate` is the race statement's part on what the judges separate,
of the program whose pair only its step separates. Of its conditions this
program leaves three: that the derivation's answers are true, that what the row
keeps apart is apart, and that references are well formed. -/

namespace SiteCertificates

open Kernel
open DerivedSites (params)

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `first` stand before the loop, `clause` is one more
line of the contract, `second` adds a parameter `b` that the row reads, `range`
is the end of the loop's range and `of` the type of its parameter `a`. -/
def fill (steps body : List String) (before after first clause : List String := []) (second : Bool := false)
    (range : String := "count") (of : String := "&Array<u64, 64>") : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: " ++ of ++ ", " ++ (if second then "b: &Array<u64, 64>, " else "") ++
      "words: u64, count: u64) -> result: unit " ++ (if second then "reads(b), " else "") ++ "writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    s!"    i in 0_u64..{range},",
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

def beside : List String := outer ++ ["  let d = array_filled::<u64, 64>(value: 0_u64);"]

/-- Either branch can reach the loop with two iterations. -/
def either : List String := beside ++ ["  if words == 2_u64 {", "    set r = &d;", "  }"]

/-- Only when `r` leads to `d` does iteration 0 read what iteration 1 writes. -/
def readsSecond (first : List String) : Source :=
  fill [] ["let seen = d[1_u64];", "set r^[i] = i;"] (first := first) (range := "2_u64")

/-- A certified loop over three elements with the line `body`, in a loop whose
rounds after the first have `r` lead to elements of a part of `c` and not of
`c`: two shapes. -/
def unlike (body : String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn fill(count: u64) -> result: unit pure {"] ++ outer.take 1 ++ [
    "  let w = &c[0_u64..6_u64];",
    "  let r = &c[0_u64..4_u64];",
    "  for (j in 0_u64..2_u64) {",
    "    if 3_u64 <= r^.len {",
    "      for (",
    "        i in 0_u64..3_u64,",
    "        apart(p, q) {",
    "        }",
    "      ) {",
    "        " ++ body,
    "      }",
    "    }",
    "    set r = &w^[1_u64..5_u64];",
    "  }",
    "  return unit;",
    "}"]))))

/-- The inner range repeats both endpoints of the outer range. -/
def nestedRun (index : String) : Source :=
  fill [] [s!"set s^[{index}] = i;"] (first := run ++ ["  let s = &r^[0_u64..64_u64];"]) (range := "2_u64")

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
        | .header _ x _ n => s!"{named x} {n}"
      root ++ String.join (offsets.map fun o => "[" ++ o ++ "]")
  (if a.use.writes then "write " else "read ") ++ place

/-- The two accesses a [PAR-3] rejection names, the lower iteration's first. -/
def pairNamed (src : Source) (l : CertifiedAt) (r : PermissionRejection) : List String :=
  let accesses := ((l.view params src).map (·.iteration.accesses)).getD []
  accesses.zipIdx.flatMap fun (a, i) => accesses.zipIdx.filterMap fun (b, j) =>
    if r.payload == s!"the accesses {i} and {j} of two iterations are left overlapping: unproved" then
      some (accessText a ++ ", " ++ accessText b)
    else none

/-- Whether everything a verdict needs is formed, and it is withheld only for
what the reading leaves out (`CertifiedAt.leavesOut`). -/
def onlyLeftOut (src : Source) (l : CertifiedAt) : Bool :=
  match memberOf params src l.f l.outer (.iteration l.loop), l.view params src,
      l.judge params src with
  | some (m, true), some v, some _ => m.accesses.all (·.place.isSome) && l.leavesOut params src v
  | _, _, _ => false

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict params src with
      | .unread => if onlyLeftOut src l then "left out" else "none"
      | .holds => "holds"
      | .rejected r => if r.rule == "PAR-3" then "PAR-3: " ++ "; ".intercalate (pairNamed src l r) else r.rule,
     (sitesOf params src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

-- A read whose value escapes the addition precludes both a certificate
-- and a site [PAR-3, PAR-4]. Require the iteration to have been read even
-- where the model withholds a rejection for an unsupported accumulation.
#eval show IO Unit from do
  let src := fill [] ["set sum = sum +wrap i;", "if i < 64_u64 {", "  set a^[i] = sum;", "}"]
    (first := ["  let sum = 0_u64;"])
  let [(verdict, false)] := outcome src | throw <| IO.userError "expected one certificate and no iteration site"
  unless verdict == "left out" || verdict.startsWith "PAR-3:" do
    throw <| IO.userError s!"a certificate for a sum read by its members: {verdict}"

def expected : List (String × Source × List (String × Bool)) := [
  ("the binder's element", fill [] (guarded "i"), [("holds", true)]),
  ("one element", fill [] ["set a^[0_u64] = i;"], [("PAR-3: write a[0], write a[0]", false)]),
  ("a sum leaves the conflicting element writes for the certificate",
    fill [] ["set sum = sum +wrap i;", "set a^[0_u64] = i;"] (first := ["  let sum = 0_u64;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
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
  ("the binder's element through a reference that a branch has rebound",
    fill [] (guarded "i" "r") (first := either), [("holds", true)]),
  ("a row's first element through it, by its step",
    fill row ("let o = words * i;" :: guarded "o" "r") (first := either), [("holds", true)]),
  ("one element through it", fill [] ["set r^[0_u64] = i;"] (first := either),
    [("PAR-3: write c[0], write c[0]", false)]),
  ("reading the second element of another array", readsSecond beside, [("holds", true)]),
  ("reading the second element of the array the branch selects", readsSecond either,
    [("PAR-3: read d[1], write d[i]", false)]),
  ("the binder's element through a reference that each round of a loop around this one rebinds to another shape",
    unlike "set r^[i] = i;", [("holds", true)]),
  ("one element through it, of whose target the reading says only what the rounds share",
    unlike "set r^[0_u64] = i;", [("left out", false)]),
  ("the binder's element of a parameter that is a run",
    fill [] (guarded "i") (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"), [("holds", true)]),
  ("one element of such a parameter",
    fill [] ["set a^[0_u64] = i;"] (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("repeated range endpoints, the binder's element", nestedRun "i", [("holds", true)]),
  ("repeated range endpoints, one element", nestedRun "0_u64",
    [("PAR-3: write c[0][64][0][64][0], write c[0][64][0][64][0]", false)]),
  ("the binder's element of a run each iteration forms alike",
    fill [] ["let m = 1_u64 + 1_u64;", "let q = &c[m..64_u64];", "if i < 62_u64 {", "  set q^[i] = i;", "}"]
      (first := outer), [("holds", true)]),
  ("the same from a value the launch gives",
    fill [] ["if words < 3_u64 {", "  let m = words + 1_u64;", "  let q = &c[m..64_u64];", "  if i < 60_u64 {",
      "    set q^[i] = i;", "  }", "}"] (first := outer), [("holds", true)]),
  ("one element of runs that start apart",
    fill [] ["if i < 60_u64 {", "  let m = i + 1_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]
      (first := outer), [("PAR-3: write c[m][64][0], write c[m][64][0]", false)]),
  ("a run from an end that the cases of a branch give (#2148)",
    fill [] ["let k = 0_u64;", "if i < 10_u64 {", "  set k = 1_u64;", "}", "let q = &c[k..64_u64];",
      "if i < 60_u64 {", "  set q^[i] = i;", "}"] (first := outer), [("left out", false)]),
  ("one constant written to one element, which may accumulate (#2150)", fill [] ["set a^[0_u64] = 7_u64;"],
    [("left out", false)]),
  ("a sum of a binding declared outside, which accumulates",
    fill [] ["set sum = sum +wrap i;"] (first := ["  let sum = 0_u64;"]), [("holds", true)]),
  ("the same operation with nothing accumulated", fill [] ("let s = i +wrap 1_u64;" :: guarded "i"),
    [("holds", true)]),
  ("the next iteration's element by a wrapping sum that does not wrap [OP-17]",
    fill [] ("let k = i +wrap 1_u64;" :: guarded "k"), [("holds", true)]),
  ("one element for each two iterations, by a quotient, a limit of the model (#2190)",
    fill [] ("let k = i / 2_u64;" :: guarded "k"), [("left out", false)]),
  ("one element, where a quotient of the binder is not used",
    fill [] ["let k = i / 2_u64;", "set a^[0_u64] = i;"], [("PAR-3: write a[0], write a[0]", false)]),
  ("a binding written by the only iteration (#2167)", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 1_u64;"]), [("left out", false)]),
  ("the same by each of two iterations", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 2_u64;"]), [("PAR-3: write s, write s", false)]),
  ("an element of the only iteration", fill [] (guarded "i") (clause := ["  requires count <= 1_u64;"]),
    [("holds", true)]),
  ("one element of the only iteration, by a remainder that ends the range [OP-17]",
    fill [] ["set a^[0_u64] = i;"] (first := ["  let n = words % 2_u64;"]) (range := "n"), [("holds", true)]),
  ("an offset that is the binder's by the cases of a branch (#2148)",
    fill [] ["let k = 0_u64;", "if i < 10_u64 {", "  set k = i;", "} else {", "  let m = i + 0_u64;",
      "  set k = m;", "}", "if k < 64_u64 {", "  set a^[k] = i;", "}"], [("left out", false)]),
  ("one element written in a branch one iteration takes (#2148)",
    fill [] ["if i == 1_u64 {", "  set a^[0_u64] = i;", "}"], [("left out", false)]),
  ("the same reached through a reference formed before the branch (#2148)",
    fill [] ["let r = &a^[0_u64];", "if i == 1_u64 {", "  set r^ = i;", "}"], [("left out", false)]),
  ("the same of a run formed before the branch (#2148)",
    fill [] ["let q = &c[0_u64..64_u64];", "if i == 1_u64 {", "  set q^[0_u64] = i;", "}"] (first := outer),
    [("left out", false)]),
  ("a step that names a range fact (#2148)",
    fill (row ++ ["use small(p);"]) ("let o = words * i;" :: guarded "o")
      (clause := ["  requires forall small(k in 0_u64..count): k < count;"]), [("left out", false)]),
  ("an element no fact bounds", fill [] ["set a^[i] = i;"], [("none", false)])]

/-- The code of the loop that needs its step, with its derived sites. -/
def rowCode : SiteCode :=
  siteCodeOf { source := fill row ("let o = words * i;" :: guarded "o"), params := secondCaseParams }

/-- What the judges separate at the certified loop's launch is apart, whatever
the entry receives, given that the derivation's answers are true (#2088, at the
states #1881 describes), that what the row keeps apart is apart (#1967) and that
the references are well formed (#814). -/
theorem rowSites_separate (env : Env) (start : EntryStart) (received : start.Formed)
    (answers : SiteAnswersHold ⟨rowCode, start, received⟩ env)
    (parameters : SiteParametersApart ⟨rowCode, start, received⟩ env)
    (references : SiteReferencesHold ⟨rowCode, start, received⟩ env) :
    LaunchesSeparate (⟨rowCode, start, received⟩ : Started SiteCode) env rowCode.judges rowCode.launchView
      (launchDenotes (siteReading ⟨rowCode, start, received⟩ env)) :=
  siteCode_launchesSeparate answers parameters references

/-- Its views are of its sites' forms. -/
theorem rowSites_views : ViewsHaveTheirMembers rowCode rowCode.judges rowCode.launchView :=
  siteCode_viewsHaveTheirMembers _

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, listed) =>
    let got := outcome src
    if got == listed then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict params src)
      some s!"{what}: {got}, {full}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCertificates
