import Fixtures.DerivedSites
import Whitefoot.SiteViewsFormed

/-! # The certificates of whole programs

Each program holds one loop with a separation certificate. Its verdict
(`CertifiedAt.verdict`) is compared with the one listed: that it holds, the rule
a rejection cites and under [PAR-3] the two accesses it names, or none where
this reading does not form what [PAR-3] judges. "Left out" is listed where it
forms all of that and withholds the verdict for what it leaves out
(`onlyLeftOut`). A holding certificate makes its loop a site unless another of
[PAR-1]'s conditions refuses it, an obligation of the iteration that rests on what
an earlier one establishes among them. An entry marked #2190 or #2207 is a limit
of the model: the draft judges its certificate, and this reading gives no verdict.
`SiteComparisons.lean` lists those whose verdict rests on the branches taken.

`rowSites_separate` is the race statement's part on what the judges separate,
of the program whose pair only its step separates. Of its conditions this
program leaves three: that the derivation's answers are true, that what the row
keeps apart is apart, and that references are well formed. -/

namespace SiteCertificates

open Kernel
open DerivedSites (params)

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `first` stand before the loop, `clause` is one more
line of the contract, `header` are the invariants the loop's header states before
its certificate, `second` adds a parameter `b` that the row reads, and `range` is
the end of the loop's range. `of` names the type of `a`. The lines `last` follow the loop. -/
def fill (steps body : List String) (before after first clause header : List String := []) (second : Bool := false)
    (range : String := "count") (last : List String := []) (of : String := "&Array<u64, 64>") : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: " ++ of ++ ", " ++ (if second then "b: &Array<u64, 64>, " else "") ++
      "words: u64, count: u64) -> result: unit " ++ (if second then "reads(b), " else "") ++ "writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    s!"    i in 0_u64..{range},"] ++ header.map ("    invariant " ++ · ++ ",") ++ [
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {"] ++ body.map ("    " ++ ·) ++ [
    "  }"] ++ last ++ [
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
  let l := l.alone params src
  match l.view params src, l.judge params src with
  | some v, some _ => v.iteration.accesses.all (·.place.isSome) && (l.unfollowed params src).isEmpty &&
      l.leavesOut params src v
  | _, _ => false

/-- The lines `body` in a loop whose own invariant says that the binder is below
ten, and which goes on past the tenth iteration only by its end. The iterations
before say so, and one by itself does not derive it. -/
def belowTen (body : List String) : Source :=
  fill [] (body ++ ["if i == 9_u64 {", "  loop {", "  }", "}"]) (before := limited) (header := ["ten: i <= 9_u64"])
where
  limited := ["fn limited(k: u64) -> result: unit pure contract {", "  requires k <= 9_u64;", "  ensures k <= 9_u64;",
    "} {", "  return unit;", "}"]

/-- The binder's element written, and the tenth after the first ten read. -/
def tenth : List String := guarded "i" ++ ["let seen = a^[10_u64];"]

/-- A range requirement that places the binder, and the lines of a loop that reads
the element after all it places. -/
def small : List String := ["  requires forall small(k in 0_u64..count): k < words;"]
def limit (steps : List String) (before after : List String := []) : Source :=
  fill steps (guarded "i" ++ ["if words < 64_u64 {", "  let seen = a^[words];", "}"]) before after (clause := small)

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict params src with
      | .unread => if onlyLeftOut src l then "left out" else "none"
      | .holds => "holds"
      | .rejected r => if r.rule == "PAR-3" then "PAR-3: " ++ "; ".intercalate (pairNamed src l r) else r.rule,
     (sitesOf params src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

-- Give the inner join its own destination. If both branches end at the
-- write there is only one join, with three inputs.
def nestedSum : Source :=
  fill [] ["if i < 2_u64 {", "  if i == 0_u64 {", "    let t = i +wrap 1_u64;", "    let u = t;", "  }",
    "  let v = i;", "}", "set a^[0_u64] = i;"] (range := "3_u64")

-- Keep the comparisons, including both choices on each side. Merely
-- dropping the row after a join would also pass the rejection below.
def sumPaths (src : Source) : Bool :=
  (certifiedOf src).any fun l => ((l.ctx secondCaseParams src).accesses.filter (·.use.writes)).any fun a =>
    a.place.any fun p => (pairMerged (memberReads secondCaseParams src) true p p).any fun m =>
      let sums := m.state.nodes.filter fun n => match n.kind with
        | .val (.row r _) => (rowKeyParts r).1 == "+wrap"
        | _ => false
      sums.length == 2 && sums.all fun n =>
        let fs := m.state.facts.filter fun f => f.source == .row && f.stated.names.contains n.name
        !fs.isEmpty && fs.all fun f => f.cond.length == 2

#guard sumPaths nestedSum

def leading : Source :=
  fill row (["invariant low: i < count;", "invariant pos: 1_u64 <= words;", "let o = words * i;"] ++ guarded "o")

-- Only the range, never the leading local proofs, may help the steps.
#guard (certifiedOf leading).any fun l => (l.state secondCaseParams leading).any fun st =>
  !st.facts.any (·.source == .invariant)

-- [PRF-2] The two values are substituted in order. Only the lower-then-higher
-- instance has a true guard and bounds both iterations by transitivity.
private def orderedBound (args : String) : Source :=
  fill [s!"use small({args});"] (guarded "i" ++ ["if words < 64_u64 {", "  let seen = a^[words];", "}"])
    (clause := ["  requires forall small(k in 0_u64..count, j in 0_u64..count) when k < j: j < words;"])

-- [PRF-2] Reassigning words cannot move the bound in the requirement.
-- With count = 2 and incoming words = 2, iteration one writes the new
-- element read by iteration zero.
private def savedBound (x : String) : Source :=
  let read := if x == "saved" then ["if saved < 64_u64 {", "  let seen = a^[saved];", "}"]
              else ["let seen = a^[words];"]
  fill ["use small(q);"] ("set a^[i] = i;" :: read)
    (first := ["  let saved = words;", "  set words = 1_u64;"])
    (clause := ["  requires count <= 2_u64;", "  requires forall small(k in 0_u64..count): k < words;"])

-- [PAR-1, PAR-2] A shared choice is common to both iterations. A choice
-- on the binder can take opposite arms even at the same branch point.
private def splitAccess (test : String) : Source :=
  fill [] ["if " ++ test ++ " {", "  if i == 0_u64 {", "    set a^[0_u64] = i;", "  }",
    "} else {", "  let seen = a^[0_u64];", "}"] (range := "2_u64")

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
  ("ordered range arguments", orderedBound "p, q", [("holds", true)]),
  ("inactive reversed range arguments", orderedBound "q, p", [("PAR-3: write a[i], read a[words]", false)]),
  ("the requirement bounds the saved value", savedBound "saved", [("holds", true)]),
  ("the requirement cannot bound the new value", savedBound "words", [("PAR-3: read a[words], write a[i]", false)]),
  ("opposite arms on a shared input", splitAccess "words == 1_u64", [("holds", true)]),
  ("opposite arms on separate binders", splitAccess "i < words", [("PAR-3: write a[0], read a[0]", false)]),
  ("a wrapping sum made only in iteration zero cannot separate two writes after the join",
    fill [] ["if i == 0_u64 {", "  let t = i +wrap 1_u64;", "  let u = t;", "}", "set a^[0_u64] = i;"]
      (range := "2_u64"), [("PAR-3: write a[0], write a[0]", false)]),
  ("the same sum under two joins", nestedSum, [("PAR-3: write a[0], write a[0]", false)]),
  ("a local proof before the first step of the body",
    fill [] ["invariant low: i < 2_u64;", "set a^[i] = i;"] (range := "2_u64"), [("holds", true)]),
  ("a product after leading local proofs, defined at entry", leading, [("holds", true)]),
  ("an unresolved proof after the loop cannot reach its certificate",
    fill [] (guarded "i") (last := ["  invariant known: 1_u64 <= words {", "    use small(a);", "  }"]),
    [("holds", true)]),
  ("one of two inner invariants fails at entry, the other still gives the separation",
    belowTen ["let m = i;", "for (", "  j in 0_u64..2_u64,", "  invariant same: m == i,",
      "  invariant low: i <= 9_u64", ") {", "  set m = m + 0_u64;", "}", "set a^[m] = i;"], [("holds", false)]),
  ("a fill with an unread nested type argument cannot give a rejection",
    fill [] ["let seed = i == 0_u64;", "let flags = array_filled::<Bool, 1>(value: seed);",
      "let grid = array_filled::<Array<Bool, 1>, 1>(value: flags);",
      "if grid[0_u64][0_u64] {", "  set a^[0_u64] = i;", "}"] (range := "2_u64"), [("none", false)]),
  ("a Boolean fill whose element fact the comparison lacks (#2190)",
    fill [] ["let seed = i == 0_u64;", "let flags = array_filled::<Bool, 1>(value: seed);",
      "if flags[0_u64] {", "  set a^[0_u64] = i;", "}"] (range := "2_u64"), [("left out", false)]),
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
  ("the binder's element after an invariant of the function",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words;"]), [("holds", true)]),
  ("one element after it", fill [] ["set a^[0_u64] = i;"] (first := ["  invariant known: 1_u64 <= words;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("the binder's element after a local invariant with an unresolved name",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words {", "    use small(words);", "  }"]),
    [("none", true)]),
  ("the binder's element after one whose step may name a type's invariant",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words {", "    use small(a);", "  }"]),
    [("none", true)]),
  ("an iteration that needs its loop's own invariant for an obligation, not for the separation",
    belowTen (guarded "i" ++ ["let k = 9_u64 - i;"]), [("holds", false)]),
  ("a loop that only its own invariant separates", belowTen tenth, [("PAR-3: write a[i], read a[10]", false)]),
  ("one that a difference separates, whose domain only that invariant gives", belowTen ("let k = 9_u64 - i;" :: tenth),
    [("PAR-3: write a[i], read a[10]", false)]),
  ("one that what a call ensures separates, whose requirement only that invariant gives",
    belowTen ("limited(k: i);" :: tenth), [("PAR-3: write a[i], read a[10]", false)]),
  ("the same with the bound from a requirement",
    fill [] tenth (clause := ["  requires count <= 10_u64;"]), [("holds", true)]),
  ("an inner loop whose invariant each iteration derives",
    fill [] (["let m = 0_u64;", "for (", "  j in 0_u64..9_u64,", "  invariant low: m <= j", ") {", "  set m = j;", "}",
      "let k = i * 16_u64;", "let o = k + m;"] ++ guarded "o"), [("holds", true)]),
  ("the same with nothing said of what it leaves",
    fill [] (["let m = 0_u64;", "for (j in 0_u64..9_u64) {", "  set m = j;", "}", "let k = i * 16_u64;",
      "let o = k +wrap m;"] ++ guarded "o"), [("PAR-3: write a[o], write a[o]", false)]),
  ("two inner loops, one in the other, whose invariants each iteration derives",
    fill [] (["let m = 0_u64;", "for (", "  j in 0_u64..3_u64,", "  invariant low: m <= 3_u64", ") {",
      "  let n = 0_u64;", "  for (", "    h in 0_u64..3_u64,", "    invariant deep: n <= 3_u64", "  ) {",
      "    set n = h;", "  }", "  set m = n;", "}", "let k = i * 16_u64;", "let o = k + m;"] ++ guarded "o"),
    [("holds", true)]),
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
  ("one constant written to one element, which accumulates", fill [] ["set a^[0_u64] = 7_u64;"],
    [("holds", true)]),
  ("the same element also written with the binder",
    fill [] ["set a^[0_u64] = 7_u64;", "set a^[0_u64] = i;"],
    [("PAR-3: write a[0], write a[0]", false)]),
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
  ("a binding written by the only iteration", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 1_u64;"]), [("holds", true)]),
  ("the same by each of two iterations", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 2_u64;"]), [("PAR-3: write s, write s", false)]),
  ("an element of the only iteration", fill [] (guarded "i") (clause := ["  requires count <= 1_u64;"]),
    [("holds", true)]),
  ("one element of the only iteration, by a remainder that ends the range [OP-17]",
    fill [] ["set a^[0_u64] = i;"] (first := ["  let n = words % 2_u64;"]) (range := "n"), [("holds", true)]),
  ("a step that names a range fact, which the separation needs", limit ["use small(q);"], [("holds", true)]),
  ("the same without it", limit [], [("PAR-3: write a[i], read a[words]", false)]),
  ("the same step where the first element is read",
    fill ["use small(q);"] (guarded "i" ++ ["let seen = a^[0_u64];"]) (clause := small),
    [("PAR-3: write a[i], read a[0]", false)]),
  ("a step whose range fact the function has written over since",
    fill (row ++ ["use was(q);"]) ("let o = words * i;" :: guarded "o") (first := ["  set a^[0_u64] = 5_u64;"])
      (clause := ["  requires forall was(k in 0_u64..64_u64): a^[k] == k;"]), [("holds", true)]),
  ("a step of a name that no lookup finds", fill ["use none_such(q);"] (guarded "i"), [("PRF-2", false)]),
  ("a step on a value whose type may declare the name (#2207)", fill ["use small(a);"] (guarded "i"),
    [("left out", false)]),
  ("the same where a requirement also declares the name (#2207)", fill ["use small(a);"] (guarded "i") (clause := small),
    [("left out", false)]),
  ("an element no fact bounds", fill [] ["set a^[i] = i;"], [("holds", false)])]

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

/-- The programs of a list whose certificates have another verdict than the one
listed. -/
def differing (listed : List (String × Source × List (String × Bool))) : List String :=
  listed.filterMap fun (what, src, verdicts) =>
    let got := outcome src
    if got == verdicts then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict params src)
      let gaps := (certifiedOf src).map fun l => (l.alone params src).unfollowed params src
      some s!"{what}: {got}, {full}, {gaps}"

#eval show IO Unit from do
  let problems := differing expected
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCertificates
