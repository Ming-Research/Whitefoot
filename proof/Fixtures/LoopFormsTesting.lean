import Fixtures.ClauseReadTesting
import Fixtures.DeclaredPlaces

/-!
# Loops and blocks whose invariants a program may write (#2028)

A loop's header is formed only where a further iteration reads the same roots
as the entry did, and a body has to list what an invariant reads at a position
`InvariantReadsListed` allows. Both conditions could be so strict that a program
the specification accepts does not meet them, and the theorems about it would then say
nothing. These programs leave blocks and loops in the ways GRAM-13 gives:
`continue` and `break` of an outer loop, a block a call ends, an arm with
binders, loops in loops and a loop that binds a reference again.

- Each program's symbolic code is formed at every point, its headers among them,
  and covers a run of it (`StateJudgments` has the refusals).
- For each invariant passed as blocks end, the scopes the edge leaves are written
  by hand, innermost first, with how many of them have ended by then: a local
  invariant is judged before its own block's bindings leave [REL-3, STOR-3] and a
  loop's after all those of its body [STATE-5]. A body that ends these scopes and
  lists the reads there meets the premise. One that lists them before the end of
  one more scope does not.
- A header is refused where a further iteration would read another loop's
  endpoints by the names of its own [STATE-5].
-/

namespace LoopFormsTesting

open Kernel OwnFixture DeclaredPlaces
open ClauseReadTesting (codeOf unlisted pointText report)

/-- An invariant's reads on an edge that ends blocks. -/
structure Site where
  src : SPos × Nat
  dst : SPos × Nat
  /-- The site's number among those of the edge. -/
  index : Nat := 0
  /-- The scopes the edge leaves, innermost first. -/
  scopes : List (List String)
  /-- How many of them have ended where the invariant is judged. -/
  left : Nat
  /-- What it reads, and whether through a reference. -/
  reads : List (String × Bool)

structure Program where
  what : String
  text : String
  sites : List Site := []

def sameNames (xs ys : List String) : Bool := xs.length == ys.length && xs.all ys.contains && ys.all xs.contains

def lower (q : SPos) : String := hiddenName "lower" q
def upper (q : SPos) : String := hiddenName "upper" q

/-- What the premise asks at a site and a body does not list whose one node
ends the scopes and lists the reads after the ends of `left` of them, or after
its events where it ends none. Nothing is listed where the edge goes to. -/
def lacks (tree : Tree) (s : Site) (left : Option Nat) : List (String × Bool) :=
  let c := codeOf tree
  let src : SourcePt := { fn := "main", pos := s.src.1, phase := s.src.2 }
  let dst : SourcePt := { fn := "main", pos := s.dst.1, phase := s.dst.2 }
  let one := { c with arrivals := c.arrivals.filter (·.1 == (src, dst)), entryReads := [] }
  let body : Body T := {
    locals := s.reads.map fun (x, through) => (x, "u64", if through then .ref else .own)
    nodes := [{ evs := if s.scopes.isEmpty then [] else [.scopeExit s.scopes], succ := []
                reads := left.toList.flatMap fun n => s.reads.map fun (x, through) =>
                  { place := if through then via x else B x, left := n } }] }
  (unlisted one (readSource tree).fns (fun p => if p == src then some (0, 0) else none) [body]).filterMap
    fun (edge, i, x, through) =>
      if edge == s!"{pointText src}>{pointText dst}" && i == s.index then some (x, through) else none

/-- What is wrong at a site. -/
def Site.problems (tree : Tree) (s : Site) : List String :=
  let here := s!"{s.src.1}.{s.src.2}>{s.dst.1}.{s.dst.2}"
  let asked := lacks tree s none
  let leaving := ((readSource tree).fn? "main").toList.flatMap fun f =>
    leavingRootsBy posInfo f s.src.1 s.src.2 s.dst.1 s.dst.2
  (if sameNames leaving s.scopes.flatten then [] else [s!"{here}: the row leaves {leaving}"]) ++
  (if asked.length == s.reads.length && asked.all s.reads.contains then [] else [s!"{here}: asked {asked}"]) ++
  (match lacks tree s (some s.left) with
    | [] => []
    | bad => [s!"{here}: not met after {s.left} ends: {bad}"]) ++
  (List.range s.left).filterMap fun n =>
    if (lacks tree s (some n)).isEmpty then some s!"{here}: met after {n} ends" else none

def Program.problems (p : Program) : List String :=
  match treeOf p.text with
  | none => [s!"{p.what}: the source does not parse"]
  | some tree => unfinished p.what p.text ++ DeclaredPlaces.problems p.what p.text ++
      p.sites.flatMap fun s => (s.problems tree).map (s!"{p.what}: " ++ ·)

/-! ## The programs -/

/-- The edge of `continue @outer` ends the branch, the inner loop's body, the
inner loop and the outer loop's body, and comes to the outer header. -/
def continued : Program where
  what := "continue of an outer loop"
  text := program "" [
    "  let k = 0_u64;", "  let r = &k;", "  loop @outer (", "    invariant around: r^ <= 9_u64", "  ) {",
    "    let a = k;", "    set k = k +wrap 1_u64;", "    for (", "      j in 0_u64..2_u64,",
    "      invariant inside: a <= 9_u64", "    ) {", "      let t = j;", "      if k == 1_u64 {",
    "        let u = t;", "        continue @outer;", "      }", "      let w = t;", "    }", "    break;", "  }",
    "  let e = k;"]
  sites := [
    { src := ([2], 0), dst := ([2, 0, 0], 0), scopes := [], left := 0, reads := [(binderName "r" [1], true)] },
    { src := ([2, 0, 2, 0, 1, 0, 1], 0), dst := ([2, 0, 0], 0), left := 4
      scopes := [[binderName "u" [2, 0, 2, 0, 1, 0, 0]], [binderName "t" [2, 0, 2, 0, 0]],
        [binderName "j" [2, 0, 2, 0], lower [2, 0, 2], upper [2, 0, 2]], [binderName "a" [2, 0, 0]]]
      reads := [(binderName "r" [1], true)] }]

/-- The same `continue` in counted loops: it comes to the outer loop's update,
which the inner loop's normal exit reaches too. -/
def continuedCounted : Program where
  what := "continue of an outer counted loop"
  text := program "" [
    "  let n = 3_u64;", "  let r = &n;", "  for @outer (", "    i in 0_u64..n,",
    "    invariant around: r^ <= 3_u64,", "    invariant own: i <= n", "  ) {", "    let a = i;", "    for (",
    "      j in a..3_u64,", "      invariant inside: i <= j", "    ) {", "      let t = j;", "      if t == 1_u64 {",
    "        let u = t;", "        continue @outer;", "      }", "      let w = t;", "    }", "  }", "  let e = n;"]

/-- A call ends the inner block, and the invariant after it the outer one,
which is the loop's body. -/
def called : Program where
  what := "a block a call ends in a loop"
  text := program ("fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 5_u64;\n  return 4_u64;\n}\n\n") [
    "  let k = 0_u64;", "  for (", "    i in 0_u64..2_u64,", "    invariant top: k <= 9_u64", "  ) {",
    "    let o = i;", "    if o == 0_u64 {", "      let u = bump(slot: &k);", "    }", "    invariant low: o <= k;", "  }",
    "  let e = k;"]
  sites := [
    { src := ([1, 0, 1, 0, 0], 1), dst := ([1], 3), left := 1
      scopes := [[binderName "u" [1, 0, 1, 0, 0]], [binderName "o" [1, 0, 0]]]
      reads := [(binderName "o" [1, 0, 0], false), (binderName "k" [0], false)] },
    { src := ([1, 0, 1], leavePhase 1), dst := ([1], 3), left := 0, scopes := [[binderName "o" [1, 0, 0]]]
      reads := [(binderName "o" [1, 0, 0], false), (binderName "k" [0], false)] }]

/-- `break @outer` ends two loops and comes past an invariant at the end of the
block they stand in. -/
def broken : Program where
  what := "break of an outer loop before an invariant"
  text := program "" [
    "  let k = 1_u64;", "  if k == 1_u64 {", "    let o = 2_u64;", "    loop @outer {", "      let t = 3_u64;",
    "      for (i in 0_u64..2_u64) {", "        let w = i;", "        break @outer;", "      }", "    }",
    "    invariant kept: o <= 2_u64;", "  }", "  let e = k;"]
  sites := [
    { src := ([1, 0, 1, 0, 1, 0, 1], 0), dst := ([2], 0), left := 3
      scopes := [[binderName "w" [1, 0, 1, 0, 1, 0, 0]],
        [binderName "i" [1, 0, 1, 0, 1, 0], lower [1, 0, 1, 0, 1], upper [1, 0, 1, 0, 1]],
        [binderName "t" [1, 0, 1, 0, 0]], [binderName "o" [1, 0, 0]]]
      reads := [(binderName "o" [1, 0, 0], false)] }]

/-- An arm with payload binders ends before the invariant. -/
def matched : Program where
  what := "an arm with binders before an invariant"
  text := program choiceDecl [
    "  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  if k == 0_u64 {", "    let o = 1_u64;", "    match m {",
    "      Missing() => {", "        set k = 1_u64;", "      }", "      Taken(amount: a, spare: b) => {",
    "        let h = a;", "        set k = h;", "      }", "    }", "    invariant kept: o <= 1_u64;", "  }",
    "  let e = k;"]
  sites := [
    { src := ([2, 0, 1, 1, 1], 0), dst := ([3], 0), left := 2
      scopes := [[binderName "h" [2, 0, 1, 1, 0]], [binderName "b" [2, 0, 1, 1], binderName "a" [2, 0, 1, 1]],
        [binderName "o" [2, 0, 0]]]
      reads := [(binderName "o" [2, 0, 0], false)] },
    { src := ([2, 0, 1, 0, 0], 0), dst := ([3], 0), left := 0, scopes := [[binderName "o" [2, 0, 0]]]
      reads := [(binderName "o" [2, 0, 0], false)] }]

/-- A range invariant, one of whose variables bounds the other, read through a
reference that one way round the loop binds again. -/
def ranged : Program where
  what := "a range invariant through a reference bound again"
  text := program "" [
    "  let a = 1_u64;", "  let b = 2_u64;", "  let v = &a;", "  for (", "    i in 0_u64..3_u64,",
    "    invariant forall kept(m in 0_u64..v^, q in m..b) when a <= m: q <= v^, m <= b", "  ) {",
    "    if i == 1_u64 {", "      set v = &b;", "    }", "  }", "  let z = v^;"]

/-- Loops in one another and after one another. The inner endpoints and
invariants read the outer binder, and each loop's invariants its own. -/
def nestedText : String := program "" [
  "  for (", "    i in 0_u64..3_u64,", "    invariant outer: i <= 3_u64", "  ) {", "    for (", "      j in i..3_u64,",
  "      invariant inner: i <= j,", "      invariant own: j <= 3_u64", "    ) {", "      let t = j;", "    }", "  }",
  "  for (", "    i in 0_u64..2_u64,", "    invariant again: i <= 2_u64", "  ) {", "    let s = i;", "  }", "  let e = 0_u64;"]

def nested : Program := { what := "loops in and after one another", text := nestedText }

def programs : List Program := [continued, continuedCounted, called, broken, matched, ranged, nested]

#eval report "loops and blocks a program may write" (programs.flatMap (·.problems))

/-- A function whose first point an invariant stands before and that transfers
to itself. The symbolic code has no edge for the transfer, so only what it has
is checked: every point of it is formed. -/
def transferring : String := program ("fn down(n: u64, r: &u64) -> made: u64 reads(r) {\n" ++
  "  invariant enters: r^ <= 9_u64;\n  if n == 0_u64 {\n    return r^;\n  }\n  let next = n -wrap 1_u64;\n" ++
  "  return musttail down(n: next, r: r);\n}\n\n") ["  let k = 1_u64;", "  let x = down(n: 2_u64, r: &k);"]

/-- Where a code is not formed in the states before a point. -/
def unformed (tree : Tree) (change : SPt → List (Act (Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree))) →
    List (Act (Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree)))) : List String :=
  let c := symOf tree
  let c : SrcCode (Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree)) :=
    { c with table := c.table.map fun (q, i) => (q, match i with
      | .step p acts => .step p (change q acts)
      | i => i) }
  let states := Kernel.statesOf c Fixture.srcDerives
  (c.premiseProblems Fixture.srcDerives fun q => states.lookup q).1

#guard (treeOf transferring).map (unformed · fun _ acts => acts) == some []

/-! ## A header that would read another loop's endpoints

Without the end of the inner loop's endpoints, the names of the outer loop's
stand for them as the outer loop goes round. Its header is then refused, and
nothing else is. -/

#eval report "the outer header with the inner endpoints" <|
  match treeOf nestedText with
  | none => ["the source does not parse"]
  | some tree =>
    let got := unformed tree fun q acts =>
      if q.pos == [0] && q.phase == 3 then acts.filter fun
        | .leave x => !(x == lower [0, 0, 0] || x == upper [0, 0, 0])
        | _ => true
      else acts
    let want := ["main at [0], phase 0, header: the transfer into it is not formed in the states before it"]
    if got == want then [] else [s!"refused: {got}"]

end LoopFormsTesting
