import Fixtures.MemberProbe.Programs

/-! # Accumulation in called functions and through temporaries (PAR-4)

Each accepted program holds a loop whose iterations accumulate a binding in a called
function, or keep its old value or their result in a temporary first. The loop
is a site with the cells listed, and the program ends as its source does, in
order and taken. Each refused one differs in what [PAR-4] rests on, and its loop
is no site, though the obligations of its members are proved, but for a borrowed
field, which the states do not read. The entries marked #2150 and #2157 are
limits of the model: the draft permits them.

The controls run refused programs with the binding made a cell by hand: one ends
otherwise than in order, and in the others a member stops where it reads its
copy. -/

namespace AccumulatedForms

open Kernel DerivedSites MemberProbe

/-! ## The programs -/

/-- Adds its value to what its reference parameter leads to. -/
def adder : List String :=
  ["fn add(p: &u64, v: u64) -> result: unit writes(p) {", "  set p^ = p^ +wrap v;", "  return unit;", "}"]

/-- A function `name` over a reference and a value, with the statements `body`. -/
def over (name : String) (body : List String) (result : String := "unit") (value : String := "unit") : List String :=
  [s!"fn {name}(p: &u64, v: u64) -> result: {result} writes(p) \{"] ++ body ++ [s!"  return {value};", "}"]

/-- Four iterations of `body` after `let s = 10;`, with the functions `others`. -/
def calling (others body : List String) (after : List String := []) : Source :=
  mainWith others ("  let s = 10_u64;" :: times 4 body ++ after)

/-- A loop over the reference parameter `p`, called once. -/
def throughParameter : Source :=
  mainWith (["fn total(p: &u64) -> result: unit writes(p) {"] ++ times 4 ["    set p^ = p^ +wrap i;"] ++
    ["  return unit;", "}"]) ["  let s = 10_u64;", "  total(p: &s);"]

/-- Two conditionals side by side, each with the statements `body`, whose
subtractions from `s` its value at the launch, ten, allows. -/
def twoSides (body : List String) : Source :=
  let side := ["  if c == 0_u64 {"] ++ body ++ ["  }"]
  mainOf (["  let s = 10_u64;", "  let c = 0_u64;"] ++ side ++ side)

/-- A program whose loop at `first` of `main` is a site that lists `cells`, each a
binding of the body with the number of its statement and its row. -/
structure Accepted where
  name : String
  source : Source
  first : SPos := [1]
  cells : List (String × Nat × String) := [("s", 0, "+wrap u64")]
  watch : List Watched

def sumTo (n : Int) : List Watched := [("s", [0], u64V n)]

/-- Two branches forward the same parameter at each level. Only one branch
runs, but the accumulation judgment must account for both. -/
def branching : Source :=
  let layer := fun (f g : String) => over f
    ["  if v == 0_u64 {", s!"    {g}(p: p, v: 1_u64);", "  } else {", s!"    {g}(p: p, v: v);", "  }"]
  calling (adder ++ layer "inner" "add" ++ layer "outer" "inner") ["    outer(p: &s, v: i);"]

/-- Repeated paths to the same update need only one way of accumulating. -/
def branchingProblem : List String :=
  let j := siteJudges DerivedSites.params branching [] []
  let key := ("outer", "p")
  match BodyAcc.get (j.bodyAcc [key]) key with
  | some (some (.op "+wrap u64")) => []
  | some ways => [s!"branching: expected one +wrap u64 summary, got {repr ways}"]
  | none => ["branching: the forwarding body was refused"]

def accepted : List Accepted := [
  { name := "two levels of branching calls", source := branching, watch := sumTo 17 },
  { name := "an unused result with an independent amount",
    source := calling [] ["    let t = s +wrap i;", "    set s = s +wrap i;"], watch := sumTo 16 },
  { name := "an unused product beside an addition",
    source := mainOf ("  let s = 10_u64;" :: times 2 ["    let t = s *wrap 2_u64;", "    set s = s +wrap i;"]),
    watch := sumTo 11 },
  { name := "a call that adds", source := calling adder ["    add(p: &s, v: i);"], watch := sumTo 16 },
  { name := "a callee whose temporary is initialized by False",
    source := mainWith ["fn collect(p: &Bool, v: Bool) -> result: unit writes(p) {",
      "  let t = False();", "  set t = p^;", "  set p^ = bor(t, v);", "  return unit;", "}"]
      ("  let s = False();" :: times 2 ["    let hit = i == 0_u64;", "    collect(p: &s, v: hit);"]),
    cells := [("s", 0, "bor Bool")], watch := [("s", [0], .owned (.bool true))] },
  { name := "a call through a second function",
    source := calling (adder ++ over "forward" ["  add(p: p, v: v);"]) ["    forward(p: &s, v: i);"], watch := sumTo 16 },
  { name := "a call that accumulates two bindings by two rows",
    source := mainWith (["fn both(p: &u64, q: &u64, v: u64) -> result: unit writes(p), writes(q) {",
        "  set p^ = p^ +wrap v;", "  set q^ = q^ *wrap 3_u64;", "  return unit;", "}"])
      (["  let s = 10_u64;", "  let t = 1_u64;"] ++ times 4 ["    both(p: &s, q: &t, v: i);"]),
    first := [2], cells := [("s", 0, "+wrap u64"), ("t", 1, "*wrap u64")],
    watch := [("s", [0], u64V 16), ("t", [1], u64V 81)] },
  { name := "a call beside an assignment by the same row",
    source := calling adder ["    add(p: &s, v: i);", "    set s = s +wrap 1_u64;"], watch := sumTo 20 },
  { name := "a callee that adds in its own loop",
    source := calling (over "thrice" ["  for (k in 0_u64..3_u64) {", "    set p^ = p^ +wrap v;", "  }"])
      ["    thrice(p: &s, v: i);"], watch := sumTo 28 },
  { name := "a callee that keeps the old value",
    source := calling (over "keep" ["  let t = p^;", "  set p^ = t +wrap v;"]) ["    keep(p: &s, v: i);"],
    watch := sumTo 16 },
  { name := "a function called in the loop and after it",
    source := calling adder ["    add(p: &s, v: i);"] ["  add(p: &s, v: 5_u64);"], watch := sumTo 21 },
  { name := "the old value in a temporary", source := calling [] ["    let t = s;", "    set s = t +wrap 1_u64;"],
    watch := sumTo 14 },
  { name := "the result in a temporary", source := calling [] ["    let u = s +wrap i;", "    set s = u;"],
    watch := sumTo 16 },
  { name := "both in temporaries",
    source := calling [] ["    let t = s;", "    let u = i +wrap t;", "    set s = u;"], watch := sumTo 16 },
  { name := "a copy of the copy",
    source := calling [] ["    let t = s;", "    let u = t;", "    set s = u +wrap i;"], watch := sumTo 16 },
  { name := "a second copy that nothing reads",
    source := calling [] ["    let t = s;", "    let u = t;", "    set s = t +wrap i;"], watch := sumTo 16 },
  { name := "one read used in both arms",
    source := calling [] ["    let t = s;", "    if i == 2_u64 {", "      set s = t +wrap 5_u64;", "    } else {",
      "      set s = t +wrap i;", "    }"], watch := sumTo 19 },
  { name := "a temporary of a loop inside the iteration",
    source := mainOf ("  let s = 10_u64;" :: times 2 ["    for (j in 0_u64..3_u64) {", "      let t = s;",
      "      set s = t +wrap j;", "    }"]), watch := sumTo 16 },
  { name := "an operand changed between the result and the write",
    source := calling [] ["    let k = i;", "    let u = s +wrap k;", "    set k = 9_u64;", "    set s = u;"],
    watch := sumTo 16 },
  { name := "a copy that nothing reads before the sum",
    source := calling [] ["    let t = s;", "    set s = s +wrap i;"], watch := sumTo 16 },
  { name := "a copy that nothing reads in the other arm",
    source := calling [] ["    if i == 2_u64 {", "      set s = s +wrap i;", "    } else {", "      let t = s;", "    }"],
    watch := sumTo 12 },
  { name := "a temporary given another value after the write",
    source := mainOf ("  let s = 10_u64;" :: array "a" 4 :: times 4 ["    let t = s;", "    set s = t +wrap i;",
      "    set t = i;", "    set a[i] = t;"]),
    first := [2], watch := [("s", [0], u64V 16), ("a", [1], cells [0, 1, 2, 3])] },
  { name := "beside an inner loop that counts",
    source := calling [] ["    let n = 0_u64;", "    for (j in 0_u64..3_u64) {", "      set n = n +wrap 1_u64;",
      "      if n == 2_u64 {", "        set s = s +wrap i;", "      }", "    }"], watch := sumTo 16 }]

/-- A program whose loop, or run of two statements, at `first` of `fn` is no
site. -/
structure Refused where
  name : String
  source : Source
  fn : String := "main"
  first : SPos := [1]
  run : Bool := false
  /-- Whether the states of the members prove their obligations, so that they are
  not what refuses the program. -/
  proved : Bool := true

/-- An array of four elements after `s`, and a loop at the third statement. -/
def withArray (n : Nat) (body : List String) : Source := mainOf ("  let s = 10_u64;" :: array "a" n :: times 4 body)

/-- The program whose temporary is read after the write. -/
def readAfter : Source :=
  withArray 4 ["    let t = s;", "    set s = t +wrap 1_u64;", "    set a[i] = t;"]

/-- A copy that nothing reads beside a mark. -/
def copyBesideMark : Source := calling [] ["    let t = s;", "    if i == 2_u64 {", "      set s = 7_u64;", "    }"]

/-- A difference that nothing reads, of the value itself. -/
def unreadDifference : Source := twoSides ["    let d = s - 1_u64;", "    set s = s +wrap 3_u64;"]

/-- Each write is an accumulation on its own. The unused sum also needs
an operand that is independent of every accumulated cell. -/
def mixed (before : List String) (sum : String) : Source :=
  mainOf (["  let s = 1_u64;", "  let u = 2_u64;"] ++
    times 2 (before ++ [sum, "    set s = s +wrap i;", "    set u = u +wrap i;"]))

def mixedCall : Source :=
  mainWith ["fn both(p: &u64, q: &u64, v: u64) -> result: unit writes(p), writes(q) {",
    "  let t = p^ +wrap q^;", "  set p^ = p^ +wrap v;", "  set q^ = q^ +wrap v;", "  return unit;", "}"]
    (["  let s = 1_u64;", "  let u = 2_u64;"] ++ times 2 ["    both(p: &s, q: &u, v: i);"])

/-- A copy of the reference still reads the very cell being updated. -/
def twiceThroughCopy (body : List String) (forward : Bool := false) : Source :=
  let twice := ["fn twice(p: &u64) -> result: unit writes(p) {", "  let q = p;"] ++
    body ++ ["  return unit;", "}"]
  let relay := ["fn relay(p: &u64) -> result: unit writes(p) {", "  let r = p;",
    "  twice(p: r);", "  return unit;", "}"]
  let fn := if forward then "relay" else "twice"
  mainWith (twice ++ if forward then relay else [])
    (["  let s = 1_u64;"] ++ times 2 [s!"    {fn}(p: &s);"])

def copiedRefCases : List Refused := [
  { name := "the same cell through a copied reference",
    source := twiceThroughCopy ["  set p^ = p^ +wrap q^;"] },
  { name := "a kept sum through a copied reference",
    source := twiceThroughCopy ["  let t = p^ +wrap q^;", "  set p^ = t;"] },
  { name := "a scalar copied through a reference",
    source := twiceThroughCopy ["  let t = q^;", "  set p^ = p^ +wrap t;"] },
  { name := "the copied reference as the first operand",
    source := twiceThroughCopy ["  set p^ = q^ +wrap p^;"] },
  { name := "a copied reference forwarded to a doubling callee",
    source := twiceThroughCopy ["  set p^ = p^ +wrap q^;"] true }]

def refused : List Refused := copiedRefCases ++ [
  { name := "a kept sum of two cells", source := mixed [] "    let t = s +wrap u;", first := [2] },
  { name := "a kept sum of two copied cells",
    source := mixed ["    let a = s;", "    let b = u;"] "    let t = a +wrap b;", first := [2] },
  { name := "a callee that keeps a sum of two cells", source := mixedCall, first := [2] },
  { name := "a callee that compares the referent",
    source := calling (over "below" ["  if p^ < 100_u64 {", "    set p^ = p^ +wrap v;", "  }"]) ["    below(p: &s, v: i);"] },
  { name := "a callee that returns it",
    source := calling (over "taken" ["  let t = p^;", "  set p^ = p^ +wrap v;"] "u64" "t") ["    let x = taken(p: &s, v: i);"] },
  { name := "a callee that adds it to itself",
    source := calling (over "twofold" ["  set p^ = p^ +wrap p^;"]) ["    twofold(p: &s, v: i);"] },
  { name := "a valid update followed by a duplicated operand",
    source := calling (over "again" ["  set p^ = p^ +wrap v;", "  set p^ = p^ +wrap p^;"])
      ["    again(p: &s, v: i);"] },
  { name := "a callee that writes its value over it",
    source := calling (over "put" ["  set p^ = v;"]) ["    put(p: &s, v: i);"] },
  { name := "a callee that writes one constant over it (#2157)",
    source := calling (over "hit" ["  set p^ = 7_u64;"]) ["    hit(p: &s, v: i);"] },
  { name := "two callees with two rows",
    source := calling (adder ++ over "scale" ["  set p^ = p^ *wrap 3_u64;"]) ["    add(p: &s, v: i);", "    scale(p: &s, v: i);"] },
  { name := "two callees that call each other",
    source := calling (over "ping" ["  if v == 0_u64 {", "    set p^ = p^ +wrap 1_u64;", "  } else {",
        "    let w = v -wrap 1_u64;", "    pong(p: p, v: w);", "  }"] ++ over "pong" ["  ping(p: p, v: v);"])
      ["    ping(p: &s, v: i);"] },
  { name := "two adjacent calls",
    source := mainWith adder ["  let s = 10_u64;", "  add(p: &s, v: 1_u64);", "  add(p: &s, v: 1_u64);"], run := true },
  { name := "a loop that writes through its parameter (#2150)", source := throughParameter, fn := "total", first := [0] },
  { name := "a call that adds to one element (#2150)",
    source := mainWith adder (array "h" 4 :: times 4 ["    add(p: &h[1_u64], v: i);"]) },
  { name := "a call that adds to one field (#2150)",
    source := mainWith (["struct Pair {", "  left: u64;", "  right: u64;", "}"] ++ adder)
      ("  let h = Pair(left: 1_u64, right: 2_u64);" :: times 4 ["    add(p: &h.left, v: i);"]),
    proved := false },
  { name := "a temporary read after the write", source := readAfter, first := [2] },
  { name := "in a condition",
    source := calling [] ["    let t = s;", "    if t < 100_u64 {", "      set s = t +wrap 1_u64;", "    }"] },
  { name := "in a subscript",
    source := withArray 64 ["    let t = s;", "    let x = a[t];", "    set s = t +wrap 1_u64;"], first := [2] },
  { name := "two writes from one read",
    source := calling [] ["    let t = s;", "    set s = t +wrap 1_u64;", "    set s = t +wrap 2_u64;"] },
  { name := "a call that writes between the read and the write",
    source := calling adder ["    let t = s;", "    add(p: &s, v: 1_u64);", "    set s = t +wrap 1_u64;"] },
  { name := "a read before a loop that writes",
    source := calling [] ["    let t = s;", "    for (j in 0_u64..3_u64) {", "      set s = s +wrap j;", "    }",
      "    set s = t +wrap 1_u64;"] },
  { name := "a temporary added to another cell",
    source := mainOf ("  let s = 10_u64;" :: "  let u = 1_u64;" :: times 4 ["    let t = s;", "    set u = u +wrap t;",
      "    set s = s +wrap 1_u64;"]), first := [2] },
  { name := "a temporary passed to a call",
    source := calling twice ["    let t = s;", "    let v = twice(k: t);", "    set s = s +wrap 1_u64;"] },
  { name := "a temporary read through a reference taken before",
    source := withArray 4 ["    let t = 0_u64;", "    let q = &t;", "    set t = s;", "    let w = q^;",
      "    set a[i] = w;", "    set s = s +wrap 1_u64;"], first := [2] },
  { name := "a copy that nothing reads beside a constant", source := copyBesideMark },
  -- the value the write left is the old value no write takes [PAR-4]
  { name := "a copy that nothing reads after the sum",
    source := calling [] ["    set s = s +wrap i;", "    let t = s;"] },
  { name := "a callee that copies it after its sum",
    source := calling (over "late" ["  set p^ = p^ +wrap v;", "  let t = p^;"]) ["    late(p: &s, v: i);"] },
  { name := "a callee that copies it beside its mark",
    source := calling (over "mark" ["  let t = p^;", "  set p^ = 7_u64;"]) ["    mark(p: &s, v: i);"] },
  { name := "a copy that nothing reads after a sum in one arm",
    source := calling [] ["    if i == 2_u64 {", "      set s = s +wrap i;", "    }", "    let t = s;"] },
  { name := "the same in two statements",
    source := mainOf ["  let c = 0_u64;", "  let s = 10_u64;", "  if c == 0_u64 {", "    let t = s;", "  }",
      "  if c == 0_u64 {", "    set s = 7_u64;", "  }"], first := [2], run := true },
  { name := "a difference that nothing reads", source := unreadDifference, first := [2], run := true },
  { name := "the same of a temporary",
    source := twoSides ["    let t = s;", "    let d = t - 1_u64;", "    set s = s +wrap 3_u64;"],
    first := [2], run := true }]

/-! ## The sites -/

def siteAt (src : Source) (fn : String) (first : SPos) (run : Bool) : Option SourceSite :=
  (sitesOf DerivedSites.params src).find? fun s => s.fn == fn && s.first == first && (s.form == .run) == run

/-- The read and write of `s` straddle the write of `t`, so sharing either
cell's origins with the other changes at least one answer [PAR-4]. -/
private def twoCellCopies (before : Bool) : Source :=
  let copy := "    let copied_t = t;"
  let update := "    set t = t +wrap 1_u64;"
  mainOf (["  let s = 10_u64;", "  let t = 1_u64;"] ++ times 2
    (["    let copied_s = s;"] ++ (if before then [copy, update] else [update, copy]) ++
      ["    set s = s +wrap 1_u64;"]))

private def twoCellReads (before : Bool) : Option (Bool × Bool) := do
  let src := twoCellCopies before
  let f ← src.fn? "main"
  let c := MemberCtx.of DerivedSites.params src f [] (.iteration [2]) [binderName "s" [0], binderName "t" [1]]
  return (c.valueTaken 0 [2, 0, 0], c.valueTaken 1 [2, 0, if before then 1 else 2])

#guard twoCellReads false == some (true, false)
#guard twoCellReads true == some (true, true)
#guard (siteAt (twoCellCopies false) "main" [2] false).isNone
#guard (siteAt (twoCellCopies true) "main" [2] false).isSome

private def nestedCopy (before : Bool) (after : List String := []) : Source :=
  let copy := ["    let t = s;"]
  mainOf ("  let s = 0_u64;" :: times 2 (
    (if before then copy else []) ++
    ["    for (j in 0_u64..2_u64) {", "      set s = s +wrap 1_u64;", "    }"] ++
    (if before then [] else copy) ++ after))

#guard (siteAt (nestedCopy false) "main" [1] false).isNone
#guard (siteAt (nestedCopy true) "main" [1] false).isSome
#guard (siteAt (nestedCopy false ["    set s = s +wrap 1_u64;"]) "main" [1] false).isSome

/-- The inner loop's next iteration cannot justify a read of its last write
whose value reaches no write. -/
private def copyInsideInnerLoop (hi : Nat) (before : Bool) : Source :=
  let copy := ["      let t = s;"]
  mainOf ("  let s = 0_u64;" :: times 2 (
    [s!"    for (j in 4_u64..{hi}_u64) \{"] ++
    (if before then copy else []) ++ ["      set s = s +wrap 1_u64;"] ++
    (if before then [] else copy) ++ ["    }"]))

#guard (siteAt (copyInsideInnerLoop 5 false) "main" [1] false).isNone
#guard (siteAt (copyInsideInnerLoop 5 true) "main" [1] false).isSome
#guard (siteAt (copyInsideInnerLoop 6 false) "main" [1] false).isNone
#guard (siteAt (copyInsideInnerLoop 6 true) "main" [1] false).isSome

private def rereadsInNextIteration (rebind late : Bool) : Source :=
  calling [] ((if rebind then ["    let old = 0_u64;"] else []) ++
    ["    for (j in 0_u64..2_u64) {", if rebind then "      set old = s;" else "      let old = s;",
    "      set s = old +wrap 1_u64;"] ++ (if late then ["      let t = s;"] else []) ++ ["    }"])

#guard (siteAt (rereadsInNextIteration false true) "main" [1] false).isNone
#guard (siteAt (rereadsInNextIteration false false) "main" [1] false).isSome
#guard (siteAt (rereadsInNextIteration true true) "main" [1] false).isNone
#guard (siteAt (rereadsInNextIteration true false) "main" [1] false).isSome

/-- What is wrong with the site of an accepted program. -/
def Accepted.problem (a : Accepted) : Option String :=
  match siteAt a.source "main" a.first false with
  | none => some s!"{a.name}: no site"
  | some s =>
    let got := (s.cells DerivedSites.params a.source).map fun c => (c.root, c.how.key)
    if got == a.cells.map (fun (x, i, key) => cell x i key) then none else some s!"{a.name}: {reprStr got}"

/-- Whether the obligations of a refused program's members are proved. -/
def Refused.provesAll (r : Refused) : Bool :=
  let ms : List SoloMember :=
    if r.run then ({ fn := r.fn, first := r.first, count := 2 } : SourceSite).solo else [.iteration r.first]
  (r.source.fn? r.fn).any fun f => ms.all fun m => (memberOf DerivedSites.params r.source f [] m).any (·.2)

def Refused.problem (r : Refused) : Option String :=
  if (siteAt r.source r.fn r.first r.run).isSome then some s!"{r.name}: a site"
  else if r.provesAll != r.proved then some s!"{r.name}: the obligations are proved: {r.provesAll}"
  else none

/-- A program with an accumulation by a call in a certified loop: the
certificate counts none [PAR-3]. -/
def certified : Source :=
  SiteCertificates.fill [] ["add(p: &sum, v: i);"] (before := adder) (first := ["  let sum = 0_u64;"])

/-! ## The runs -/

def Accepted.program (a : Accepted) : Program := { name := a.name, source := a.source, watch := a.watch }

/-- A code whose launches list the cells given in place of their own. -/
structure Forced where
  code : SiteCode
  cells : List Cell

instance : Code Forced SourcePt where
  entry c := Code.entry c.code
  rowAt c pt act := match Code.rowAt c.code pt act with
    | .finish (.overlap ms _ next) => .finish (.overlap ms c.cells next)
    | r => r

/-- The loop at `first` of a source, or the two statements there, with `s`, its
first binding, made a cell. -/
def forced (src : Source) (first : SPos) (how : CellBy) (run : Bool := false) : Forced :=
  { code := ⟨codeOf src, [{ fn := "main", first, form := if run then .run else .loop, count := if run then 2 else 1 }]⟩,
    cells := how.family?.toList.map fun family => { cell := Place.binding ([], 0) (binderName "s" [0]), family } }

def byRow (row : String) : CellBy :=
  match OpFamily.ofSpelling? row with
  | some (.op o) => .op o (.int 64 false)
  | _ => .mark (.int 64 false 0)

/-- The ends of a forced code under each schedule, with the last values
watched. -/
def ends (c : Forced) (env : Env) (ps : List Place) : List (Option (List (Option Held) × Machine SourcePt)) :=
  let start := Machine.start c
  let w : Watching := ⟨ps, []⟩
  picks.map fun pick =>
    (along c env.unordered pick (fun _ => true) w fuel true (last w w.none start) start).map
      fun (_, vs, m) => (vs.values, m)

/-- `a` of the program whose temporary is read after the write, on every
schedule. -/
def elementsAre (env : Env) (vs : List Int) : Bool :=
  (ends (forced readAfter [2] (byRow "+wrap")) env [Place.binding ([], 0) (binderName "a" [1])]).all fun
    | some (got, m) => m.ended.isSome && got == [some (cells vs)]
    | none => false

/-- Whether a program with `s` made a cell ends in order and, taken, has a member
that stops at the statement at `at_`. -/
def stopsAt (src : Source) (first : SPos) (how : CellBy) (at_ : SPos) (run : Bool := false) : Bool :=
  let c := forced src first how run
  ((ends c {} []).all fun e => e.any (·.2.ended.isSome)) &&
    (ends c taking []).all fun e => e.any fun (_, m) => m.ended.isNone &&
      m.strands.any fun st => st.member && st.frames.any (·.point.pos == at_)

def controls : List (String × Bool) := [
  ("in order the elements are the sums before each iteration", elementsAre {} [10, 11, 12, 13]),
  ("taken they are the copies' first values", elementsAre taking [0, 0, 0, 0]),
  ("a member that copies an unmarked cell stops", stopsAt copyBesideMark [1] (.mark (.int 64 false 7)) [1, 0, 0]),
  ("a member that subtracts from the identity stops",
    stopsAt unreadDifference [2] (byRow "+wrap") [2, 0, 0] (run := true))]

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
def problems (_ : Unit) : List String :=
  branchingProblem ++ accepted.filterMap Accepted.problem ++ refused.filterMap Refused.problem ++
    (if SiteCertificates.outcome certified == [("PAR-3: write sum, write sum", false)] then []
      else [s!"a call in a certified loop: {SiteCertificates.outcome certified}"]) ++
    controls.filterMap fun (what, ok) => if ok then none else some s!"not so: {what}"

#eval show IO Unit from do
  unless (problems ()).isEmpty do throw <| IO.userError ("\n".intercalate (problems ()))

#eval show IO Unit from do
  let wrongs := accepted.flatMap fun a => wrong a.program
  unless wrongs.isEmpty do throw <| IO.userError ("\n".intercalate wrongs)


/- [PAR-4] requires the old value on every incoming path. Only the arm
that calls add needs a fresh read. -/
private def acrossCall (refresh : Bool) : Source :=
  calling (adder ++ over "step" (["  let t = p^;", "  if v == 1_u64 {", "    add(p: p, v: v);"] ++
    (if refresh then ["    set t = p^;"] else []) ++ ["  }", "  set p^ = t +wrap 1_u64;"]))
    ["    step(p: &s, v: i);"]

/- The first trip takes the continue edge after a write. The second
trip uses the saved sum. Only a new sum on the edge can include the write. -/
private def acrossContinue (refresh : Bool) : Source :=
  calling adder (["    let t = s +wrap i;", "    for (j in 0_u64..2_u64) {", "      if j == 0_u64 {",
    "        add(p: &s, v: 1_u64);"] ++ (if refresh then ["        set t = s +wrap i;"] else []) ++
    ["        continue;", "      }", "      let copied = t;", "      set s = copied;", "      break;", "    }"])

/- [REF-1] Both copies lead to p's referent. It may supply the old
value but cannot also supply the amount, even via a value argument. -/
private def throughCopies (body : List String) : Source :=
  calling (adder ++ over "step" (["  let q = p;", "  let r = q;"] ++ body)) ["    step(p: &s, v: i);"]

private def freshCases : List Accepted := [
  { name := "refresh after the conditional call", source := acrossCall true, watch := sumTo 15 },
  { name := "refresh the sum before continue", source := acrossContinue true, watch := sumTo 20 },
  { name := "old value through two reference copies",
    source := throughCopies ["  let t = r^;", "  set p^ = v +wrap t;"], watch := sumTo 16 }]

private def dependentCases : List Refused := [
  { name := "one arm invalidates the old value", source := acrossCall false },
  { name := "continue carries a stale sum", source := acrossContinue false },
  { name := "two copies also supply the amount",
    source := throughCopies ["  let t = r^;", "  set p^ = q^ +wrap t;"] },
  { name := "the forwarded cell also supplies a value argument",
    source := throughCopies ["  let t = r^;", "  add(p: p, v: t);"] }]

#eval show IO Unit from do
  let errors := dependentCases.filterMap Refused.problem
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

#eval show IO Unit from do
  let errors := freshCases.filterMap Accepted.problem ++ freshCases.flatMap fun a => wrong a.program
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

end AccumulatedForms
