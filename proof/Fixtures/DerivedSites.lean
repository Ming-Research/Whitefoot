import Whitefoot.SourceSites

/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests. A binding can
accumulate by one row or one mark [PAR-4]. A line marked
#2149, #2166, #2167 or #2190 shows a limit of the model.
[PAR-1] permits the site, and the model does not derive it yet. The same holds where a reference
that one member hands back may have ended
(`research/investigations/spec-redesign/LEAN-L12/2116.md`). -/

namespace DerivedSites

open Kernel

def programOf (lines : List String) : Source := readSource (.node "program" (judgedItems (linesBytes lines)))

def mainOf (body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;",
    "fn main() -> status: std::process::ExitStatus pure {"] ++
    body ++ ["  return exit_status(code: 0_u8);", "}"])

/-- A site as it is listed: where it starts, how many statements it holds and
its form. -/
abbrev Listed := SPos × Nat × SiteForm

/-- Extend the second case's resolution to `imin`, `bxor`, the prelude's Boolean
constructors and the struct of the invariant example. -/
def params : RowParams :=
  { secondCaseParams with
    callee := fun src path =>
      match src.expand path with
      | ["imin"] => .operation "imin"
      | ["bxor"] => .operation "bxor"
      | ["True"] => .construction 1 []
      | ["False"] => .construction 0 []
      | ["Index"] => .construction 0 ["value"]
      | _ => secondCaseParams.callee src path }

def derived (src : Source) : List Listed :=
  (sitesOf params src).map fun s => (s.first, s.count, s.form)

def array (x : String) (n : Nat) : String := s!"  let {x} = array_filled::<u64, {n}>(value: 0_u64);"
def times (n : Nat) (body : List String) : List String := [s!"  for (i in 0_u64..{n}_u64) \{"] ++ body ++ ["  }"]
def words : List String := ["  let x = 0_u64;", "  let y = 0_u64;"]

/-- Two array writes at written offsets, after the array. -/
def two (i j : Nat) : Source := mainOf [array "a" 3, s!"  set a[{i}_u64] = 1_u64;", s!"  set a[{j}_u64] = 2_u64;"]

/-- `ask` returns only where its argument is below three. `write` calls it after
the statements `before`, and the statements `after` follow. -/
def bounded (before : List String) (after : List String := ["  set a^[k] = 1_u64;"]) : Source :=
  programOf (["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {", "  if k < 3_u64 {",
    "    return unit;", "  }", "  loop {", "  }", "}",
    "fn write(a: &Array<u64, 3>, k: u64) -> result: unit writes(a) {"] ++ before ++
    ["  ask(k: k);"] ++ after ++ ["  return unit;", "}"])

/-- Each iteration writes its own element after an inner loop with the header
`header`, which reads the element at `x`. -/
def held (header : List String) (x : String) : Source :=
  mainOf ([array "a" 3, array "c" 3] ++ times 3 (["    let j = 0_u64;"] ++ header ++
    [s!"      let v = c[{x}];", "      set j = q;", "    }", "    set a[i] = j;"]))

/-- An inner loop over `q` with an invariant. -/
def noted (invariant_ : String) : List String :=
  ["    for (", "      q in 0_u64..3_u64,", "      invariant below: " ++ invariant_, "    ) {"]

/-- A loop whose invariant says that `k` is below `n`. -/
def low (n : String) : List String :=
  ["  for (", "    q in 0_u64..3_u64,", "    invariant low: k < " ++ n, "  ) {", "    let v = q;", "  }"]

def unlessBelow : List String := ["  if 3_u64 <= k {", "    return unit;", "  }"]

/-- A call after which `words` is at least one, then a loop whose certificate
needs that, with the requirement `clause`. -/
def rowed (clause : String) : Source :=
  programOf (["fn need(w: u64) -> result: unit pure contract {", "  ensures 1_u64 <= w;", "} {", "  if 1_u64 <= w {",
    "    return unit;", "  }", "  loop {", "  }", "}",
    "fn fill(a: &Array<u64, 64>, words: u64) -> result: unit writes(a) contract {", "  requires words <= 8_u64;"] ++
    (if clause.isEmpty then [] else [clause]) ++ ["} {", "  need(w: words);", "  for (", "    i in 0_u64..8_u64,",
      "    apart(p, q) {", "      use words times (p + 1_u64 <= q);", "    }", "  ) {", "    let o = words * i;",
      "    if o < 64_u64 {", "      set a^[o] = i;", "    }", "  }", "  return unit;", "}"])

/-- `r` leads to `a`, and each iteration writes the element `x`. -/
def through (x : String) : Source :=
  mainOf ([array "a" 3, "  let r = &a;"] ++ times 3 [s!"    set {x} = i;"])

/-- `r` leads to the element of `a` at `k`, which is 1 where `r` is formed; the
lines `after` follow. -/
def elementAt (after : List String) : Source :=
  mainOf ([array "a" 3, "  let k = 1_u64;", "  let r = &a[k];"] ++ after)

/-- The function `part`: the lines `body` over an array of six and two offsets
of it, `lo` at most one and `hi` four at the least. -/
def part (body : List String) : List String :=
  ["fn part(lo: u64, hi: u64) -> result: unit pure {", array "a" 6] ++
    (["6_u64 < hi", "1_u64 < lo", "hi < 4_u64"].flatMap fun c => [s!"  if {c} \{", "    return unit;", "  }"]) ++
    body ++ ["  return unit;", "}"]

def between (body : List String) : Source := programOf (part body)

/-- `r` leads to the run of `a` from 2 up to 6, and `q` to the part of that run
from its 1 up to its 3. -/
def partOfRun : List String := ["  let r = &a[2_u64..6_u64];", "  let q = &r^[1_u64..3_u64];"]

/-- Both ranges start at zero. The second zero must match at the inner step. -/
def nestedAtZero (index : String) : Source :=
  mainOf ([array "a" 4, "  let r = &a[0_u64..4_u64];", "  let q = &r^[0_u64..2_u64];"] ++
    times 2 [s!"    set q^[{index}] = i;"])

/-- An array of six, then the lines `body`. -/
def six (body : List String) : Source := mainOf (array "a" 6 :: body)

/-- `pour` has the lines `body` over two reference parameters. -/
def pour (row : String) (body : List String) : Source :=
  programOf ([s!"fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit {row} \{"] ++ body ++
    ["  return unit;", "}"])

/-- Two statements that write one element, the first where `test` holds and the
second where `x` is four at the least. -/
def split (test : String) : Source :=
  programOf (["fn split(a: &Array<u64, 3>, x: u64) -> result: unit writes(a) {", s!"  if {test} \{",
    "    set a^[0_u64] = 1_u64;", "  }", "  if 4_u64 <= x {", "    set a^[0_u64] = 2_u64;", "  }", "  return unit;", "}"])

/-- The lines `body` over a parameter that is a run of at least two arrays. -/
def rows (body : List String) : Source :=
  programOf (["fn pour(r: &[Array<u64, 4>]) -> result: unit writes(r) contract {", "  requires 2_u64 <= r^.len;", "} {"] ++
    body ++ ["  return unit;", "}"])

/-- `x` is assigned what `callee` returns, beside an assignment of `y`. -/
def taking (callee : String) : Source :=
  programOf (["fn one() -> result: u64 pure {", "  return 1_u64;", "}", "fn main() -> result: u64 pure {"] ++
    words ++ [s!"  set x = {callee}();", "  set y = 1_u64;", "  return y;", "}"])

/-- `r` starts at `x`, and in a branch leads to the first element of `a`, by the
branch's own `t`; the statements `before` and `after` stand beside that. -/
def aliased (before after : List String) : Source :=
  mainOf (["  let x = 0_u64;", array "a" 3, "  let r = &x;"] ++ before ++
    ["  if x == 0_u64 {", "    let t = &a[0_u64];", "    set r = t;", "  }"] ++ after)

/-- An assignment of all of `a`. -/
def refill : String := "  set a = array_filled::<u64, 3>(value: 1_u64);"

-- The longest run starting at the declaration of r already includes the
-- refill. Judge the refill and the branch alone as well.
#guard !sitePermitted params (aliased [refill] []) { fn := "main", first := [3], count := 2 }

/-- `main` with other functions before it. -/
def mainWith (others body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;"] ++ others ++
    ["fn main() -> status: std::process::ExitStatus pure {"] ++ body ++ ["  return exit_status(code: 0_u8);", "}"])

/-- A loop of four iterations after `let s = 10;` and the lines `before`. -/
def summing (before body : List String) : Source := mainOf (before ++ ["  let s = 10_u64;"] ++ times 4 body)

/-- Each iteration adds its number to `s`. -/
def add : String := "    set s = s +wrap i;"

def markFound : Source :=
  mainOf ("  let found = False();" :: times 2 ["    set found = True();"])

/-- Only the return of `settled` establishes the invariant of `Index`.
The conditional must discharge its obligations without that return. -/
def afterSettled (rhs : String) : Source :=
  programOf ["struct Index {", "  value: u64;", "  invariant bounded(index): index.value < 4_u64;", "}",
    "fn settled(value: u64) -> result: unit pure contract {", "  ensures value < 4_u64;", "} {",
    "  if value < 4_u64 {", "    return unit;", "  }", "  loop {", "  }", "}",
    "fn example(x: u64, flag: Bool) -> result: unit pure {",
    "  let one = settled(value: x);", "  if flag {", s!"    let idx = {rhs};", "  }", "  return unit;", "}"]

def constructsIndex : Source := afterSettled "Index(value: x)"

#eval show IO Unit from do
  let some f := constructsIndex.fn? "example" | throw <| IO.userError "missing example"
  let m := SoloMember.statement [0] [1]
  let c := MemberCtx.of params constructsIndex f [] m
  let reasons := m.unproved params constructsIndex f (soloCode params constructsIndex f [m])
  unless !c.owesNothing && reasons.contains "an invariant or a certificate" && !c.proved do
    throw <| IO.userError s!"Index invariant missed: shortcut {c.owesNothing}, reasons {reasons}, proved {c.proved}"

-- A resolver that does not know the initializer cannot supply its type.
#guard (sitesOf { params with callee := fun src path =>
  if path == ["False"] then .unresolved "unknown initializer" else params.callee src path } markFound).isEmpty

/-- A function whose own binding has the name of the cell. -/
def twice : List String :=
  ["fn twice(k: u64) -> result: u64 pure {", "  let s = k;", "  set s = s +wrap k;", "  return s;", "}"]

/-- A function that only reads its argument's referent. -/
def look : List String := ["fn look(r: &u64) -> result: u64 reads(r) {", "  let v = r^;", "  return v;", "}"]

/-- `total` adds what its reference parameter leads to, three times. -/
def totalling : Source :=
  mainWith (["fn total(r: &u64) -> result: u64 reads(r) {", "  let s = 0_u64;"] ++
      times 3 ["    let v = r^;", "    set s = s +wrap v;"] ++ ["  return s;", "}"])
    ["  let a = 7_u64;", "  let t = total(r: &a);"]

/-- Two iterations, each of an inner loop that adds. -/
def nested : Source :=
  mainOf ("  let s = 10_u64;" :: times 2 ["    for (j in 0_u64..3_u64) {", "      set s = s +wrap j;", "    }"])

/-- A conditional that writes `s` beside another statement. Forming `&s` in
the same run keeps `s` out of its accumulated cells. -/
def beside (inside other : List String) (withRef : Bool := true) : Source :=
  mainOf (["  let c = 0_u64;", "  let s = 1_u64;", "  let y = 0_u64;", "  let z = 5_u64;"] ++
    (if withRef then ["  let r = &s;"] else []) ++ ["  if c == 0_u64 {"] ++ inside ++ ["  }"] ++ other)

def addOne : String := "    set s = s +wrap 1_u64;"

/-- The run of the first two statements. -/
def lets : Listed := ([0], 2, .run)

-- Copying the name reads the variable [PAR-1], even across a third member.
-- Ask about the whole run so a shorter run cannot hide the conflict.
def copyBeside (first last : String) : Bool :=
  sitePermitted params (mainOf (words ++ ["  let r = &x;", first, "  let z = 2_u64;", last]))
    { fn := "main", first := [3], count := 3 }

#guard !copyBeside "  let q = r;" "  set r = &y;"
#guard !copyBeside "  set r = &y;" "  let q = r;"

/-- Programs whose sites and executions are both checked (see `MemberProbe`). -/
def afterWrap : Source :=
  mainOf (array "a" 2 :: times 2 ["    if i == 0_u64 {", "      let t = i +wrap 1_u64;",
    "      let u = t;", "    }", "    set a[0_u64] = i;"])

def oneWrite : Source :=
  mainOf (array "a" 3 :: times 3 ["    if i == 1_u64 {", "      set a[0_u64] = i;", "    }"])

def wholeWrite : Source :=
  mainOf (array "a" 3 :: times 3 ["    if i == 1_u64 {", "      let x = a[0_u64];",
    "      set a = array_filled::<u64, 3>(value: x);", "    }"])

def laterRead : Source :=
  mainOf (array "a" 3 :: times 3 ["    if i == 1_u64 {", "      set a = array_filled::<u64, 3>(value: i);", "    }",
    "    if i == 2_u64 {", "      let x = a[0_u64];", "    }"])

def expected : List (String × Source × List Listed) := [
  ("each iteration writes its own element", mainOf (array "a" 3 :: times 3 ["    set a[i] = i;"]), [([1], 1, .loop)]),
  ("each iteration writes one element", mainOf (array "a" 3 :: times 3 ["    set a[0_u64] = i;"]), []),
  ("an element beside the binder's", mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    [([1], 1, .loop)]),
  ("the same by a wrapping sum that does not wrap [OP-17]", mainOf (array "a" 4 ::
    times 3 ["    let k = i +wrap 1_u64;", "    if k < 4_u64 {", "      set a[k] = i;", "    }"]), [([1], 1, .loop)]),
  ("the same bounded by the sum's own facts alone (#2190)",
    mainOf (array "a" 4 :: times 3 ["    let k = i +wrap 1_u64;", "    set a[k] = i;"]), []),
  ("a multiple of the binder's",
    mainOf (array "a" 6 :: times 3 ["    let k = i * 2_u64;", "    set a[k] = i;"]), [([1], 1, .loop)]),
  ("an offset each iteration computes alike",
    mainOf (array "a" 3 :: times 3 ["    let k = i - i;", "    set a[k] = i;"]), []),
  -- The branch and the write can run together within one iteration.
  -- The writes of different iterations still conflict.
  ("a wrapping sum in one arm cannot make the writes after it mutually exclusive",
    afterWrap, [([1, 0, 0], 2, .run)]),
  ("a bound only an earlier member establishes", bounded [], []),
  ("a construction relying on an earlier member's postcondition", constructsIndex, []),
  ("the same conditional without the construction", afterSettled "x", [lets]),
  ("the same bound before the run", bounded unlessBelow, [([1], 2, .run)]),
  ("a member whose obligation needs its inner loop's invariant", held (noted "j <= q") "j",
    [([0], 2, .run), ([2], 1, .loop)]),
  ("a member whose inner loop states an invariant nothing needs", held (noted "j <= q") "q",
    [([0], 2, .run), ([2], 1, .loop), ([2, 0, 1, 0, 0], 2, .run)]),
  ("one whose inner loop states what does not hold", held (noted "j < q") "q",
    [([0], 2, .run), ([2, 0, 1, 0, 0], 2, .run)]),
  ("an inner invariant that only an earlier member gives", bounded [] (low "3_u64"), [([1], 1, .loop)]),
  ("the same given before the run", bounded unlessBelow (low "3_u64"), [([1], 2, .run), ([2], 1, .loop)]),
  ("a local invariant that only an earlier member gives, which nothing needs",
    bounded [] ["  if k != 7_u64 {", "    let gap = 0_u64;", "    invariant low: k < 3_u64;", "  }"], [([0], 2, .run)]),
  ("one that a subscript needs",
    bounded [] ["  if k != 7_u64 {", "    let gap = 0_u64;", "    invariant low: k < 3_u64;", "    set a^[k] = 1_u64;", "  }"], []),
  ("an inner certificate that only an earlier member's fact gives", rowed "", [([1], 1, .certified)]),
  ("an unrelated local invariant after the inner certificate needs the preceding member",
    bounded [] ["  if k != 7_u64 {", "    for (", "      i in 0_u64..2_u64,", "      apart(p, q) {",
      "      }", "    ) {", "      set a^[i] = i;", "    }", "    invariant low: k < 3_u64;", "  }"],
    [([0], 2, .run), ([1, 0, 0], 1, .certified)]),
  ("the same local invariant before the inner certificate, which does not need it",
    bounded [] ["  if k != 7_u64 {", "    invariant low: k < 3_u64;", "    for (", "      i in 0_u64..2_u64,",
      "      apart(p, q) {", "      }", "    ) {", "      set a^[i] = i;", "    }", "  }"],
    [([0], 2, .run), ([1, 0, 1], 1, .certified)]),
  ("the same given by a requirement", rowed "  requires 1_u64 <= words;", [([0], 2, .run), ([1], 1, .certified)]),
  ("a bound the inner binder's range gives", held ["    for (q in 0_u64..3_u64) {"] "q",
    [([0], 2, .run), ([2], 1, .loop), ([2, 0, 1, 0, 0], 2, .run)]),
  ("an offset no fact bounds", mainOf (array "a" 3 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]), []),
  ("an iteration that reads the next one's element",
    mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    let x = a[k];", "    set a[i] = x;"]), []),
  ("an iteration that leaves the loop",
    mainOf (array "a" 3 :: times 3 ["    if i == 1_u64 {", "      break;", "    }", "    set a[i] = 1_u64;"]), []),
  ("each iteration copies its element of another parameter",
    pour "reads(b), writes(a)" (times 3 ["    let x = b^[i];", "    set a^[i] = x;"]), [([0], 1, .loop)]),
  ("the same into one element",
    pour "reads(b), writes(a)" (times 3 ["    let x = b^[i];", "    set a^[0_u64] = x;"]), []),
  ("two parameters", pour "writes(a), writes(b)" ["  set a^[0_u64] = 1_u64;", "  set b^[0_u64] = 2_u64;"],
    [([0], 2, .run)]),
  ("a fixed element below the range",
    mainOf (array "a" 3 :: ["  for (i in 1_u64..3_u64) {", "    let x = a[0_u64];", "    set a[i] = x;", "  }"]),
    [([1], 1, .loop)]),
  ("a fixed element of the range", mainOf (array "a" 3 :: times 3 ["    let x = a[0_u64];", "    set a[i] = x;"]), []),
  ("one element written where one iteration goes",
    oneWrite, [([1], 1, .loop)]),
  ("the same where two do",
    mainOf (array "a" 3 :: times 3 ["    if i < 2_u64 {", "      set a[0_u64] = i;", "    }"]), []),
  ("a whole array written where one iteration goes, beside a read of one element there",
    wholeWrite, [([1], 1, .loop)]),
  ("the read where another iteration goes",
    laterRead, [([1, 0, 0], 2, .run)]),
  ("two statements apart by the conditions of their branches", split "x < 4_u64", [([0], 2, .run)]),
  ("two whose conditions one value meets", split "x < 5_u64", []),
  ("two elements", two 0 1, [([1], 2, .run)]),
  ("one element twice", two 1 1, []),
  ("a conditional beside an assignment",
    mainOf (words ++ ["  if x == 0_u64 {", "    set x = 1_u64;", "  }", "  set y = 2_u64;"]), [lets, ([2], 2, .run)]),
  ("a conditional that writes the same binding",
    mainOf (words ++ ["  if x == 0_u64 {", "    set y = 1_u64;", "  }", "  set y = 2_u64;"]), [lets]),
  ("two loops, each a site inside the run of both",
    mainOf ([array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]),
    [lets, ([2], 2, .run), ([2], 1, .loop), ([3], 1, .loop)]),
  ("a statement that declares a reference",
    mainOf (words ++ ["  let r = &x;", "  set y = 1_u64;"]), [lets, ([2], 2, .run)]),
  ("one that rebinds a reference",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let z = 1_u64;"]), [lets, ([3], 2, .run)]),
  ("one that rebinds it in a branch",
    mainOf (words ++ ["  let r = &x;", "  if x == 0_u64 {", "    set r = &y;", "  }", "  let z = 1_u64;"]),
    [lets, ([3], 2, .run)]),
  ("two rebound in a branch, by members inside a member",
    mainOf (words ++ ["  let r = &x;", "  let q = &y;", "  if x == 0_u64 {", "    set r = &y;", "    set q = &x;", "  }",
      "  let z = 1_u64;"]), [lets, ([2], 2, .run), ([4], 2, .run), ([4, 0, 0], 2, .run)]),
  ("a reference to an element beside a write of the element",
    mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a[0_u64] = 1_u64;"], [([1], 2, .run)]),
  ("a second name of a reference parameter beside a write of a local",
    programOf ["fn f(q: &u64) -> result: u64 reads(q) {", "  let x = 0_u64;", "  set x = 1_u64;", "  let r = q;",
      "  return r^;", "}"], [([1], 2, .run)]),
  ("a second name of the branch's own reference beside a declaration", aliased [] ["  let z = 1_u64;"],
    [lets, ([3], 2, .run)]),
  ("that one beside a write of the whole array", aliased [] [refill], [lets]),
  ("the same after the write", aliased [refill] [], [lets, ([2], 2, .run)]),
  ("a reference to an element after a write of the whole array", mainOf [array "a" 3, refill, "  let r = &a[0_u64];"], []),
  ("the same before the write", mainOf [array "a" 3, "  let r = &a[0_u64];", refill], []),
  ("a reference to what a branch moves away and fills again",
    mainOf ["  let x = 0_u64;", array "a" 3, "  if x == 0_u64 {", "    let b = move a;", "  " ++ refill, "  }",
      "  let r = &a;"], [lets]),
  ("a reference beside a move of its referent", mainOf [array "a" 3, "  let r = &a;", "  let b = move a;"], []),
  ("a second name of an outer reference beside a write of the element",
    mainOf [array "a" 3, "  let q = &a[0_u64];", "  let r = q;", "  set a[0_u64] = 1_u64;"], [([2], 2, .run)]),
  ("a second name of an outer reference beside a write of the whole array",
    mainOf [array "a" 3, "  let q = &a[0_u64];", "  let r = q;", refill], []),
  ("a declaration that may deliver a reference to its own binding",
    mainOf (words ++ ["  let r = if x == 0_u64 {", "    let t = 1_u64;", "    give &t;", "  } else {", "    give &y;",
      "  }", "  let z = 1_u64;"]), [lets]),
  ("a branch that rebinds a reference and then ends it",
    mainOf ["  let x = 0_u64;", array "a" 3, "  let r = &x;", "  if x == 0_u64 {", "    set r = &a[0_u64];", "  " ++ refill,
      "  }", "  let z = 1_u64;"], [lets]),
  ("one that rebinds a reference to its own binding",
    mainOf ["  let x = 0_u64;", array "a" 3, "  let r = &x;", "  if x == 0_u64 {", "    let t = 1_u64;", "    set r = &t;",
      "  }", "  let z = 1_u64;"], [lets]),
  ("one that may leave a reference that ended as it was",
    mainOf ["  let x = 0_u64;", array "a" 3, "  let r = &a[0_u64];", refill, "  if x == 0_u64 {", "    set r = &x;",
      "  }", "  let z = 1_u64;"], [lets]),
  ("two that rebind one reference", mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  set r = &x;"]), [lets]),
  ("one that declares a reference beside one that uses it", mainOf (words ++ ["  let r = &x;", "  let z = r^;"]), [lets]),
  ("one that rebinds a reference beside one that uses it",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let z = r^;"]), [lets]),
  ("iterations that rebind an outer reference", mainOf (words ++ ["  let r = &x;"] ++ times 2 ["    set r = &y;"]), [lets]),
  ("one that leaves the reference as it is", mainOf (words ++ ["  let r = &x;"] ++ times 2 ["    let z = i;"]),
    [lets, ([2], 2, .run), ([3], 1, .loop)]),
  ("an element through an outer reference that is no parameter", through "r^[i]", [([2], 1, .loop)]),
  ("the same element by its own name", through "a[i]", [([1], 2, .run), ([2], 1, .loop)]),
  ("one element through the reference", through "r^[0_u64]", []),
  ("an element through a copy of the reference",
    mainOf ([array "a" 3, "  let r = &a;", "  let q = r;"] ++ times 3 ["    set q^[i] = i;"]), [([3], 1, .loop)]),
  ("the same through a copy the iteration makes",
    mainOf ([array "a" 3, "  let r = &a;"] ++ times 3 ["    let q = r;", "    set q^[i] = i;"]), [([2], 1, .loop)]),
  ("one element through the reference beside another by its name",
    mainOf [array "a" 3, "  let r = &a;", "  set r^[1_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"], [([2], 2, .run)]),
  ("the same element through both",
    mainOf [array "a" 3, "  let r = &a;", "  set r^[1_u64] = 1_u64;", "  set a[1_u64] = 2_u64;"], []),
  ("a reference to one element beside another element",
    elementAt ["  set r^ = 1_u64;", "  set a[2_u64] = 2_u64;"], [lets, ([3], 2, .run)]),
  ("the same element by its name",
    elementAt ["  set r^ = 1_u64;", "  set a[1_u64] = 2_u64;"], [lets]),
  ("the element the reference was formed for, the offset's binding assigned since",
    elementAt ["  set k = 2_u64;", "  set r^ = 1_u64;", "  set a[2_u64] = 2_u64;"], [lets, ([3], 3, .run)]),
  ("a reference that some statement rebinds, a limit of the model (#2149)",
    mainOf ([array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;"] ++ times 3 ["    set r^[i] = i;"]), [lets]),
  ("a parameter that is a run, a limit of the model (#2149)",
    programOf (["fn pour(r: &[u64]) -> result: unit writes(r) contract {", "  requires 3_u64 <= r^.len;", "} {"] ++
      times 3 ["    set r^[i] = i;"] ++ ["  return unit;", "}"]), []),
  ("the same of arrays, each written whole (#2149)",
    rows (times 2 ["    set r^[i] = array_filled::<u64, 4>(value: i);"]), []),
  ("an element of it through a reference beside another (#2149)",
    rows ["  let e = &r^[0_u64];", "  set e^ = array_filled::<u64, 4>(value: 1_u64);",
      "  set r^[1_u64] = array_filled::<u64, 4>(value: 2_u64);"], []),
  ("a subscript of the reference itself, which is no form of the draft", through "r[i]", []),
  ("an element of a run each iteration's own", six ("  let r = &a[2_u64..6_u64];" :: times 3 ["    set r^[i] = i;"]),
    [([2], 1, .loop)]),
  ("one element of the run", six ("  let r = &a[2_u64..6_u64];" :: times 3 ["    set r^[0_u64] = i;"]), []),
  ("a run between two values",
    between ["  let n = hi - lo;", "  let r = &a[lo..hi];", "  for (i in 0_u64..n) {", "    set r^[i] = i;", "  }"],
    [([4], 2, .run), ([6], 1, .loop)]),
  ("two elements of one run formed twice",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"],
    [([4], 2, .run), ([6], 2, .run)]),
  ("one element of it",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"], [([4], 2, .run)]),
  ("two offsets of two runs not known to be one",
    between ["  let r = &a[lo..hi];", "  let q = &a[0_u64..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], [([4], 2, .run)]),
  ("one element of two runs, from two values of one binding",
    six ["  let k = 1_u64;", "  let r = &a[k..4_u64];", "  set k = 2_u64;", "  let q = &a[k..4_u64];",
      "  set r^[1_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"], [lets]),
  ("a run each iteration forms from a value it computes alike",
    between (times 2 ["    let m = lo + 1_u64;", "    let q = &a[m..hi];", "    set q^[i] = i;"]), [([4], 1, .loop)]),
  ("one element of it",
    between (times 2 ["    let m = lo + 1_u64;", "    let q = &a[m..hi];", "    set q^[0_u64] = i;"]), []),
  ("a run each iteration forms from two outer values",
    between (times 2 ["    let q = &a[lo..hi];", "    set q^[i] = i;"]), [([4], 1, .loop)]),
  ("one element of that run", between (times 2 ["    let q = &a[lo..hi];", "    set q^[0_u64] = i;"]), []),
  ("a run each iteration forms from a value of its own",
    between (times 2 ["    let m = i + 1_u64;", "    let q = &a[m..hi];", "    set q^[0_u64] = i;"]), []),
  ("a run formed from a binding each iteration assigns",
    six ("  let x = 0_u64;" :: times 3 ["    let q = &a[x..6_u64];", "    set x = 1_u64;", "    set q^[i] = i;"]), [lets]),
  ("elements of two runs that are apart",
    six ["  let r = &a[0_u64..2_u64];", "  let q = &a[2_u64..4_u64];", "  set r^[1_u64] = 1_u64;",
      "  set q^[0_u64] = 2_u64;"], [([1], 2, .run), ([3], 2, .run)]),
  ("elements of two runs that share one",
    six ["  let r = &a[0_u64..2_u64];", "  let q = &a[1_u64..4_u64];", "  set r^[1_u64] = 1_u64;",
      "  set q^[0_u64] = 2_u64;"], [([1], 2, .run)]),
  ("an element of a run beside one past it",
    six ["  let r = &a[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"], [([2], 2, .run)]),
  ("an element of a run beside itself",
    six ["  let r = &a[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set a[0_u64] = 2_u64;"], []),
  ("an element of a run beside one that no fact places",
    between ["  let r = &a[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set a[lo] = 2_u64;"], []),
  ("an element of a part of a run",
    six (partOfRun ++ times 2 ["    set q^[i] = i;"]), [([3], 1, .loop)]),
  ("one element of the part", six (partOfRun ++ times 2 ["    set q^[0_u64] = i;"]), []),
  ("two ranges starting at zero, the binder's element", nestedAtZero "i", [([3], 1, .loop)]),
  ("two ranges starting at zero, one element", nestedAtZero "0_u64", []),
  ("an element of the part beside one of the run before it",
    six (partOfRun ++ ["  set q^[0_u64] = 1_u64;", "  set r^[0_u64] = 2_u64;"]), [([3], 2, .run)]),
  ("the same beside the run's name for it",
    six (partOfRun ++ ["  set q^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"]), []),
  ("a call of a function with no source body (#2166)", taking "host_one", [lets]),
  ("a call of a function with one", taking "one", [lets, ([2], 2, .run)]),
  ("the binder's element, written by a call (#2167)",
    programOf (["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}",
      "fn main() -> result: u64 pure {", array "a" 3] ++ times 3 ["    put(s: &a[i], v: i);"] ++
      ["  let x = a[0_u64];", "  return x;", "}"]), []),
  ("a declaration by a conditional (#2149)",
    mainOf (words ++ ["  let z = if x == 1_u64 {", "    give 3_u64;", "  } else {", "    give 4_u64;", "  }",
      "  set y = 1_u64;"]), [lets]),
  ("the same without the reference", mainOf (words ++ ["  let z = 1_u64;", "  set y = 1_u64;"]),
    [([0], 3, .run)]),
  ("iterations that add to one binding", summing [] [add], [([1], 1, .loop)]),
  ("and write their own element", summing [array "a" 4] [add, "    set a[i] = i;"],
    [lets, ([2], 1, .loop), ([2, 0, 0], 2, .run)]),
  ("the old value as the right operand", summing [] ["    set s = i +wrap s;"], [([1], 1, .loop)]),
  ("a row written as a call", summing [] ["    let k = i +wrap 4_u64;", "    set s = imin(s, k);"], [([1], 1, .loop)]),
  ("one mark", summing [] ["    if i == 2_u64 {", "      set s = 7_u64;", "    }"], [([1], 1, .loop)]),
  ("a Bool initialized by False", markFound, [([1], 1, .loop)]),
  ("a mark that is a construction with no field",
    mainOf ("  let b = 0_u64 == 1_u64;" :: times 4 ["    if i == 2_u64 {", "      set b = True();", "    }"]),
    [([1], 1, .loop)]),
  ("two bindings, by two rows", summing ["  let t = 1_u64;"] [add, "    set t = t *wrap 3_u64;"],
    [lets, ([2], 1, .loop), ([2, 0, 0], 2, .run)]),
  ("adjacent statements that add to one binding",
    mainOf ["  let s = 1_u64;", "  set s = s +wrap 2_u64;", "  set s = 3_u64 +wrap s;"], [([1], 2, .run)]),
  ("iterations of a loop inside an iteration", nested, [([1], 1, .loop), ([1, 0, 0], 1, .loop)]),
  ("a callee's own binding of the same name",
    mainWith twice ("  let s = 10_u64;" :: times 4 ["    let v = twice(k: i);", "    set s = s +wrap v;"]),
    [([1], 1, .loop)]),
  ("a read through a reference parameter", totalling, [([1], 1, .loop)]),
  ("a sum its members also read", summing [array "a" 4] [add, "    set a[i] = s;"], [lets]),
  ("a sum a member's condition reads", summing [] ["    if s < 100_u64 {", "      set s = s +wrap 1_u64;", "    }"], []),
  ("a sum of itself", summing [] ["    set s = s +wrap s;"], []),
  ("a sum of another cell", summing ["  let t = 1_u64;"] ["    set s = s +wrap t;", "    set t = t +wrap 1_u64;"], [lets]),
  ("a sum a member forms a reference to", summing [] ["    let r = &s;", add], [([1, 0, 0], 2, .run)]),
  ("a sum passed to a call",
    mainWith look ("  let s = 10_u64;" :: times 4 ["    let v = look(r: &s);", "    set s = s +wrap 1_u64;"]), []),
  ("two rows on one binding", summing [] [add, "    set s = s *wrap 3_u64;"], []),
  ("two marks", summing [] ["    if i == 2_u64 {", "      set s = 7_u64;", "    } else {", "      set s = 8_u64;", "    }"], []),
  ("a mark and a row", summing [] [add, "    set s = 7_u64;"], []),
  ("a sum whose row is partial", summing [] ["    set s = s + i;"], []),
  ("a signed saturating sum, which is not associative",
    mainOf ("  let s = 1_i64;" :: times 4 ["    set s = s +sat 1_i64;"]), []),
  ("a site beside a binding its member reads", beside [addOne, "    set y = s;"] ["  set z = 2_u64;"],
    [([0], 4, .run), ([4], 3, .run)]),
  ("beside one its member writes otherwise", beside [addOne, "    set s = z;"] ["  let k = 2_u64;"],
    [([0], 4, .run), ([4], 3, .run)]),
  ("beside one its member reads through an outer reference",
    beside [addOne, "    set y = r^;"] ["  if z == 5_u64 {", "    let k = 1_u64;", "  }"],
    [([0], 4, .run), ([5], 2, .run)])]

/-- The cells of each site of a program: where it starts, and each cell with how
its members accumulate it. -/
def cellsOfSites (src : Source) : List (SPos × List (String × String)) :=
  (sitesOf params src).map fun s => (s.first, (s.cells params src).map fun c => (c.root, c.how.key))

/-- The binding `x` declared at statement `i` of the body, with a key. -/
def cell (x : String) (i : Nat) (key : String) : String × String := (binderName x [i], key)

/-- A statement that writes nothing declared outside it. -/
def readsOnly : List String := ["  if c == 0_u64 {", "    let k = 1_u64;", "  }"]

/-- `beside` where the member forms another reference from the outer one. -/
def renewed : Source := beside [addOne, "    let q = r;", "    set y = q^;"] readsOnly

/-- `total` with a reference parameter that a statement rebinds to `s`. -/
def rebound : Source :=
  mainWith (["fn total(r: &u64, p: &u64) -> result: unit reads(r), reads(p) {", "  let s = 0_u64;", "  let c = 0_u64;",
      "  set p = &s;", "  if c == 0_u64 {", addOne, "    let v = p^;", "  }"] ++ readsOnly ++ ["  return unit;", "}"])
    ["  let a = 7_u64;", "  total(r: &a, p: &a);"]

def listed : List (String × Source × List (SPos × List (String × String))) := [
  ("a Bool marked True", markFound, [([1], [cell "found" 0 "variant 1"])]),
  ("iterations that add to one binding", summing [] [add], [([1], [cell "s" 0 "+wrap u64"])]),
  ("two bindings", summing ["  let t = 1_u64;"] [add, "    set t = t *wrap 3_u64;"],
    [([0], []), ([2], [cell "s" 1 "+wrap u64", cell "t" 0 "*wrap u64"]),
      ([2, 0, 0], [cell "s" 1 "+wrap u64", cell "t" 0 "*wrap u64"])]),
  ("one mark", summing [] ["    if i == 2_u64 {", "      set s = 7_u64;", "    }"], [([1], [cell "s" 0 "7 u64"])]),
  ("a site beside a binding its member reads", beside [addOne, "    set y = s;"] ["  set z = 2_u64;"],
    [([0], []), ([4], [cell "z" 3 "2 u64"])]),
  ("beside one its member writes otherwise", beside [addOne, "    set s = z;"] ["  let k = 2_u64;"],
    [([0], []), ([4], [])]),
  ("beside one its member reads through an outer reference",
    beside [addOne, "    set y = r^;"] readsOnly, [([0], []), ([5], [])]),
  ("and through a reference formed from it", renewed, [([0], []), ([5], []), ([5, 0, 0], [])]),
  ("and through a rebound parameter", rebound, [([0], []), ([3], [])]),
  ("a reference formed in the run", beside [addOne] ["  let k = 2_u64;"], [([0], []), ([4], [])]),
  ("the same without the reference", beside [addOne] ["  let k = 2_u64;"] false,
    [([0], []), ([4], [cell "s" 1 "+wrap u64"])])]

#eval show IO Unit from do
  let problems := listed.filterMap fun (what, src, cells) =>
    let got := cellsOfSites src
    if got == cells then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- Whether the view of the statement at `here` of the function `fn` has a write
with no place, which is what keeps it out of a site. -/
def writesUnplaced (src : Source) (fn : String) (here : SPos) : Bool :=
  ((src.fn? fn).bind fun f => memberOf params src f [] (.statement here here)).any fun m =>
    m.1.accesses.any fun a => a.use == .write && a.place.isNone

-- A call of a function with no source body (#2166).
#guard writesUnplaced (taking "host_one") "main" [2]
#guard !writesUnplaced (taking "one") "main" [2]

-- What is below a parameter that is a run, by the parameter's name or through a
-- reference formed below it (#2149).
#guard writesUnplaced (rows ["  set r^[0_u64] = array_filled::<u64, 4>(value: 1_u64);"]) "pour" [0]
#guard writesUnplaced (rows ["  let e = &r^[1_u64];", "  set e^ = array_filled::<u64, 4>(value: 1_u64);"]) "pour" [1]

/-- A state whose value `n` is the sum of value `n - 1` with itself, and value 0
one of kind `first`: written out, value 64 names value 0 more than 10^19 times. -/
def doubled (first : NodeKind) : State (siteStateSetting (mainOf [])) :=
  { nodes := (List.range 65).reverse.map fun n =>
      { name := toString n, ty := MT.owned (.int 64 false)
        kind := if n == 0 then first else .val (.row "+wrap" [toString (n - 1), toString (n - 1)]) } }

def lastOf (first : NodeKind) (shared : Bool) : Option Nat :=
  Id.run (StateT.run' (valueNumber (fun x => shared && x == "0") (doubled first) 66 "64") {})

-- Each value is gone through once, whatever the first of them is.
#guard lastOf (.val .own) true == some 64
#guard lastOf (.val (.lit (.int 64 false 1))) false == some 64
#guard lastOf (.val .own) false == none
#guard lastOf (.ver .base) false == none

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, sites) =>
    let got := derived src
    if got == sites then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end DerivedSites
