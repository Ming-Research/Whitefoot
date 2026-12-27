import Whitefoot.SourceSites

/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests. A line marked
#2149, #2166, #2167 or #2190 is a limit of the model, not the draft's answer:
[PAR-1] permits the site, and the model does not derive it yet. -/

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

def derived (src : Source) : List Listed :=
  (sitesOf secondCaseParams src).map fun s => (s.first, s.count, s.form)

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

/-- The run of the first two statements. -/
def lets : Listed := ([0], 2, .run)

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
  ("a statement that binds a reference is no member (#2116)",
    mainOf (words ++ ["  let r = &x;", "  set y = 1_u64;"]), [lets]),
  ("nor is one that rebinds a reference (#2116)",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let z = 1_u64;"]), [lets]),
  ("nor one that rebinds it in a branch (#2116)",
    mainOf (words ++ ["  let r = &x;", "  if x == 0_u64 {", "    set r = &y;", "  }", "  let z = 1_u64;"]), [lets]),
  ("an iteration that rebinds an outer reference is no member (#2116)",
    mainOf (words ++ ["  let r = &x;"] ++ times 2 ["    set r = &y;"]), [lets]),
  ("one that leaves the reference as it is", mainOf (words ++ ["  let r = &x;"] ++ times 2 ["    let z = i;"]),
    [lets, ([3], 1, .loop)]),
  ("an element through an outer reference that is no parameter", through "r^[i]", [([2], 1, .loop)]),
  ("the same element by its own name", through "a[i]", [([2], 1, .loop)]),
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
    [([6], 1, .loop)]),
  ("two elements of one run formed twice",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"],
    [([6], 2, .run)]),
  ("one element of it",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"], []),
  ("two offsets of two runs not known to be one",
    between ["  let r = &a[lo..hi];", "  let q = &a[0_u64..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], []),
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
      "  set q^[0_u64] = 2_u64;"], [([3], 2, .run)]),
  ("elements of two runs that share one",
    six ["  let r = &a[0_u64..2_u64];", "  let q = &a[1_u64..4_u64];", "  set r^[1_u64] = 1_u64;",
      "  set q^[0_u64] = 2_u64;"], []),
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
    [([0], 3, .run)])]

/-- Whether the view of the statement at `here` of the function `fn` has a write
with no place, which is what keeps it out of a site. -/
def writesUnplaced (src : Source) (fn : String) (here : SPos) : Bool :=
  ((src.fn? fn).bind fun f => memberOf secondCaseParams src f [] (.statement here here)).any fun m =>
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
