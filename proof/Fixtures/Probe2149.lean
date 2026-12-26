import Whitefoot.SiteViewsFormed
import Whitefoot.SiteLaunches


/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests. A line marked
#2148 or #2166 is a limit of the model, not the draft's answer: [PAR-1] permits the
site, and the model does not derive it yet. -/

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

/-- `ask` returns only where its argument is below three, and `write` writes the
element at its own after the statements `before`. -/
def bounded (before : List String) : Source :=
  programOf (["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {", "  if k < 3_u64 {",
    "    return unit;", "  }", "  loop {", "  }", "}",
    "fn write(a: &Array<u64, 3>, k: u64) -> result: unit writes(a) {"] ++ before ++
    ["  ask(k: k);", "  set a^[k] = 1_u64;", "  return unit;", "}"])

/-- Each iteration writes its own element after an inner loop with the header
`header`, which reads the element at `x`. -/
def held (header : List String) (x : String) : Source :=
  mainOf ([array "a" 3, array "c" 3] ++ times 3 (["    let j = 0_u64;"] ++ header ++
    [s!"      let v = c[{x}];", "      set j = q;", "    }", "    set a[i] = j;"]))

/-- An inner loop over `q` whose invariant nothing in the program needs. -/
def noted : List String :=
  ["    for (", "      q in 0_u64..3_u64,", "      invariant below: j <= q", "    ) {"]

/-- `r` leads to `a`, and each iteration writes the element `x`. -/
def through (x : String) : Source :=
  mainOf ([array "a" 3, "  let r = &a;"] ++ times 3 [s!"    set {x} = i;"])

/-- `r` leads to the element of `a` at `k`, which is 1 where `r` is formed; the
lines `after` follow. -/
def elementAt (after : List String) : Source :=
  mainOf ([array "a" 3, "  let k = 1_u64;", "  let r = &a[k];"] ++ after)

/-- The lines `body` over an array of six and two offsets of it, `lo` at most
one and `hi` four at the least. -/
def between (body : List String) : Source :=
  programOf (["fn part(lo: u64, hi: u64) -> result: unit pure {", array "a" 6] ++
    (["6_u64 < hi", "1_u64 < lo", "hi < 4_u64"].flatMap fun c => [s!"  if {c} \{", "    return unit;", "  }"]) ++
    body ++ ["  return unit;", "}"])

/-- `r` leads to the run of `a` from 2 up to 6, and `q` to the part of that run
from its 1 up to its 3. -/
def partOfRun : List String := ["  let r = &a[2_u64..6_u64];", "  let q = &r^[1_u64..3_u64];"]

/-- An array of six, then the lines `body`. -/
def six (body : List String) : Source := mainOf (array "a" 6 :: body)

/-- `pour` has the lines `body` over two reference parameters. -/
def pour (row : String) (body : List String) : Source :=
  programOf ([s!"fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit {row} \{"] ++ body ++
    ["  return unit;", "}"])

/-- `pour` has the lines `body` over the parameters `params`, each a run of
three elements at the least. -/
def pourRuns (row : String) (params : List (String × String)) (body : List String) : Source :=
  programOf ([s!"fn pour({", ".intercalate (params.map fun (x, t) => s!"{x}: {t}")}) -> result: unit {row} contract \{"] ++
    params.map (fun (x, _) => s!"  requires 3_u64 <= {x}^.len;") ++ ["} {"] ++ body ++ ["  return unit;", "}"])

/-- `r` leads to `a`, or, where `c` is 0, to `b`: a branch rebinds it. `d` is a
third array. -/
def picked (body : List String) : Source :=
  programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, array "d" 3, "  let r = &a;",
    "  if c == 0_u64 {", "    set r = &b;", "  }"] ++ body ++ ["  return unit;", "}"])

/-- `r` leads to the part `first` of an array of six, or, where `c` is 0, to the
part `second`. -/
def parted (first second : String) (body : List String) : Source :=
  programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 6, s!"  let r = &a[{first}];",
    "  if c == 0_u64 {", s!"    set r = &a[{second}];", "  }"] ++ body ++ ["  return unit;", "}"])

/-- Two arrays of six, the lines `before`, and a loop over `j` with the lines
`body`. -/
def turning (before body : List String) : Source :=
  mainOf ([array "a" 6, array "b" 6] ++ before ++ ["  for (j in 0_u64..2_u64) {"] ++ body ++ ["  }"])

/-- `r` leads to the first four elements of `a`, and from the second round of
`turning` on to four of a part of it: two shapes. -/
def unlike (body : List String) : Source :=
  turning ["  let p = &a[0_u64..6_u64];", "  let r = &a[0_u64..4_u64];"] body

/-- A loop over three elements through `x`, where it leads to so many. -/
def over (x : String) (line : String) : List String :=
  [s!"    if 3_u64 <= {x}^.len \{", "      for (i in 0_u64..3_u64) {", s!"        {line}", "      }", "    }"]

/-- `x` is assigned what `callee` returns, beside an assignment of `y`. -/
def taking (callee : String) : Source :=
  programOf (["fn one() -> result: u64 pure {", "  return 1_u64;", "}", "fn main() -> result: u64 pure {"] ++
    words ++ [s!"  set x = {callee}();", "  set y = 1_u64;", "  return y;", "}"])

/-- The run of the first two statements. -/
def lets : Listed := ([0], 2, .run)

def expected : List (String × Source × List Listed) := [
  ("each iteration writes its own element", mainOf (array "a" 3 :: times 3 ["    set a[i] = i;"]), [([1], 1, .loop)]),
  ("each iteration writes one element", mainOf (array "a" 3 :: times 3 ["    set a[0_u64] = i;"]), []),
  ("an element beside the binder's", mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    [([1], 1, .loop)]),
  ("a multiple of the binder's",
    mainOf (array "a" 6 :: times 3 ["    let k = i * 2_u64;", "    set a[k] = i;"]), [([1], 1, .loop)]),
  ("an offset each iteration computes alike",
    mainOf (array "a" 3 :: times 3 ["    let k = i - i;", "    set a[k] = i;"]), []),
  ("a bound only an earlier member establishes", bounded [], []),
  ("the same bound before the run", bounded ["  if 3_u64 <= k {", "    return unit;", "  }"], [([1], 2, .run)]),
  ("a member whose obligation needs its inner loop's invariant (#2148)", held noted "j", [([0], 2, .run)]),
  ("a member whose inner loop states an invariant nothing needs (#2148)", held noted "q",
    [([0], 2, .run), ([2, 0, 1, 0, 0], 2, .run)]),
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
  ("a reference that an assignment has rebound",
    mainOf ([array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;"] ++ times 3 ["    set r^[i] = i;"]),
    [lets, ([4], 1, .loop)]),
  ("one element through it",
    mainOf ([array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;"] ++ times 3 ["    set r^[0_u64] = i;"]), [lets]),
  ("an element through it beside the array it led to before",
    mainOf [array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;", "  set r^[0_u64] = 1_u64;",
      "  set a[0_u64] = 2_u64;"], [lets, ([4], 2, .run)]),
  ("the same beside the array it leads to",
    mainOf [array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;", "  set r^[0_u64] = 1_u64;",
      "  set b[0_u64] = 2_u64;"], [lets]),
  ("a reference that a branch has rebound", picked (times 3 ["    set r^[i] = i;"]), [([0], 3, .run), ([5], 1, .loop)]),
  ("one element through it", picked (times 3 ["    set r^[0_u64] = i;"]), [([0], 3, .run)]),
  ("its elements from an array it never leads to",
    picked (times 3 ["    let x = d[0_u64];", "    set r^[i] = x;"]), [([0], 3, .run), ([5], 1, .loop)]),
  ("its elements from one it leads to if the branch is taken",
    picked (times 3 ["    let x = b[0_u64];", "    set r^[i] = x;"]), [([0], 3, .run)]),
  ("its elements from one it leads to if the branch is not taken",
    picked (times 3 ["    let x = a[0_u64];", "    set r^[i] = x;"]), [([0], 3, .run)]),
  ("a reference that a selection gives",
    programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, "  let r = if c == 0_u64 {",
      "    give &a;", "  } else {", "    give &b;", "  }"] ++ times 3 ["    set r^[i] = i;"] ++ ["  return unit;", "}"]),
    [lets, ([3], 1, .loop)]),
  ("one element through it",
    programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, "  let r = if c == 0_u64 {",
      "    give &a;", "  } else {", "    give &b;", "  }"] ++ times 3 ["    set r^[0_u64] = i;"] ++
      ["  return unit;", "}"]), [lets]),
  ("a parameter rebound to a local",
    pour "reads(b), writes(a)" ([array "d" 3, "  set b = &d;"] ++ times 3 ["    let x = b^[0_u64];", "    set a^[i] = x;"]),
    [([2], 1, .loop)]),
  ("a parameter rebound to the other",
    pour "reads(b), writes(a)" ([array "d" 3, "  set b = a;"] ++ times 3 ["    let x = b^[0_u64];", "    set a^[i] = x;"]),
    []),
  ("one of two parts beside the elements between them",
    parted "0_u64..2_u64" "4_u64..6_u64" ["  set r^[0_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"], [([3], 2, .run)]),
  ("the same beside an element of the second part",
    parted "0_u64..2_u64" "4_u64..6_u64" ["  set r^[0_u64] = 1_u64;", "  set a[4_u64] = 2_u64;"], []),
  ("one of two parts beside a run between them",
    parted "0_u64..2_u64" "4_u64..6_u64" ["  let q = &a[2_u64..4_u64];", "  set r^[0_u64] = 1_u64;",
      "  set q^[1_u64] = 2_u64;"], [([4], 2, .run)]),
  ("each element of two parts that share one, since every target of one is compared with every target of the other",
    parted "0_u64..2_u64" "1_u64..3_u64" (times 2 ["    set r^[i] = i;"]), []),
  ("the same through a copy the iteration makes",
    parted "0_u64..2_u64" "1_u64..3_u64" (times 2 ["    let q = r;", "    set q^[i] = i;"]), []),
  ("two parts of the one run a reference leads to",
    six ["  let r = &a[2_u64..6_u64];", "  set r = &a[0_u64..4_u64];", "  let x = &r^[0_u64..2_u64];",
      "  let y = &r^[2_u64..4_u64];", "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], [([5], 2, .run)]),
  ("two parts of it that share an element",
    six ["  let r = &a[2_u64..6_u64];", "  set r = &a[0_u64..4_u64];", "  let x = &r^[0_u64..2_u64];",
      "  let y = &r^[1_u64..4_u64];", "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], []),
  ("two parts of one of two runs",
    parted "0_u64..4_u64" "2_u64..6_u64" ["  let x = &r^[0_u64..2_u64];", "  let y = &r^[2_u64..4_u64];",
      "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], []),
  ("a copy of a reference rebound since, beside the element the reference leads to now",
    six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set r = &a[0_u64];", "  set q^ = 1_u64;",
      "  set a[0_u64] = 2_u64;"], [lets, ([5], 2, .run)]),
  ("the same beside the element the copy leads to",
    six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set r = &a[0_u64];", "  set q^ = 1_u64;",
      "  set a[1_u64] = 2_u64;"], [lets]),
  ("the copy of one rebound to another array since, beside that array",
    mainOf [array "a" 6, array "b" 6, "  let r = &a[1_u64];", "  let q = r;", "  set r = &b[1_u64];", "  set q^ = 1_u64;",
      "  set b[1_u64] = 2_u64;"], [lets, ([5], 2, .run)]),
  ("the same beside the element it leads to",
    mainOf [array "a" 6, array "b" 6, "  let r = &a[1_u64];", "  let q = r;", "  set r = &b[1_u64];", "  set q^ = 1_u64;",
      "  set a[1_u64] = 2_u64;"], [lets]),
  ("a part of a run whose reference is rebound since",
    six ["  let r = &a[0_u64..4_u64];", "  let q = &r^[1_u64..3_u64];", "  set r = &a[3_u64..6_u64];",
      "  set q^[0_u64] = 1_u64;", "  set a[4_u64] = 2_u64;"], [([4], 2, .run)]),
  ("the same beside the element it leads to",
    six ["  let r = &a[0_u64..4_u64];", "  let q = &r^[1_u64..3_u64];", "  set r = &a[3_u64..6_u64];",
      "  set q^[0_u64] = 1_u64;", "  set a[1_u64] = 2_u64;"], []),
  ("a reference that each round of an outer loop rebinds alike",
    turning ["  let r = &a[0_u64..3_u64];"] (["    for (i in 0_u64..3_u64) {", "      set r^[i] = i;", "    }",
      "    set r = &a[3_u64..6_u64];"]), [lets, ([3, 0, 0], 1, .loop)]),
  ("one element through it",
    turning ["  let r = &a[0_u64..3_u64];"] (["    for (i in 0_u64..3_u64) {", "      set r^[0_u64] = i;", "    }",
      "    set r = &a[3_u64..6_u64];"]), [lets]),
  ("the element the round before formed it for beside this round's of another array",
    turning ["  let r = &a[0_u64];"] ["    set r^ = 1_u64;", "    set b[j] = 2_u64;", "    set r = &a[j];"],
    [lets, ([3, 0, 0], 2, .run)]),
  ("the same beside this round's of its own array",
    turning ["  let r = &a[0_u64];"] ["    set r^ = 1_u64;", "    set a[j] = 2_u64;", "    set r = &a[j];"], [lets]),
  ("a reference that each round rebinds to a place of another shape",
    unlike (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]), [lets, ([4, 0, 0, 0, 0], 1, .loop)]),
  ("one element through it", unlike (over "r" "set r^[0_u64] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]), [lets]),
  ("a copy of it, the reference rebound since",
    unlike (["    let q = r;", "    set r = &p^[1_u64..5_u64];"] ++ over "q" "set q^[i] = i;"),
    [lets, ([4, 0, 2, 0, 0], 1, .loop)]),
  ("one element through the copy",
    unlike (["    let q = r;", "    set r = &p^[1_u64..5_u64];"] ++ over "q" "set q^[0_u64] = i;"), [lets]),
  ("an element through it beside another array",
    unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set b[0_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"], [lets, ([4, 0, 0, 0, 0], 2, .run)]),
  ("the same beside an element of its own",
    unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set a[5_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"], [lets]),
  ("the elements of a parameter that is a run",
    pourRuns "writes(r)" [("r", "&[u64]")] (times 3 ["    set r^[i] = i;"]), [([0], 1, .loop)]),
  ("one element of it", pourRuns "writes(r)" [("r", "&[u64]")] (times 3 ["    set r^[0_u64] = i;"]), []),
  ("the elements of a parameter whose run may cross pages",
    pourRuns "writes(r)" [("r", "&Run<u64>")] (times 3 ["    set r^[i] = i;"]), [([0], 1, .loop)]),
  ("one element of that", pourRuns "writes(r)" [("r", "&Run<u64>")] (times 3 ["    set r^[0_u64] = i;"]), []),
  ("the elements of one such parameter from another's first",
    pourRuns "reads(b), writes(a)" [("a", "&[u64]"), ("b", "&[u64]")]
      (times 3 ["    let x = b^[0_u64];", "    set a^[i] = x;"]), [([0], 1, .loop)]),
  ("the same from its own first",
    pourRuns "writes(a)" [("a", "&[u64]")] (times 3 ["    let x = a^[0_u64];", "    set a^[i] = x;"]), []),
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
  ("an element of the part beside one of the run before it",
    six (partOfRun ++ ["  set q^[0_u64] = 1_u64;", "  set r^[0_u64] = 2_u64;"]), [([3], 2, .run)]),
  ("the same beside the run's name for it",
    six (partOfRun ++ ["  set q^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"]), []),
  ("a call of a function with no source body (#2166)", taking "host_one", [lets]),
  ("a call of a function with one", taking "one", [lets, ([2], 2, .run)]),
  ("the same without the reference", mainOf (words ++ ["  let z = 1_u64;", "  set y = 1_u64;"]),
    [([0], 3, .run)])]

/-- Of a call of a function with no source body the view has a write with no
place, which is what keeps it out of a site (#2166). -/
def writesUnplaced (src : Source) : Bool :=
  ((src.fn? "main").bind fun f => memberOf secondCaseParams src f [] (.statement [2] [2])).any fun m =>
    m.1.accesses.any fun a => a.use == .write && a.place.isNone



end DerivedSites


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
its certificate. `of` is the type of its parameter `a`. The lines `first` stand before the loop, `clause` is one more
line of the contract, and `second` adds a parameter `b` that the row reads. -/
def fill (steps body : List String) (before after first clause : List String := []) (second : Bool := false)
    (of : String := "&Array<u64, 64>") : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: " ++ of ++ ", " ++ (if second then "b: &Array<u64, 64>, " else "") ++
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

/-- `r` leads to `c`, or to `d` where the branch is taken. -/
def either : List String := outer ++ ["  let d = array_filled::<u64, 64>(value: 0_u64);", "  if count == 0_u64 {",
  "    set r = &d;", "  }"]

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
  ("the binder's element through a reference that a branch has rebound",
    fill [] (guarded "i" "r") (first := either), [("holds", true)]),
  ("a row's first element through it, by its step",
    fill row ("let o = words * i;" :: guarded "o" "r") (first := either), [("holds", true)]),
  ("one element through it", fill [] ["set r^[0_u64] = i;"] (first := either),
    [("PAR-3: write c[0], write c[0]", false)]),
  ("the binder's element of a parameter that is a run",
    fill [] (guarded "i") (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"), [("holds", true)]),
  ("one element of such a parameter",
    fill [] ["set a^[0_u64] = i;"] (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"),
    [("PAR-3: write a[0], write a[0]", false)]),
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


end SiteCertificates


open Kernel DerivedSites

def showT (t : RefTarget) : String := s!"[{t.cond.length} {t.root} {t.ver} {reprStr t.path} {reprStr t.capture} {t.choice.isSome}]"

def showKind : NodeKind → String
  | .val .own => "own" | .val (.lit _) => "lit" | .val (.row r a) => s!"row {r} {a}" | .val (.construct ..) => "construct"
  | .val (.read v p) => s!"read {v} {reprStr p}" | .val (.refRead ..) => "refRead"
  | .val (.slot v s p) => s!"slot {v} {s.root} {s.ref} {reprStr p}" | .val (.projection v _) => s!"projection {v}"
  | .val (.extent r) => s!"extent {r}" | .val (.measure o m) => s!"measure {o} {m}"
  | .val (.ref ts) => s!"ref {ts.map showT}" | .val (.summary ts) => s!"summary {ts.map showT}"
  | .val (.guarded ts s) => s!"guarded {ts.map showT} {s}" | .val (.handed _) => "handed"
  | .ver (.value v) => s!"ver value {v}" | .ver (.joined j i) => s!"ver joined {j} {i}"
  | .ver (.header e _ _) => s!"ver header {e}" | .ver .base => "ver base" | .ver _ => "ver other"

def showSite (what : String) (src : Source) (fn : String) (outer : List SoloMember) (m : SoloMember) : IO Unit := do
  IO.println s!"== {what}"
  match src.fn? fn with
  | none => IO.println "no fn"
  | some f =>
    let c := MemberCtx.of secondCaseParams src f outer m
    IO.println s!"names {c.flow.names} closed {c.flow.closed} table {c.flow.table.length}"
    match memberOf secondCaseParams src f outer m with
    | none => IO.println "no member"
    | some (v, ok) =>
      IO.println s!"proved {ok} leaves {v.leaves} waits {v.mayWait}"
      let code := soloCode secondCaseParams src f (outer ++ [m])
      let why := m.unproved secondCaseParams src f code
      IO.println s!"unproved {why}"
      if !why.isEmpty then
        let states := statesOf code (siteDerives src)
        for (p, st) in states do
          if m.region.isPrefixOf p.pos || p.pos == [3] then
            IO.println s!" at {reprStr p.pos} {p.phase} {p.tag}"
            for n in st.nodes do IO.println s!"    {n.name} : {showKind n.kind}"
            for f in st.facts do IO.println s!"    fact {f.id}"
      for a in v.accesses do IO.println s!"  {reprStr (a.use, a.place.map fun p => (p.place, p.offsets, p.current), a.own)}"

#eval showSite "selection"
    (programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, "  let r = if c == 0_u64 {",
      "    give &a;", "  } else {", "    give &b;", "  }"] ++ times 3 ["    set r^[i] = i;"] ++ ["  return unit;", "}"]))
    "pick" [] (.iteration [3])
#eval showSite "parts" (parted "0_u64..2_u64" "4_u64..6_u64" ["  if 1_u64 <= r^.len {", "    set r^[0_u64] = 1_u64;", "    set a[2_u64] = 2_u64;", "  }"])
    "pick" [] (.statement [3, 0, 0] [3, 0, 0])
#eval showSite "rounds" (turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[i] = i;" ++ ["    set r = &a[3_u64..6_u64];"])) "main" [] (.iteration [3, 0, 0, 0, 0])
#eval showSite "parts, one way" (programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 6, "  let r = &a[0_u64..2_u64];", "  set r = &a[4_u64..6_u64];", "  if 1_u64 <= r^.len {", "    set r^[0_u64] = 1_u64;", "    set a[2_u64] = 2_u64;", "  }", "  return unit;", "}"]))
    "pick" [] (.statement [3, 0, 0] [3, 0, 0])
#eval showSite "rounds, straight" (turning ["  let r = &a[0_u64..3_u64];"] (["    for (i in 0_u64..3_u64) {", "      set r^[i] = i;", "    }", "    set r = &a[3_u64..6_u64];"])) "main" [] (.iteration [3, 0, 0])
#eval showSite "unlike" (unlike (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"])) "main" [] (.iteration [4, 0, 0, 0, 0])
#eval showSite "unlike, first" (unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set b[0_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"]) "main" [] (.statement [4, 0, 0, 0, 0] [4, 0, 0, 0, 0])

open SiteCertificates in
#eval show IO Unit from do
  let src := fill [] ["if i < 60_u64 {", "  let m = i + 1_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]
      (first := outer)
  for l in certifiedOf src do
    let prm := secondCaseParams
    let some v := l.view prm src | IO.println "no view"
    let J := siteJudges prm src [] [l]
    let c := MemberCtx.of prm src l.f l.outer (.iteration l.loop)
    let accesses := (c.member.positions l.f).flatMap fun at_ => ((c.accessesAt at_).filter (!·.own)).map (at_, ·)
    let states := SitePair.states prm src { f := l.f, first := l.path, second := l.path } false
    for (at_, a) in accesses do for (at', b) in accesses do
      match a.place, b.place with
      | some p, some q =>
        if (a.use.writes || b.use.writes) && J.separateWith [] p q != .proved then
          IO.println s!"{accessText a} {accessText b}: accumulate {l.mayAccumulate prm src p} partial {pairPartial prm src p q} more {l.knowsMore src states at_ p} {l.knowsMore src states at' q}"
          let s : SitePair := { f := l.f, first := l.path, second := l.path }
          let compared : List SPt := { fn := l.f.name, pos := l.loop, tag := "header" } :: s.begins.toList ++ p.points
          let ids := (compared.filterMap fun q => states.lookup q).flatMap fun st => st.facts.map (·.id)
          for h in (states.lookup { fn := l.f.name, pos := at_ }).toList do
            for f in h.facts do if !ids.contains f.id then IO.println s!"   {f.id}"
          IO.println s!"   ranged {p.ranged} unfollowed {rangeUnfollowed prm src p} state none {(pairState prm src true p q false).isNone}"
      | _, _ => pure ()
    let _ := v
