import Whitefoot.SourceSites

/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests. A line marked
#2138 is a limit of the model, not the draft's answer: [PAR-1] permits the
site, and the model does not derive it yet. So are the lines where a reference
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

/-- `r` leads to `a`, and each iteration writes its own element of `x`. -/
def through (x : String) : Source :=
  mainOf ([array "a" 3, "  let r = &a;"] ++ times 3 [s!"    set {x}[i] = i;"])

/-- `pour` has the lines `body` over two reference parameters. -/
def pour (row : String) (body : List String) : Source :=
  programOf ([s!"fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit {row} \{"] ++ body ++
    ["  return unit;", "}"])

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

/-- The run of the first two statements. -/
def lets : Listed := ([0], 2, .run)

def expected : List (String × Source × List Listed) := [
  ("each iteration writes its own element", mainOf (array "a" 3 :: times 3 ["    set a[i] = i;"]), [([1], 1, .loop)]),
  ("each iteration writes one element", mainOf (array "a" 3 :: times 3 ["    set a[0_u64] = i;"]), []),
  ("an element beside the binder's", mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    [([1], 1, .loop)]),
  ("the same by a wrapping sum that does not wrap [OP-17]", mainOf (array "a" 4 ::
    times 3 ["    let k = i +wrap 1_u64;", "    if k < 4_u64 {", "      set a[k] = i;", "    }"]), [([1], 1, .loop)]),
  ("the same bounded by the sum's own facts alone (#2138)",
    mainOf (array "a" 4 :: times 3 ["    let k = i +wrap 1_u64;", "    set a[k] = i;"]), []),
  ("a multiple of the binder's",
    mainOf (array "a" 6 :: times 3 ["    let k = i * 2_u64;", "    set a[k] = i;"]), [([1], 1, .loop)]),
  ("an offset each iteration computes alike",
    mainOf (array "a" 3 :: times 3 ["    let k = i - i;", "    set a[k] = i;"]), []),
  ("a bound only an earlier member establishes", bounded [], []),
  ("the same bound before the run", bounded ["  if 3_u64 <= k {", "    return unit;", "  }"], [([1], 2, .run)]),
  ("a member whose obligation needs its inner loop's invariant (#2138)", held noted "j", [([0], 2, .run)]),
  ("a member whose inner loop states an invariant nothing needs (#2138)", held noted "q",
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
  ("a second name of an outer reference that is no parameter, beside a write (#2138)",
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
  ("an element through an outer reference that is no parameter (#2138)", through "r^", []),
  ("the same element by its own name", through "a", [([1], 2, .run), ([2], 1, .loop)]),
  ("a call of a function with no source body (#2138)", taking "host_one", [lets]),
  ("a call of a function with one", taking "one", [lets, ([2], 2, .run)]),
  ("the binder's element, written by a call (#2138)",
    programOf (["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}",
      "fn main() -> result: u64 pure {", array "a" 3] ++ times 3 ["    put(s: &a[i], v: i);"] ++
      ["  let x = a[0_u64];", "  return x;", "}"]), []),
  ("a declaration by a conditional (#2138)",
    mainOf (words ++ ["  let z = if x == 1_u64 {", "    give 3_u64;", "  } else {", "    give 4_u64;", "  }",
      "  set y = 1_u64;"]), [lets]),
  ("the same without the reference", mainOf (words ++ ["  let z = 1_u64;", "  set y = 1_u64;"]),
    [([0], 3, .run)])]

/-- Of a call of a function with no source body the view has a write with no
place, which is what keeps it out of a site (#2138). -/
def writesUnplaced (src : Source) : Bool :=
  ((src.fn? "main").bind fun f => memberOf secondCaseParams src f [] (.statement [2] [2])).any fun m =>
    m.1.accesses.any fun a => a.use == .write && a.place.isNone

#guard writesUnplaced (taking "host_one")
#guard !writesUnplaced (taking "one")

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, sites) =>
    let got := derived src
    if got == sites then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end DerivedSites
