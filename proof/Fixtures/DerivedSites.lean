import Whitefoot.SourceSites

/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests. -/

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
  ("a bound only an inner header's invariant gives",
    held ["    for (", "      q in 0_u64..3_u64,", "      invariant below: j <= q", "    ) {"] "j", [([0], 2, .run)]),
  ("a bound the inner binder's range gives", held ["    for (q in 0_u64..3_u64) {"] "q",
    [([0], 2, .run), ([2], 1, .loop), ([2, 0, 1, 0, 0], 2, .run)]),
  ("an offset no fact bounds", mainOf (array "a" 3 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]), []),
  ("an iteration that reads the next one's element",
    mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    let x = a[k];", "    set a[i] = x;"]), []),
  ("an iteration that leaves the loop",
    mainOf (array "a" 3 :: times 3 ["    if i == 1_u64 {", "      break;", "    }", "    set a[i] = 1_u64;"]), []),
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
  ("the same without the reference", mainOf (words ++ ["  let z = 1_u64;", "  set y = 1_u64;"]),
    [([0], 3, .run)])]

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, sites) =>
    let got := derived src
    if got == sites then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end DerivedSites
