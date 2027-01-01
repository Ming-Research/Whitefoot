import Whitefoot.SiteSelection

/-! # The sites derived from whole programs

Each program is read from its lines, and the sites the judgments of [PAR-1] and
[PAR-2] derive for it (`sitesOf`) are compared with the ones listed. Most come
in pairs that differ in one line, on which the permission rests; a binding that
several members write is accumulated by one row or one mark [PAR-4]. A line marked
#2166 shows a limit of the model.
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

/-- Extend the second case's resolution to `imin`, `bxor`, the prelude's Boolean
constructors and the struct of the invariant example, and read run lengths [REF-4]. -/
def params : RowParams :=
  { secondCaseParams with
    arm := fun _ a =>
      match (firstLeaf? a.kids).map (·.text) with
      | some "Both" => some (0, ["left", "right"])
      | some "Empty" => some (0, [])
      | some "Full" => some (1, ["value"])
      | _ => none
    measure := fun _ s => if s.tokens.any (·.text == "len") then some .elements else none
    callee := fun src path =>
      match src.expand path with
      | ["imin"] => .operation "imin"
      | ["ishr"] => .operation "ishr"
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

/-- Read through the saved range after changing the original holder. -/
def localReads (next : String) : List String :=
  ["let r = &c[0_u64..4_u64];", "for (k in 0_u64..2_u64) {",
   "  let saved = r;", "  set r = &" ++ next ++ "[1_u64..5_u64];",
   "  if 0_u64 < saved^.len {", "    let seen = saved^[0_u64];", "  }", "}"]

def localLoop (next : String) : Source :=
  mainOf ([array "c" 6, array "d" 6] ++ times 2 (localReads next ++ ["set d[i] = i;"]))

/-- Copy three elements through two reference parameters. -/
def copyParameters : Source :=
  programOf (["alias exit_status = std::process::exit_status;",
    "fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit reads(b), writes(a) {"] ++
    times 3 ["    let x = b^[i];", "    set a^[i] = x;"] ++
    ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3,
      "  let b = array_filled::<u64, 3>(value: 5_u64);", "  pour(a: &a, b: &b);",
      "  return exit_status(code: 0_u8);", "}"])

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
def picked (body : List String) (helpers : List String := []) : Source :=
  programOf (helpers ++ ["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, array "d" 3, "  let r = &a;",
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

/-- At the second pair of writes, `j` is 1 and `r` still leads to element 0. -/
def previousElement : Source :=
  turning ["  let r = &a[0_u64];"] ["    set r^ = 1_u64;", "    set b[j] = 2_u64;", "    set r = &a[j];"]

/-- `r` leads to the first four elements of `a`, and from the second round of
`turning` on to four of a part of it: two shapes. -/
def unlike (body : List String) : Source :=
  turning ["  let p = &a[0_u64..6_u64];", "  let r = &a[0_u64..4_u64];"] body

/-- The two targets of `unlike`, then the lines `before`, and a loop over `j`
whose body is the lines `first` and a loop over `k` with the lines `body`. -/
def nestedRebinding (before body : List String) (first : List String := []) : Source :=
  turning (["  let p = &a[0_u64..6_u64];", "  let r = &a[0_u64..4_u64];"] ++ before)
    (first ++ ["    for (k in 0_u64..2_u64) {"] ++ body ++ ["    }"])

/-- The lines `body` where `x` leads to `n` elements or more. -/
def reaching (n : Nat) (x : String) (body : List String) : List String :=
  [s!"  if {n}_u64 <= {x}^.len \{"] ++ body.map ("  " ++ ·) ++ ["  }"]

/-- A loop over three elements through `x`, where it leads to so many. -/
def over (x : String) (line : String) : List String := reaching 3 x (times 3 ["    " ++ line])

/-- Two statements that write one element, the first where `test` holds and the
second where `x` is four at the least. -/
def split (test : String) : Source :=
  programOf (["fn split(a: &Array<u64, 3>, x: u64) -> result: unit writes(a) {", s!"  if {test} \{",
    "    set a^[0_u64] = 1_u64;", "  }", "  if 4_u64 <= x {", "    set a^[0_u64] = 2_u64;", "  }", "  return unit;", "}"])

/-- The lines `body` over a parameter that is a run of at least two arrays. -/
def rows (body : List String) : Source :=
  programOf (["fn pour(r: &[Array<u64, 4>]) -> result: unit writes(r) contract {", "  requires 2_u64 <= r^.len;", "} {"] ++
    body ++ ["  return unit;", "}"])

/-- `z` is declared by a conditional that reads `x`, beside an assignment of
`other`. -/
def conditional (other : String) : Source :=
  mainOf (words ++ ["  let z = if x == 1_u64 {", "    give 3_u64;", "  } else {", "    give 4_u64;", "  }",
    s!"  set {other} = 1_u64;"])

/-- The second statement can conflict with the test, one delivery or the result. -/
def selectedValue (other : String) : Source :=
  programOf ["fn pick(x: u64, y: u64, spare: u64) -> result: u64 pure {",
    "  let z = match x {", "    0_u64 => {", "      give y;", "    }",
    "    else => {", "      give 4_u64;", "    }", "  }",
    s!"  set {other} = 1_u64;", "  return z;", "}"]

def armWrites (other : String) : Source :=
  programOf ["enum Choice {", "  Both(left: u64, right: u64);", "}",
    "fn paint(c: &Choice) -> result: unit writes(c) {", "  match c^ {",
    "    Both(left: a, right: b) => {", "      set a^ = 1_u64;",
    s!"      set {other}^ = 2_u64;", "    }", "  }", "  return unit;", "}"]

/-- The write in the effect row covers the payload below c. -/
def payloadBeside (other : String) : Source :=
  programOf ["enum Choice {", "  Empty();", "  Full(value: u64);", "}",
    "fn paint(c: &Choice, spare: &u64) -> result: unit writes(c), writes(spare) {",
    "  match c^ {", "    Full(value: v) => {", "      set v^ = 1_u64;",
    s!"      set {other}^ = 2_u64;", "    }", "    Empty() => {", "      return unit;",
    "    }", "  }", "  return unit;", "}"]

def stateWrites (other : String) : Source :=
  programOf ["struct Pair {", "  left: u64;", "  right: u64;", "}",
    "fn paint(h: &Shared<Pair>) -> result: unit reads(h) waits {", "  atomic s = &h^ {",
    "    set s^.left = 1_u64;", s!"    set s^.{other} = 2_u64;", "  }",
    "  let spare = 3_u64;", "  return unit;", "}"]

#guard ((stateWrites "right").fn? "paint").any fun f =>
  (MemberCtx.of params (stateWrites "right") f [] (.statement [0] [0])).waits

def pickedPayload (other : String) : Source :=
  programOf ["enum Choice {", "  Empty();", "  Full(value: u64);", "}",
    "fn pick(c: &Choice, spare: u64, fallback: u64) -> result: unit writes(c) {",
    "  let r = match c^ {", "    Full(value: v) => {", "      give v;", "    }",
    "    Empty() => {", "      give &fallback;", "    }", "  }",
    "  set r^ = 1_u64;", s!"  set {other} = 2_u64;", "  return unit;", "}"]

/-- Neither arm reads a payload. Only dispatch reads the borrowed tag. -/
def borrowedMatch (other : String) : Source :=
  programOf ["enum Choice {", "  Empty();", "  Full(value: u64);", "}",
    "fn pick(c: Choice, spare: Choice, dst: Choice) -> result: u64 pure {",
    "  let z = match &c {", "    Empty() => {", "      give 0_u64;", "    }",
    "    Full(..) => {", "      give 1_u64;", "    }", "  }",
    s!"  set {other} = spare;", "  return z;", "}"]

def ownedMatch (other : String) : Source :=
  programOf ["enum Choice {", "  Empty();", "  Full(value: u64);", "}",
    "fn pick(c: Choice, spare: u64, fallback: u64) -> result: u64 pure {",
    "  let z = match c {", "    Full(value: v) => {", "      give v;", "    }",
    "    Empty() => {", "      give fallback;", "    }", "  }",
    s!"  set {other} = 2_u64;", "  return z;", "}"]

def reboundState : Source :=
  programOf ["fn paint(h: &Shared<u64>, x: u64) -> result: unit reads(h) waits {",
    "  atomic s = &h^ {", "    let a = s;", "    set s = &x;",
    "    set s^ = 2_u64;", "    set a^ = 1_u64;", "  }", "  return unit;", "}"]

/-- `x` is assigned what `callee` returns, beside an assignment of `y`. -/
def taking (callee : String) : Source :=
  programOf (["fn one() -> result: u64 pure {", "  return 1_u64;", "}", "fn main() -> result: u64 pure {"] ++
    words ++ [s!"  set x = {callee}();", "  set y = 1_u64;", "  return y;", "}"])

def putFn : List String :=
  ["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}"]

/-- Each iteration passes the element at `index` to a helper that writes it. -/
def putAt (index : String) : Source :=
  programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 3] ++ times 3 [s!"    put(s: &a[{index}], v: i);"] ++
    ["  let x = a[0_u64];", "  return x;", "}"])

/-- A call reads both `k` and `a[k]` before writing `dst`. -/
def putValue (next : Nat) : Source :=
  programOf (["alias exit_status = std::process::exit_status;"] ++ putFn ++
    ["fn main() -> status: std::process::ExitStatus pure {", array "a" 2, "  let k = 1_u64;", "  let dst = 0_u64;",
      "  set a[1_u64] = 7_u64;", "  put(s: &dst, v: a[k]);", s!"  set a[{next}_u64] = 9_u64;",
      "  return exit_status(code: 0_u8);", "}"])

def resetFn : List String :=
  ["fn reset(slot: &u64, v: u64) -> result: u64 writes(slot) contract {", "  ensures slot^ == 0_u64;",
    "} {", "  set slot^ = 0_u64;", "  return v;", "}"]

/-- The assignment selects its target after `reset` returns [SET-1]. -/
def resetTarget : Source :=
  programOf (resetFn ++ ["fn main() -> result: u64 pure {", array "a" 3] ++
    times 3 ["    let k = i;", "    set a[k] = reset(slot: &k, v: i);"] ++ ["  return a[0_u64];", "}"])

/-- The second result's argument also follows the change to `k` [GRAM-13]. -/
def resetResult : Source :=
  programOf (resetFn ++ putFn ++ ["fn pair(i: u64) -> (first: u64, second: unit) pure {", array "a" 2,
    "  let k = 1_u64;", "  return reset(slot: &k, v: i), put(s: &a[k], v: i);", "}"])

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

/-- A conditional that writes `s` and runs `inside`, beside another statement:
no other member touches `s`, and the run is a site whatever is done with it. The
read of `s` in `z` keeps the formation of `r` out of that run. -/
def beside (inside other : List String) : Source :=
  mainOf (["  let c = 0_u64;", "  let s = 1_u64;", "  let y = 0_u64;", "  let r = &s;", "  let z = r^ +wrap 4_u64;",
    "  if c == 0_u64 {"] ++ inside ++ ["  }"] ++ other)

def addOne : String := "    set s = s +wrap 1_u64;"

/-- The run of the first two statements. -/
def lets : Listed := ([0], 2, .run)

/-- The two references that `unlike` forms side by side. -/
def formed : Listed := ([2], 2, .run)

-- Under REF-1 and PAR-1 the substituted write can reach either array.
-- Reading element zero before the call conflicts with iteration zero
-- on just one branch for each of a and b.
def pickedCall (x : String) : Source :=
  picked (times 3 [s!"    let v = {x}[0_u64];", "    put(s: &r^[i], v: v);"]) putFn

-- Evaluating the borrow reads k even though the callee only writes s.
def borrowBeside (target : String) : Source :=
  programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 2, "  let k = 1_u64;",
    "  put(s: &a[k], v: 7_u64);", s!"  set {target} = 0_u64;", "  return k;", "}"])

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

/-- Only the branch's local t supplies the outer delivery. The inner
initializer delivers an integer to n, and the earlier t is never read. -/
def localDelivery : Source :=
  mainOf ["  let x = 0_u64;", "  let y = 2_u64;", "  let t = &x;", "  let r = if x == 0_u64 {",
    "    let n = if y == 0_u64 {", "      give 3_u64;", "    } else {", "      give 4_u64;", "    }",
    "    let t = &y;", "    give t;", "  } else {", "    give &x;", "  }",
    "  let k = 1_u64;", "  let v = r^;", "  let j = 2_u64;"]

#guard (localDelivery.fn? "main").any fun f =>
  let gives := fun (p q : SPos) (x : String) =>
    (sourceBindingAt f p).any fun b => b.declaration == some q && b.name == binderName x q
  let n := [3, 0, 0]
  let delivery := [3, 0, 2]
  gives [3, 0, 0, 0, 0] n "n" && gives [3, 0, 0, 1, 0] n "n" &&
    gives delivery [3] "r" && gives [3, 1, 0] [3] "r" &&
    namedBases f ((SoloMember.statement delivery delivery).statementNodes f) == [binderName "t" [3, 0, 1]]

#guard (localDelivery.fn? "main").any fun f =>
  let r := binderName "r" [3]
  usedRefs f [[3], [4]] == [] && usedRefs f [[5], [6]] == [r] &&
    boundRefs f [3] [r, binderName "t" [3, 0, 1], binderName "n" [3, 0, 0]] == [r]

/-- Isolate the reference transfer condition from ordinary pair permission. -/
def transfers (src : Source) (i : Nat) : Bool :=
  let s : SourceSite := { fn := "main", first := [i], count := 2 }
  (src.fn? "main").any (s.keepsHandBacks params src)

#guard transfers localDelivery 3
#guard transfers (mainOf (words ++ ["  let r = &x;", "  set y = 1_u64;"])) 2
#guard transfers (mainOf (words ++ ["  let r = &x;", "  if x == 0_u64 {", "    set r = &y;", "  }",
  "  let k = 4_u64;"])) 3
#guard !transfers (mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  set r = &x;"])) 3
#guard !transfers (mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let q = r;"])) 3
#guard !transfers (mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  if x == 0_u64 {",
  "    let q = &r^;", "    let k = 4_u64;", "  }"])) 3
#guard !transfers (mainOf ["  let x = 0_u64;", array "a" 3, "  let r = &a[0_u64];",
  "  set a = array_filled::<u64, 3>(value: 1_u64);", "  if x == 1_u64 {", "    set r = &x;",
  "  }", "  let k = 4_u64;"]) 4
#guard !transfers (mainOf (words ++ ["  let r = &x;", "  if x == 0_u64 {", "    let t = 3_u64;",
  "    set r = &t;", "  }", "  let k = 4_u64;"])) 3

/-- Skipping the assignment hands back the state reference. Moving the
same pair past the end of the atomic block would renew an expired reference. -/
def stateHandBack (inside : Bool) : Source :=
  let pair := ["  if flip {", "    set r = &x;", "  }", "  let k = 1_u64;"]
  programOf (["fn paint(h: &Shared<u64>, x: u64, flip: Bool) -> result: unit reads(h) waits {",
    "  let r = &x;", "  atomic a = &h^ {", "    set r = a;"] ++
    (if inside then pair ++ ["  }"] else ["  }"] ++ pair) ++ ["  return unit;", "}"])

#eval show IO Unit from do
  for inside in [true, false] do
    let src := stateHandBack inside
    let some f := src.fn? "paint" | throw <| IO.userError "missing paint"
    let p := if inside then [1, 0, 1] else [2]
    let s : SourceSite := { fn := "paint", first := p, count := 2 }
    let c := MemberCtx.of params src f [] (.statement p p)
    let got := (c.alwaysValid (binderName "r" [0]), s.keepsHandBacks params src f, derived src)
    let want := (inside, inside, if inside then [(p, 2, SiteForm.run)] else [])
    unless got == want do throw <| IO.userError s!"state hand-back at {p}: {reprStr got}"

/- On the second visit the name of the state is the same, but r may
still hold the first visit's reference. -/
#guard Id.run do
  let src := programOf (["fn paint(h: &Shared<u64>, x: u64, flip: Bool) -> result: unit reads(h) waits {",
    "  let r = &x;"] ++ times 2 ["    atomic a = &h^ {", "      if i == 0_u64 {", "        set r = a;",
      "      }", "      if flip {", "        set r = &x;", "      }", "      let k = 1_u64;", "    }"] ++
    ["  return unit;", "}"])
  let some f := src.fn? "paint" | return false
  let p := [1, 0, 0, 0, 1]
  let c := MemberCtx.of params src f [] (.statement p p)
  return !(c.alwaysValid (binderName "r" [0]))

/-- A reference to `place`, formed beside an independent binding. -/
def formedBeside (param place : String) : Source :=
  programOf [s!"fn form({param}) -> result: unit pure \{", s!"  let r = &{place};", "  let k = 1_u64;",
    "  return unit;", "}"]

/-- Each of these is one row of the reference table, which reads no place for
the last four. A member that hands such a reference back is refused, and its
statements run in order. -/
def borrowForms : List (String × Source × Bool) := [
  ("an element of an array", formedBeside "a: &Array<u64, 3>" "a^[0_u64]", true),
  ("the entries of a key set", formedBeside "m: &ConcurrentHashMap<u64>, k: &KeySet" "m^[k^]", false),
  ("the entry of a key", formedBeside "m: &ConcurrentHashMap<u64>, k: &[u8]" "m^[k^]", false),
  ("a segment", formedBeside "s: &Segments<u64>" "s^[0_u64]", false),
  ("a page", formedBeside "p: &Paged<u64>" "p^.pages[0_u64]", false)]

#eval show IO Unit from do
  let problems := borrowForms.filterMap fun (what, src, follows) =>
    let s : SourceSite := { fn := "form", first := [0], count := 2 }
    let got := (src.fn? "form").map fun f =>
      let c := MemberCtx.of params src f [] (.statement [0] [0])
      (c.outputs, (c.formations (binderName "r" [0])).map (·.2.isSome), s.keepsHandBacks params src f, derived src)
    let wanted := ([binderName "r" [0]], [follows], follows, if follows then [([0], 2, SiteForm.run)] else [])
    if got == some wanted then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- A write to either possible ancestor ends one alternative of the alias.
A write to an element preserves both. -/
def aliasBeside (write : String) : Source :=
  mainOf [array "a" 3, array "b" 3, "  let x = 0_u64;", "  let r = &a[0_u64];",
    "  if x == 0_u64 {", "    set r = &b[0_u64];", "  }", "  let q = r;", write]

#guard transfers (aliasBeside "  set b[0_u64] = 2_u64;") 5
#guard !transfers (aliasBeside "  set a = array_filled::<u64, 3>(value: 1_u64);") 5
#guard !transfers (aliasBeside "  set b = array_filled::<u64, 3>(value: 1_u64);") 5

/-- The second dispatch depends on the first result. The only possible
collision is between the first arm of p and the last of q [REF-1, PAR-1]. -/
def crossedChoices (last : String) : Source :=
  programOf ["fn paint(i: u64, a: u64, b: u64, c: u64, d: u64) -> result: unit pure {",
    "  let p = match i {", "    0_u64 => {", "      give &a;", "    }",
    "    else => {", "      give &b;", "    }", "  }",
    "  let q = match p^ {", "    0_u64 => {", "      give &c;", "    }",
    "    else => {", s!"      give &{last};", "    }", "  }",
    "  set p^ = 1_u64;", "  set q^ = 2_u64;", "  return unit;", "}"]

/-- Both payload paths start at the same opened state [SHARE-2, OWN-13]. -/
def openedPayload (other : String) : Source :=
  programOf ["enum Choice {", "  Both(left: u64, right: u64);", "}",
    "fn paint(h: &Shared<Choice>) -> result: unit reads(h) waits {",
    "  atomic s = &h^ {", "    match s^ {", "      Both(left: a, right: b) => {",
    "        set a^ = 1_u64;", s!"        set {other}^ = 2_u64;",
    "      }", "    }", "  }", "  return unit;", "}"]

def expected : List (String × Source × List Listed) := [
  ("all four target combinations apart", crossedChoices "d", [([2], 2, .run)]),
  ("one off-diagonal target collision", crossedChoices "a", []),
  ("sibling payloads in an opened state", openedPayload "b", [([0, 0, 0, 0, 0], 2, .run)]),
  ("one payload twice in an opened state", openedPayload "a", []),
  ("the call never writes d", pickedCall "d", [([0], 3, .run), ([5], 1, .loop)]),
  ("the call can write a[0] without rebinding", pickedCall "a", [([0], 3, .run)]),
  ("the call can write b[0] after rebinding", pickedCall "b", [([0], 3, .run)]),
  ("a borrowed argument beside a different element", borrowBeside "a[0_u64]", [lets, ([2], 2, .run)]),
  ("a borrowed argument beside a write to its index", borrowBeside "k", [lets]),
  ("each iteration writes its own element", mainOf (array "a" 3 :: times 3 ["    set a[i] = i;"]), [([1], 1, .loop)]),
  ("each iteration writes one element", mainOf (array "a" 3 :: times 3 ["    set a[0_u64] = i;"]), []),
  ("an element beside the binder's", mainOf (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    [([1], 1, .loop)]),
  ("the same by a wrapping sum that does not wrap [OP-17]", mainOf (array "a" 4 ::
    times 3 ["    let k = i +wrap 1_u64;", "    if k < 4_u64 {", "      set a[k] = i;", "    }"]), [([1], 1, .loop)]),
  ("the same bounded by the sum's own facts alone [OP-17]",
    mainOf (array "a" 4 :: times 3 ["    let k = i +wrap 1_u64;", "    set a[k] = i;"]), [([1], 1, .loop)]),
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
  ("two elements after an invariant, which is no member",
    mainOf ([array "a" 3] ++ words ++ ["  invariant low: x <= y;", "  set a[0_u64] = 1_u64;", "  set a[1_u64] = 2_u64;"]),
    [([0], 3, .run), ([4], 2, .run)]),
  ("a conditional beside an assignment",
    mainOf (words ++ ["  if x == 0_u64 {", "    set x = 1_u64;", "  }", "  set y = 2_u64;"]), [lets, ([2], 2, .run)]),
  ("a conditional that writes the same binding",
    mainOf (words ++ ["  if x == 0_u64 {", "    set y = 1_u64;", "  }", "  set y = 2_u64;"]), [lets]),
  ("two loops, each a site inside the run of both",
    mainOf ([array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]),
    [lets, ([2], 2, .run), ([2], 1, .loop), ([3], 1, .loop)]),
  ("an iteration that rebinds an outer reference is no member (#2116)",
    mainOf (words ++ ["  let r = &x;"] ++ times 2 ["    set r = &y;"]), [lets]),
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
    [lets]),
  ("one of two parts beside the elements between them",
    parted "0_u64..2_u64" "4_u64..6_u64" (reaching 1 "r" ["  set r^[0_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"]),
    [([3, 0, 0], 2, .run)]),
  ("the same beside an element of the second part",
    parted "0_u64..2_u64" "4_u64..6_u64" (reaching 1 "r" ["  set r^[0_u64] = 1_u64;", "  set a[4_u64] = 2_u64;"]), []),
  ("one of two parts beside a run between them",
    parted "0_u64..2_u64" "4_u64..6_u64" ("  let q = &a[2_u64..4_u64];" ::
      reaching 1 "r" ["  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"]), [([4, 0, 0], 2, .run)]),
  ("the first element through both references when the second part is chosen",
    parted "0_u64..2_u64" "4_u64..6_u64" ("  let q = &a[4_u64..6_u64];" ::
      reaching 1 "r" ["  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"]), []),
  ("each element of two parts that share one, since every target of one is compared with every target of the other",
    parted "0_u64..2_u64" "1_u64..3_u64" (reaching 2 "r" (times 2 ["    set r^[i] = i;"])), []),
  ("the same through a copy the iteration makes",
    parted "0_u64..2_u64" "1_u64..3_u64" (reaching 2 "r" (times 2 ["    let q = r;", "    set q^[i] = i;"])), []),
  ("each element of two parts that share none",
    parted "0_u64..2_u64" "2_u64..4_u64" (reaching 2 "r" (times 2 ["    set r^[i] = i;"])), [([3, 0, 0], 1, .loop)]),
  ("two parts of the one run a reference leads to",
    six ["  let r = &a[2_u64..6_u64];", "  set r = &a[0_u64..4_u64];", "  let x = &r^[0_u64..2_u64];",
      "  let y = &r^[2_u64..4_u64];", "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"],
    [([3], 2, .run), ([5], 2, .run)]),
  ("two parts of it that share an element",
    six ["  let r = &a[2_u64..6_u64];", "  set r = &a[0_u64..4_u64];", "  let x = &r^[0_u64..2_u64];",
      "  let y = &r^[1_u64..4_u64];", "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], [([3], 2, .run)]),
  -- Both incoming runs cover the slices. Only the declarations overlap.
  ("two parts of one of two runs",
    parted "0_u64..4_u64" "2_u64..6_u64" ["  let x = &r^[0_u64..2_u64];", "  let y = &r^[2_u64..4_u64];",
      "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], [([3], 2, .run)]),
  ("the second slice exceeds one incoming run",
    parted "0_u64..4_u64" "2_u64..5_u64" ["  let x = &r^[0_u64..2_u64];", "  let y = &r^[2_u64..4_u64];",
      "  set x^[1_u64] = 1_u64;", "  set y^[0_u64] = 2_u64;"], []),
  ("a copy of a reference rebound since, beside the element the reference leads to now",
    six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set r = &a[0_u64];", "  set q^ = 1_u64;",
      "  set a[0_u64] = 2_u64;"], [lets, ([4], 3, .run)]),
  ("the same beside the element the copy leads to",
    six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set r = &a[0_u64];", "  set q^ = 1_u64;",
      "  set a[1_u64] = 2_u64;"], [lets, ([4], 2, .run)]),
  ("the copy of one rebound to another array since, beside that array",
    mainOf [array "a" 6, array "b" 6, "  let r = &a[1_u64];", "  let q = r;", "  set r = &b[1_u64];", "  set q^ = 1_u64;",
      "  set b[1_u64] = 2_u64;"], [lets, ([4], 3, .run)]),
  ("the same beside the element it leads to",
    mainOf [array "a" 6, array "b" 6, "  let r = &a[1_u64];", "  let q = r;", "  set r = &b[1_u64];", "  set q^ = 1_u64;",
      "  set a[1_u64] = 2_u64;"], [lets, ([4], 2, .run)]),
  ("a part of a run whose reference is rebound since",
    six ["  let r = &a[0_u64..4_u64];", "  let q = &r^[1_u64..3_u64];", "  set r = &a[3_u64..6_u64];",
      "  set q^[0_u64] = 1_u64;", "  set a[4_u64] = 2_u64;"], [([4], 2, .run)]),
  ("the same beside the element it leads to",
    six ["  let r = &a[0_u64..4_u64];", "  let q = &r^[1_u64..3_u64];", "  set r = &a[3_u64..6_u64];",
      "  set q^[0_u64] = 1_u64;", "  set a[1_u64] = 2_u64;"], []),
  ("a reference that each round of an outer loop rebinds alike",
    turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[i] = i;" ++ ["    set r = &a[3_u64..6_u64];"]),
    [lets, ([3, 0, 0, 0, 0], 1, .loop)]),
  ("one element through it",
    turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[0_u64] = i;" ++ ["    set r = &a[3_u64..6_u64];"]), [lets]),
  ("the element the round before formed it for beside this round's of another array",
    previousElement, [lets, ([3, 0, 0], 2, .run)]),
  ("the same beside this round's of its own array",
    turning ["  let r = &a[0_u64];"] ["    set r^ = 1_u64;", "    set a[j] = 2_u64;", "    set r = &a[j];"], [lets]),
  ("a reference that each round rebinds to a place of another shape",
    unlike (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]),
    [lets, formed, ([4, 0, 0, 0, 0], 1, .loop)]),
  ("one element through it", unlike (over "r" "set r^[0_u64] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]),
    [lets, formed]),
  ("a copy of it, the reference rebound since",
    unlike (["    let q = r;", "    set r = &p^[1_u64..5_u64];"] ++ over "q" "set q^[i] = i;"),
    [lets, formed, ([4, 0, 2, 0, 0], 1, .loop)]),
  ("one element through the copy",
    unlike (["    let q = r;", "    set r = &p^[1_u64..5_u64];"] ++ over "q" "set q^[0_u64] = i;"), [lets, formed]),
  ("an element through it beside another array",
    unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set b[0_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"], [lets, formed, ([4, 0, 0, 0, 0], 2, .run)]),
  ("the same beside an element of its own",
    unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set a[5_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"], [lets, formed]),
  ("a reference that each of two loops, one in the other, rebinds to another shape",
    nestedRebinding [] (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]),
    [lets, formed, ([4, 0, 0, 0, 0, 0, 0], 1, .loop)]),
  ("one element through it",
    nestedRebinding [] (over "r" "set r^[0_u64] = i;" ++ ["    set r = &p^[1_u64..5_u64];"]), [lets, formed]),
  ("what it led to in the outer loop's round beside another array",
    nestedRebinding [] (first := ["    let q = r;"]) (reaching 3 "q" ["  set q^[0_u64] = 1_u64;", "  set b[1_u64] = 2_u64;"] ++
      ["    set r = &p^[1_u64..5_u64];"]), [lets, formed, ([4, 0, 1, 0, 0, 0, 0], 2, .run)]),
  ("the same beside another element of what it leads to in the inner loop's",
    nestedRebinding [] (first := ["    let q = r;"]) (reaching 3 "q" (reaching 3 "r"
      ["  set q^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"]) ++ ["    set r = &p^[1_u64..5_u64];"]), [lets, formed]),
  ("the private header's opaque offset cannot be equated to i even when every assignment uses i [REF-1]",
    six (times 3 ["    let q = &a[i];", "    for (k in 0_u64..2_u64) {", "      set q^ = k;", "      set q = &a[i];", "    }"]), []),
  ("the elements of a parameter that is a run",
    pourRuns "writes(r)" [("r", "&[u64]")] (times 3 ["    set r^[i] = i;"]), [([0], 1, .loop)]),
  ("one element of it", pourRuns "writes(r)" [("r", "&[u64]")] (times 3 ["    set r^[0_u64] = i;"]), []),
  ("the elements of a parameter whose run may cross pages",
    pourRuns "writes(r)" [("r", "&Run<u64>")] (times 3 ["    set r^[i] = i;"]), [([0], 1, .loop)]),
  ("one element of that", pourRuns "writes(r)" [("r", "&Run<u64>")] (times 3 ["    set r^[0_u64] = i;"]), []),
  ("the elements of a run of arrays, each written whole",
    rows (times 2 ["    set r^[i] = array_filled::<u64, 4>(value: i);"]), [([0], 1, .loop)]),
  ("one element of it", rows (times 2 ["    set r^[0_u64] = array_filled::<u64, 4>(value: i);"]), []),
  ("an element of it through a reference beside another",
    rows ["  let e = &r^[0_u64];", "  set e^ = array_filled::<u64, 4>(value: 1_u64);",
      "  set r^[1_u64] = array_filled::<u64, 4>(value: 2_u64);"], [([1], 2, .run)]),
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
    [([4], 2, .run), ([6], 1, .loop)]),
  ("two elements of one run formed twice",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"],
    [([4], 2, .run), ([6], 2, .run)]),
  ("one element of it",
    between ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"],
    [([4], 2, .run)]),
  ("two offsets of two runs not known to be one",
    between ["  let r = &a[lo..hi];", "  let q = &a[0_u64..hi];", "  set r^[0_u64] = 1_u64;",
      "  set q^[1_u64] = 2_u64;"],
    [([4], 2, .run)]),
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
  ("a call without a linked declaration", taking "host_one", [lets]),
  ("a call of a function with one", taking "one", [lets, ([2], 2, .run)]),
  ("the binder's element, written by a call", putAt "i", [([1], 1, .loop)]),
  ("one element written by every call", putAt "0_u64", []),
  ("a call beside a write to another element", putValue 0, [([0], 3, .run), ([4], 2, .run)]),
  ("a call beside a write to the element it reads", putValue 1, [([0], 3, .run)]),
  ("every assignment writes element zero after the call", resetTarget, []),
  ("a declaration by a conditional", conditional "y", [lets, ([2], 2, .run)]),
  ("the same beside an assignment of what the condition reads", conditional "x", [lets]),
  ("a value match beside an independent write", selectedValue "spare", [([0], 2, .run)]),
  ("write of the scrutinee", selectedValue "x", []),
  ("write of a value read in one arm", selectedValue "y", []),
  ("write of the delivered binding", selectedValue "z", []),
  ("dispatch on a borrow beside an independent replacement", borrowedMatch "dst", [([0], 2, .run)]),
  ("replacement of the borrowed enum whose tag dispatch reads", borrowedMatch "c", []),
  ("an owned enum payload delivered to a binding", ownedMatch "spare", [([0], 2, .run)]),
  ("a read confined to the second arm", ownedMatch "fallback", []),
  ("a reference delivered from a payload or a local", pickedPayload "spare", [([1], 2, .run)]),
  ("one of its possible targets", pickedPayload "fallback", []),
  ("writes through sibling payload bindings", armWrites "b", [([0, 0, 0], 2, .run)]),
  ("writes through the same payload binding", armWrites "a", []),
  ("a payload below one of two separated parameters", payloadBeside "spare", [([0, 0, 0], 2, .run)]),
  ("two writes below the same parameter", payloadBeside "v", []),
  ("writes to distinct fields of an open state", stateWrites "right", [([0, 0, 0], 2, .run)]),
  ("writes to the same field of an open state", stateWrites "left", []),
  ("original state through a copy beside the new target", reboundState, [([0, 0, 2], 2, .run)]),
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
    [([0], 3, .run), ([5], 2, .run)]),
  ("beside one its member writes otherwise", beside [addOne, "    set s = z;"] ["  let k = 2_u64;"],
    [([0], 3, .run), ([5], 2, .run)]),
  ("beside one its member reads through an outer reference",
    beside [addOne, "    set y = r^;"] ["  if z == 5_u64 {", "    let k = 1_u64;", "  }"],
    [([0], 3, .run), ([5], 2, .run)])]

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
    [([0], []), ([5], [cell "z" 4 "2 u64"])]),
  ("beside one its member writes otherwise", beside [addOne, "    set s = z;"] ["  let k = 2_u64;"],
    [([0], []), ([5], [])]),
  ("beside one its member reads through an outer reference",
    beside [addOne, "    set y = r^;"] readsOnly, [([0], []), ([5], [])]),
  ("and through a reference formed from it", renewed, [([0], []), ([5], []), ([5, 0, 0], [])]),
  ("and through a rebound parameter", rebound, [([0], []), ([3], [])]),
  ("the same without the reference", beside [addOne] ["  let k = 2_u64;"], [([0], []), ([5], [cell "s" 1 "+wrap u64"])])]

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

-- An external call with no linked declaration still has an unresolved write.
#guard writesUnplaced (taking "host_one") "main" [2]
#guard !writesUnplaced (taking "one") "main" [2]

/-- The single write of the iteration, including the case where it conflicts. -/
def putOffsets (src : Source) : Option (List SiteOffset) := do
  let f ← src.fn? "main"
  let (m, _) ← memberOf params src f [] (.iteration [1])
  let [a] := m.accesses.filter (·.use == .write) | none
  let q ← a.place
  guard (!a.own && q.place == ⟨.binding (binderName "a" [0]), [.index arrayCell (.at 0)]⟩ && q.current.isNone)
  return q.offsets

#guard putOffsets (putAt "i") == some [.value (binderName "i" [1, 0]) [1, 0, 0]]
#guard putOffsets (putAt "0_u64") == some [.lit 0]

/-- A scalar binding as seen at a standalone statement. -/
def statementBinding (fn : String) (p : SPos) (r : String) : SitePlace :=
  { SitePlace.binding r with fn, here := p, path := [.statement p p] }

/-- Inspect the first member alone so the replacement cannot supply the read. -/
def readsBorrowedTag (other : String) : Bool := Id.run do
  let src := borrowedMatch other
  let some f := src.fn? "pick" | return false
  let some (m, _) := memberOf params src f [] (.statement [0] [0]) | return false
  return m.accesses.any fun a => !a.own && a.use == .read && a.place.any fun q =>
    q.fn == "pick" && q.here == [0] && q.current.isNone && q.place == ⟨.binding "c", []⟩

#guard readsBorrowedTag "dst"
#guard readsBorrowedTag "c"

def readsArgument (src : Source) : Bool := Id.run do
  let some f := src.fn? "main" | return false
  let some (m, _) := memberOf params src f [] (.statement [4] [4]) | return false
  let k := binderName "k" [1]
  let element : TargetPlace :=
    { place := ⟨.binding (binderName "a" [0]), [.index arrayCell (.at 0)]⟩, offsets := [.value k [4]] }
  return m.accesses.any (fun a => !a.own && a.use == .read && a.place == some (statementBinding "main" [4] k)) &&
    m.accesses.any (fun a => !a.own && a.use == .read && a.place.any (·.toTargetPlace == element)) &&
    m.accesses.any (fun a => !a.own && a.use == .write && a.place == some (statementBinding "main" [4] (binderName "dst" [2])))

#guard readsArgument (putValue 0) && readsArgument (putValue 1)

-- A return leaves its member regardless of the accesses. Check both writes
-- directly, including the one whose offset can no longer use the entry value.
def afterReset (src : Source) (fn : String) (p k : SPos) : Bool := Id.run do
  let some f := src.fn? fn | return false
  let some (m, _) := memberOf params src f [] (.statement p p) | return false
  let writes := (m.accesses.filter (·.use == .write)).map (·.place)
  return writes.length == 2 && writes.contains (some (statementBinding fn p (binderName "k" k))) && writes.contains none

#guard afterReset resetTarget "main" [1, 0, 1] [1, 0, 0]
#guard afterReset resetResult "pair" [2] [1]

-- What is below a parameter that is a run, by the parameter's name or through a
-- reference formed below it.
#guard !writesUnplaced (rows ["  set r^[0_u64] = array_filled::<u64, 4>(value: 1_u64);"]) "pour" [0]
#guard !writesUnplaced (rows ["  let e = &r^[1_u64];", "  set e^ = array_filled::<u64, 4>(value: 1_u64);"]) "pour" [1]

-- The site uses the source's slot function. Both run layouts read a
-- capture in order, while a window needs its descriptor.
#guard ((siteStateSetting (mainOf [])).listedLayout (.owned (.run false (.int 64 false)))).isSome
#guard ((siteStateSetting (mainOf [])).listedLayout (.owned (.run true (.int 64 false)))).isSome
#guard ((siteStateSetting (mainOf [])).listedLayout
  (.owned (Kernel.Ty.prelude "Slots" [.int 64 false] [.lit 4]))).isNone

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

/-- Both branches copy the same captured element back to `r`. The last
binding can be any of three statements, but there is only one target. -/
def copiedBack : Source :=
  programOf ["fn pick(c: u64, d: u64) -> result: unit pure {", array "a" 2, "  let k = 0_u64;", "  let r = &a[k];",
    "  if c == 0_u64 {", "    let x = r;", "    set r = x;", "  }",
    "  if d == 0_u64 {", "    let y = r;", "    set r = y;", "  }",
    "  set r^ = 1_u64;", "  set a[1_u64] = 2_u64;", "  return unit;", "}"]

def copyCounts : Option (Nat × Nat) := do
  let f ← copiedBack.fn? "pick"
  let w := RefFlow.of (FnReads.of params copiedBack f)
  let r := binderName "r" [2]
  guard w.closed
  let targets := w.targets [5] r
  guard (targets.all Option.isSome)
  return ((w.at_ ([5], 0) r).length, targets.length)

#eval show IO Unit from do
  unless copyCounts == some (3, 1) do
    throw <| IO.userError s!"expected three last bindings and one target, got {reprStr copyCounts}"

/-- Inside an iteration, two more copies must still read the offset from
the outer copy, even though its source has since been rebound. -/
def copyInside : Bool := Id.run do
  let src := elementAt (["  let q = r;", "  set r = &a[0_u64];"] ++
    times 2 ["    let x = q;", "    let y = x;", "    set y^ = i;"])
  let some f := src.fn? "main" | return false
  let c := MemberCtx.of params src f [] (.iteration [5])
  let p := [5, 0, 2]
  let atWrite := fun x => c.placesAt p (.node "place" [.node "pbase" [wordLeaf x], .node "psuffix" [wordLeaf "^"]])
  let [some q] := atWrite "q" | return false
  let [some y] := atWrite "y" | return false
  let holder := binderName "q" [3]
  -- The launch table must be the function's. At the write it records y's
  -- own binding, while the view through y still gets the offset from q.
  let localName := binderName "y" [5, 0, 1]
  let [some bound] := c.flow.targets p localName | return false
  return q.offsets == [.captured (binderName "k" [1]) [2] holder] &&
    y.toTargetPlace == q.toTargetPlace && bound == q.toTargetPlace.heldBy localName

#guard copyInside

-- Keep the old run-only table as a control for the chapter cells.
/-- The cells by which a run of the elements of an array or of another run is
formed [REF-4]: the elements in the order of their offsets, one slot each. -/
def siteRunCells : TypeCells MT where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem t := (elementOf? t).map MT.owned
  window _ := false
  subscript _ := directSubscript
  rangeKind t := (elementOf? t).map fun _ => if isPagedRun t then .run else .contiguous
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive t := (elementOf? t).isNone
  scalar
    | .owned (.int bits signed), v => v.isInt bits signed
    | _, _ => false
  releaseAction _ := false
  word := .owned (.int 64 false)
  size t := (arrayOf? t).map Prod.snd
  noValue t := (runOf? t).isSome

/-- Check the inferred binding, the place of the borrow, the state and
the path compared for overlap. The two run kinds have the same indices. -/
def sliceKind (spelling : String) (paged : Bool) (kind : RangeKind) : Bool := Id.run do
  let src := pourRuns "writes(r)" [("r", spelling)]
    ("  let q = &r^[0_u64..2_u64];" :: times 2 ["    set q^[i] = i;"])
  let some f := src.fn? "pour" | return false
  let c := FnReads.of params src f
  let some (q, some place) := c.formsAt [0] | return false
  let some r := through? f [0] place | return false
  let some part := c.readFrom [0] place (c.atEntry r).place | return false
  let [.range cell _ _] := part.place.steps | return false
  let e := Ty.int 64 false
  let ref := MT.ref (.run paged e)
  let base := MT.owned (.run paged e)
  return (c.tys.lookup q).any (MT.same ref) && part.ty.any (MT.same base) &&
    (secondCaseRelSetting.referent ref).any (MT.same base) && siteRunCells.rangeKind base == some kind &&
    (siteStateSetting src).rangeCells.any (fun cells => cells.rangeKind base == some kind) &&
    siteCells.rangeKind cell == some kind && derived src == [([1], 1, .loop)]

#guard sliceKind "&[u64]" false .contiguous
#guard sliceKind "&Run<u64>" true .run

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, sites) =>
    let got := derived src
    if got == sites then none else some s!"{what}: {reprStr got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- An arm's position is not its variant number. Both targets reach the join. -/
def payloadTargets : Bool := Id.run do
  let src := pickedPayload "spare"
  let some f := src.fn? "pick" | return false
  let flow := RefFlow.of (FnReads.of params src f)
  let qs := flow.targets [1] (binderName "r" [0])
  let ps := qs.map fun x => x.map (·.place)
  return ps.length == 2 && ps.contains (some ⟨.refParam "c", [.payload 1 0]⟩) &&
    ps.contains (some ⟨.binding "fallback", []⟩)

#guard payloadTargets

/-- Compare the actual entering edge and the symbolic program with the
declaration, including every state beside the mutable one. -/
def opensAll (src : Source) (states : List (String × Ty))
    (pos : Nat := 0) (prm : RowParams := params) : Bool := Id.run do
  let some f := src.fn? "paint" | return false
  let pt : SourcePt := { fn := "paint", pos := [pos] }
  let [e] := (fnEdges prm (siteStateParams src prm) src f).2.filter (·.src == pt) | return false
  let expected := states.map fun (x, _) =>
    let b := binderName x [pos, 0]
    (referentName b, b)
  let types := siteBindings src f prm
  return e.dst.pos == [pos, 0, 0] && e.opens == expected && (siteSym prm src f).opens pt == expected &&
    states.all fun (x, t) =>
      let b := binderName x [pos, 0]
      (types.lookup b).any (MT.same (.ref (.one t))) &&
        (e.acts.any fun
          | .form value root [] u none =>
            root == referentName b && MT.same u (.ref (.one t)) &&
              e.acts.any fun
                | .declare localName dest source _ => localName == x && dest == b && source == value
                | _ => false
          | _ => false) &&
        e.acts.any fun
          | .atomic r _ u _ => r == referentName b && MT.same u (.owned t)
          | _ => false

def openBeside : Source :=
  programOf ["fn paint(h: &Shared<u64>, stop: &SharedRead<std::time::CancelState>) -> result: unit reads(h), reads(stop) waits {",
    "  atomic s = &h^, flag = &stop^ {", "    let fired = flag^.fired;", "    set s^ = 1_u64;",
    "  }", "  return unit;", "}"]

#guard opensAll reboundState [("s", .int 64 false)]
#guard opensAll openBeside [("s", .int 64 false), ("flag", .named (.host "std::time::CancelState") [] [] [])]
#guard !opensAll openBeside [("s", .int 64 false)]

/-- Read the state type from the declared input, independently of the
object call. Check both the handle type and the edge it opens. -/
def localPair (copies : List String) (handle : String) (readOnly : Bool) (second : String := "two") : Bool := Id.run do
  let body := if readOnly then ["    let seen = s^.one;"]
    else ["    set s^.one = 1_u64;", s!"    set s^.{second} = 2_u64;"]
  let src := programOf (["struct Pair {", "  one: u64;", "  two: u64;", "}",
    "fn paint(start: Pair) -> result: unit pure waits {",
    "  let pair = shared_new::<Pair>(value: start);"] ++ copies ++
    [s!"  atomic s = &{handle} \{"] ++ body ++ ["  }", "  return unit;", "}"])
  let prm := { params with callee := firstCaseParams.callee, readOnlyTarget := firstCaseParams.readOnlyTarget }
  let some f := src.fn? "paint" | return false
  let tys := siteBindings src f prm
  let some (.owned t) := tys.lookup "start" | return false
  let kind := if readOnly then "SharedRead" else "Shared"
  let idx := copies.length
  let group := (sitesOf prm src).any fun site => site.first == [idx + 1, 0, 0] && site.count == 2 && site.form == .run
  return (tys.lookup (binderName handle [idx])).any (MT.same (.owned (Ty.prelude kind [t]))) &&
    opensAll src [("s", t)] (idx + 1) prm && group == (!readOnly && second == "two")

def readPair := "  let view = shared_read::<Pair>(shared: &pair);"

#guard localPair [] "pair" false
#guard localPair [] "pair" false "one"
#guard localPair ["  let other = shared_share::<Pair>(shared: &pair);"] "other" false
#guard localPair [readPair] "view" true
#guard localPair [readPair, "  let other = shared_read_share::<Pair>(shared: &view);"] "other" true

/-- Both arms use the same spelling and omit a field. Their written order
is the reverse of the declaration order, and the selected field differs. -/
def repeated : Source :=
  programOf ["enum Pairing {", "  First(a: u64, b: u64);", "  Second(a: u64, b: u64);", "}",
    "fn paint(c: &Pairing) -> result: unit writes(c) {", "  match c^ {",
    "    Second(b: part, ..) => {", "      set part^ = 1_u64;", "    }",
    "    First(a: part, ..) => {", "      set part^ = 2_u64;", "    }", "  }", "  return unit;", "}"]

def dispatchChecks : Bool := Id.run do
  let prm := { params with arm := fun _ arm =>
    match (firstLeaf? arm.kids).map (·.text) with
    | some "Second" => some (1, ["a", "b"])
    | some "First" => some (0, ["a", "b"])
    | _ => none }
  let some f := repeated.fn? "paint" | return false
  let flow := RefFlow.of (FnReads.of prm repeated f)
  let base := Place.binding ([], 0) "pair"
  let value := Owned.int 64 false 0
  let check := fun (tag k : Nat) => Id.run do
    let input : EntryStart :=
      { args := [("c", .ref base)],
        caller := [("pair", .agg false tag (.full value (.full value .nil)))] }
    let m := Machine.startAt (entryOf f) [] input
    let .ok st _ (.goto dst) := execRow {} (sourceRowOf prm repeated posInfo (entryOf f) input.act) m.store []
      | return false
    let binder := binderName "part" [0, k]
    let [some q] := flow.targets [0, k, 0] binder | return false
    return dst.pos == [0, k, 0] && q.place == ⟨.refParam "c", [.payload tag tag]⟩ &&
      referredPlace st input.act binder == some (base.below [tag]) &&
      (referredPlace st input.act (binderName "part" [0, 1 - k])).isNone
  let loc := fun v => Loc.path (⟨.refParam "c", [.payload v v]⟩ : RPlace String)
  return check 1 0 && check 0 1 && judgeLoc siteCells (fun _ => false) (loc 0) (loc 1) != .disjoint &&
    !rootsApart (.state "first") (.state "second")

#guard dispatchChecks

-- [PAR-1] Even an unused argument reads its reference variable. The
-- middle statement is independent of both ends of the proposed run.
def unusedArgument (arg : String) : Source :=
  programOf (["fn ignore(slot: &u64) -> result: unit pure {", "  return unit;", "}",
    "fn main() -> result: u64 pure {"] ++ words ++
    ["  let r = &x;", "  set r = &y;", "  let k = 1_u64;", s!"  ignore(slot: {arg});",
     "  return k;", "}"])

#eval show IO Unit from do
  let failures := [("r", 2), ("&y", 3)].filterMap fun (arg, count) =>
    let got := derived (unusedArgument arg)
    if got == [lets, ([3], count, .run)] then none
    else some s!"unused argument {arg}: expected run of {count} at [3] after lets, got {reprStr got}"
  unless failures.isEmpty do throw <| IO.userError ("\n".intercalate failures)

end DerivedSites
