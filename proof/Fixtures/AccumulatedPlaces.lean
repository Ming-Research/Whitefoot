import Fixtures.AccumulatedForms

/-! # Accumulation into elements, fields and referents (PAR-4)

Each accepted program holds a loop whose iterations add to elements of an array,
to a field, or to what a reference leads to, and the judgment permits the site
with the cells listed. Each refused one differs in what [PAR-4] rests on: its
members' obligations are proved, and the loop is refused all the same. The verdicts
are the ones the compiler gives the like loops of its corpus
(`compiler/src/driver/tests/kernel_corpus.rs`), but for the entries marked as
limits, which the draft permits and this reading does not. -/

namespace AccumulatedPlaces

open Kernel DerivedSites AccumulatedForms

/-! ## The programs -/

/-- What a cell stands for, as the lists below write it. -/
def told (c : SiteCell) : String :=
  let root := match c.shape.root with
    | .refParam x => x ++ "^"
    | _ => c.root
  root ++ String.join (c.shape.steps.map fun
    | .field i => s!".{i}"
    | .at n => s!"[{n}]"
    | .any => "[*]")

/-- The binding `x` declared at statement `i` of the body, with steps below
it. -/
def below (x : String) (i : Nat) (steps : String := "") : String := binderName x [i] ++ steps

/-- An array of four subscripts, `0, 2, 2, 1`, after an array `h` of four
elements. -/
def subscripts : List String :=
  [array "h" 4, array "d" 4, "  set d[1_u64] = 2_u64;", "  set d[2_u64] = 2_u64;", "  set d[3_u64] = 1_u64;"]

/-- Four iterations of `body`, each where the subscript `k` it reads is below
four. -/
def guarded (body : List String) (d : String := "d") : List String :=
  times 4 ([s!"    let k = {d}[i];", "    if k < 4_u64 {"] ++ body.map ("  " ++ ·) ++ ["    }"])

/-- The loop over `h` in `main`, its sixth statement. -/
def histogram (body : List String) (others : List String := []) : Source :=
  mainWith others (subscripts ++ guarded body)

/-- Run loops that bind local references in a returning function. Edge
releases apply only to owned bindings. The frame drop removes out-of-scope
references before comparing the entire store at the host exit. -/
def returningHistogram (body : List String) (others : List String := []) : Source :=
  mainWith (others ++ ["fn build() -> result: Array<u64, 4> pure {"] ++
    subscripts ++ guarded body ++ ["  return h;", "}"]) ["  let h = build();"]

/-- The same beside an array `a` of four elements, the seventh. -/
def histogramWith (body : List String) (others : List String := []) : Source :=
  mainWith others (subscripts ++ [array "a" 4] ++ guarded body)

/-- The loop in a function that is given the arrays. -/
def referred (body : List String) : Source :=
  mainWith (["fn count(h: &Array<u64, 4>, d: &Array<u64, 4>) -> result: unit reads(d), writes(h) {"] ++
      guarded body "d^" ++ ["  return unit;", "}"])
    (subscripts ++ ["  count(h: &h, d: &d);"])

def record : List String := ["struct Tally {", "  count: u64;", "  other: u64;", "}"]

/-- Four iterations over a struct `s`, the second statement of `main`. -/
def tally (body : List String) (others : List String := []) : Source :=
  mainWith (record ++ others) ("  let s = Tally(count: 1_u64, other: 2_u64);" :: times 4 body)

/-- The loop over an array of structs `h`, the seventh statement of `main`. -/
def tallies (body : List String) (others : List String := []) : Source :=
  mainWith (record ++ others) (["  let s = Tally(count: 1_u64, other: 2_u64);", "  let h = array_filled::<Tally, 4>(value: s);"] ++
    subscripts.drop 1 ++ guarded body)

/-- A function over an array of four elements and a subscript, with the statements
`body`. -/
def onArray (name : String) (body : List String) : List String :=
  [s!"fn {name}(h: &Array<u64, 4>, k: u64) -> result: unit writes(h) \{"] ++ body ++ ["  return unit;", "}"]

/-- Adds to the element of a number below four. -/
def hit : List String := onArray "hit" ["  if k < 4_u64 {", "    set h^[k] = h^[k] +wrap 1_u64;", "  }"]

/-- Repeated forwarding of an array must not enumerate paths to the
same candidate. At each level both branches pass the whole array. -/
def branchingArray : Source :=
  let layer := fun (name next : String) => onArray name
    ["  if k == 0_u64 {", s!"    {next}(h: h, k: 1_u64);", "  } else {", s!"    {next}(h: h, k: k);", "  }"]
  histogram ["    outer(h: &h, k: k);"] (hit ++ layer "inner" "hit" ++ layer "outer" "inner")

#eval show IO Unit from do
  let shapes := MemberCtx.writtenBelow DerivedSites.params branchingArray (branchingArray.fns.length + 1) "outer" "h"
  unless shapes.map (·.steps) == [[.any]] do
    throw <| IO.userError s!"forwarded array: expected one element family, got {reprStr shapes}"

/-- A function `note` over a `Tally`, with the statements `body`. -/
def onTally (body : List String) : List String :=
  ["fn note(s: &Tally, v: u64) -> result: unit writes(s) {"] ++ body ++ ["  return unit;", "}"]

/-- A loop over an array of arrays, where each iteration adds to the elements of
one of them, whose number `row` gives. -/
def rows (row : String) : Source :=
  mainWith (["fn count(m: &Array<Array<u64, 3>, 2>, d: &Array<u64, 4>) -> result: unit reads(d), writes(m) {"] ++
    times 4 [s!"    let k = {row};", "    if k < 2_u64 {", "      for (j in 0_u64..3_u64) {",
      "        set m^[k][j] = m^[k][j] +wrap 1_u64;", "      }", "    }"] ++ ["  return unit;", "}"])
    ([array "line" 3, "  let m = array_filled::<Array<u64, 3>, 2>(value: line);"] ++
      subscripts.drop 1 ++ ["  count(m: &m, d: &d);"])

/-- Gives what its parameter leads to another value. -/
def bump : List String := ["fn bump(p: &u64) -> result: unit writes(p) {", "  set p^ = 0_u64;", "  return unit;", "}"]

/-- A loop over the reference parameter `p`, called once. -/
def total (body : List String) : Source :=
  mainWith (["fn total(p: &u64) -> result: unit writes(p) {"] ++ times 4 body ++ ["  return unit;", "}"])
    ["  let s = 10_u64;", "  total(p: &s);"]

/-- Only the branch uses the reference. The input has two occurrences of
category 2 and none of 3. -/
def category (n : Nat) : Source :=
  referred [s!"    if k == {n}_u64 \{", "      set h^[k] = h^[k] +wrap 1_u64;", "    }"]

/-- The bound on the literal follows from the two guards. No iteration
can reach the write, so a join must not look up this element. -/
def absent : Source :=
  histogram ["    if 9_u64 < k {", "      set h[9_u64] = h[9_u64] +wrap 1_u64;", "    }"]

def nextSubscript : Source :=
  mainOf (array "h" 4 :: times 4 ["    let t = 0_u64;", "    for (j in 0_u64..3_u64) {",
    "      if j == 0_u64 {", "        set t = h[j];", "      } else {", "        set h[j] = t +wrap 1_u64;", "      }",
    "    }"])

/-- Last values in main, before the bindings go out of scope. -/
def bins (ns : List Int) : MemberProbe.Watched := ("h", [0], MemberProbe.cells ns)

def pair (n : Int) : Owned := .agg false 0 (.full (.int 64 false n) (.full (.int 64 false 2) .nil))

def tallied (ns : List Int) : MemberProbe.Watched :=
  ("h", [1], .owned (.fullArray (ns.map pair)))

def matrix : MemberProbe.Watched :=
  ("m", [1], .owned (.fullArray (List.replicate 2 (.fullArray (List.replicate 3 (.int 64 false 1))))))

def scalar (n : Int) : MemberProbe.Watched := ("s", [0], MemberProbe.u64V n)

/-- A program whose loop at `first` of `fn` is a permitted site with these cells,
each with its row or constant. -/
structure Accepted where
  name : String
  source : Source
  fn : String := "main"
  first : SPos := [5]
  watch : MemberProbe.Watched := bins [1, 1, 2, 0]
  cells : List (String × String) := [(below "h" 0 "[*]", "+wrap u64")]

def addOne : String := "    set h[k] = h[k] +wrap 1_u64;"

def accepted : List Accepted := [
  { name := "a histogram", source := histogram [addOne] },
  { name := "a histogram through reference parameters", source := referred ["    set h^[k] = h^[k] +wrap 1_u64;"],
    fn := "count", first := [0], cells := [("h^[*]", "+wrap u64")] },
  { name := "the same with the subscript assigned in a branch",
    watch := bins [2, 0, 2, 0],
    source := referred ["    if i == 3_u64 {", "      set k = 0_u64;", "    }", "    set h^[k] = h^[k] +wrap 1_u64;"],
    fn := "count", first := [0], cells := [("h^[*]", "+wrap u64")] },
  { name := "a reference to an array used in two iterations", watch := bins [0, 0, 2, 0],
    source := category 2,
    fn := "count", first := [0], cells := [("h^[*]", "+wrap u64")] },
  { name := "a reference to an array used in no iteration", watch := bins [0, 0, 0, 0],
    source := category 3,
    fn := "count", first := [0], cells := [("h^[*]", "+wrap u64")] },
  { name := "a literal subscript outside the array in an unreachable branch",
    watch := bins [0, 0, 0, 0],
    source := absent, cells := [] },
  { name := "a loop that adds to what its parameter leads to", watch := scalar 16,
    source := total ["    set p^ = p^ +wrap i;"],
    fn := "total", first := [0], cells := [("p^", "+wrap u64")] },
  { name := "a scalar reference used in two iterations",
    watch := scalar 11,
    source := total ["    if i < 2_u64 {", "      set p^ = p^ +wrap i;", "    }"],
    fn := "total", first := [0], cells := [("p^", "+wrap u64")] },
  { name := "a scalar reference used in no iteration",
    watch := scalar 10,
    source := total ["    if i == 9_u64 {", "      set p^ = p^ +wrap i;", "    }"],
    fn := "total", first := [0], cells := [] },
  { name := "a scalar reference unused at the supplied bound", watch := scalar 10,
    source := mainWith (["fn total(p: &u64, n: u64) -> result: unit writes(p) {"] ++
      times 4 ["    if i < n {", "      set p^ = p^ +wrap i;", "    }"] ++ ["  return unit;", "}"])
      ["  let s = 10_u64;", "  total(p: &s, n: 0_u64);"],
    fn := "total", first := [0], cells := [("p^", "+wrap u64")] },
  { name := "the same by a call",
    watch := scalar 16,
    source := mainWith (adder ++ ["fn total(p: &u64) -> result: unit writes(p) {"] ++ times 4 ["    add(p: p, v: i);"] ++
      ["  return unit;", "}"]) ["  let s = 10_u64;", "  total(p: &s);"],
    fn := "total", first := [0], cells := [("p^", "+wrap u64")] },
  { name := "a field beside a read of another", watch := ("s", [0], .owned (pair 5)),
    source := tally ["    set s.count = s.count +wrap 1_u64;", "    let o = s.other;"],
    first := [1], cells := [(below "s" 0 ".0", "+wrap u64")] },
  { name := "an operand from a separate field", watch := ("s", [0], .owned (pair 9)),
    source := tally ["    set s.count = s.count +wrap s.other;"],
    first := [1], cells := [(below "s" 0 ".0", "+wrap u64")] },
  { name := "an operand from a separate element", watch := bins [8, 2, 0, 0],
    source := mainOf ([array "h" 4, "  set h[1_u64] = 2_u64;"] ++
      times 4 ["    set h[0_u64] = h[0_u64] +wrap h[1_u64];"]),
    first := [2], cells := [(below "h" 0 "[0]", "+wrap u64")] },
  { name := "a field of each element", watch := tallied [2, 2, 3, 1],
    source := tallies ["    set h[k].count = h[k].count +wrap 1_u64;"],
    first := [6], cells := [(below "h" 1 "[*].0", "+wrap u64")] },
  { name := "elements of an array of arrays", watch := matrix,
    source := rows "d^[i]", fn := "count", first := [0],
    cells := [("m^[*][*]", "+wrap u64")] },
  { name := "through a reference the member forms",
    fn := "build", source := returningHistogram ["    let r = &h[k];", "    set r^ = r^ +wrap 1_u64;"] },
  { name := "through such a reference passed to a call",
    watch := bins [0, 3, 3, 0],
    fn := "build", source := returningHistogram ["    let r = &h[k];", "    add(p: r, v: i);"] adder },
  { name := "read through such a reference and written by the subscript",
    fn := "build", source := returningHistogram ["    let r = &h[k];", "    set h[k] = r^ +wrap 1_u64;"] },
  { name := "an element passed to a call", watch := bins [0, 3, 3, 0],
    source := histogram ["    add(p: &h[k], v: i);"] adder },
  { name := "a field passed to a call", watch := ("s", [0], .owned (pair 7)),
    source := tally ["    add(p: &s.count, v: i);"] adder, first := [1],
    cells := [(below "s" 0 ".0", "+wrap u64")] },
  { name := "one element passed to a call",
    watch := bins [0, 6, 0, 0],
    source := mainWith adder (array "h" 4 :: times 4 ["    add(p: &h[1_u64], v: i);"]), first := [1],
    cells := [(below "h" 0 "[1]", "+wrap u64")] },
  { name := "an array passed to a call that adds to an element", source := histogram ["    hit(h: &h, k: k);"] hit },
  { name := "the same by a second call and a reference the member forms",
    fn := "build", source := returningHistogram ["    let r = &h;", "    pass(h: r, k: k);"]
      (hit ++ ["fn pass(h: &Array<u64, 4>, k: u64) -> result: unit writes(h) {", "  hit(h: h, k: k);", "  return unit;", "}"]) },
  { name := "an array passed to a call that adds to each element",
    watch := bins [6, 6, 6, 6],
    source := mainWith (onArray "all" (times 4 ["    set h^[i] = h^[i] +wrap k;"])) (array "h" 4 :: times 4 ["    all(h: &h, k: i);"]),
    first := [1] },
  { name := "a struct passed to a call that adds to a field",
    watch := ("s", [0], .owned (pair 7)),
    source := tally ["    note(s: &s, v: i);"] (onTally ["  set s^.count = s^.count +wrap v;"]), first := [1],
    cells := [(below "s" 0 ".0", "+wrap u64")] },
  { name := "a struct of an array passed to a call that adds to a field",
    watch := tallied [1, 4, 4, 1],
    source := tallies ["    note(s: &h[k], v: i);"] (onTally ["  set s^.count = s^.count +wrap v;"]), first := [6],
    cells := [(below "h" 1 "[*].0", "+wrap u64")] },
  { name := "one constant", watch := bins [7, 7, 7, 0],
    source := histogram ["    set h[k] = 7_u64;"], cells := [(below "h" 0 "[*]", "7 u64")] },
  { name := "the old value of an element in a temporary",
    source := histogram ["    let t = h[k];", "    set h[k] = t +wrap 1_u64;"] },
  { name := "an element read into a variable that nothing uses", source := histogram ["    let x = h[0_u64];", addOne] },
  { name := "the result for an element in a temporary",
    watch := bins [0, 3, 3, 0],
    source := histogram ["    let u = h[k] +wrap i;", "    set h[k] = u;"] },
  { name := "two elements by two rows",
    watch := bins [4, 0, 0, 0],
    source := mainOf (array "h" 4 :: times 4 ["    set h[0_u64] = h[0_u64] +wrap 1_u64;",
      "    set h[1_u64] = h[1_u64] *wrap 3_u64;"]), first := [1],
    cells := [(below "h" 0 "[0]", "+wrap u64"), (below "h" 0 "[1]", "*wrap u64")] },
  { name := "an element of its own for each iteration, which no copy serves",
    watch := bins [0, 0, 0, 0],
    source := mainOf (array "h" 4 :: times 4 ["    set h[i] = 0_u64;"]), first := [1], cells := [] },
  { name := "its own element added to", watch := bins [1, 1, 1, 1],
    source := mainOf (array "h" 4 :: times 4 ["    set h[i] = h[i] +wrap 1_u64;"]),
    first := [1], cells := [] }]

/-- A program whose loop at `first` of `fn` is refused. -/
structure Refused where
  name : String
  source : Source
  fn : String := "main"
  first : SPos := [5]
  checkResolvedWrite : Bool := false

def refused : List Refused := [
  { name := "a kept sum of two accumulated fields",
    source := tally ["    let t = s.count +wrap s.other;", "    set s.count = s.count +wrap i;",
      "    set s.other = s.other +wrap i;"], first := [1] },
  { name := "a kept sum of two accumulated elements",
    source := mainOf (array "h" 4 :: times 4 ["    let t = h[0_u64] +wrap h[1_u64];",
      "    set h[0_u64] = h[0_u64] +wrap i;", "    set h[1_u64] = h[1_u64] +wrap i;"]), first := [1] },
  { name := "a kept sum of two copied elements",
    source := mainOf (array "h" 4 :: times 4 ["    let a = h[0_u64];", "    let b = h[1_u64];",
      "    let t = a +wrap b;", "    set h[0_u64] = h[0_u64] +wrap i;",
      "    set h[1_u64] = h[1_u64] +wrap i;"]), first := [1] },
  { name := "an element read besides", source := histogramWith ["    set a[i] = h[0_u64];", addOne], first := [6] },
  { name := "an element read besides that no iteration adds to, a limit of the model",
    source := histogramWith ["    if k < 3_u64 {", "      let j = k + 1_u64;", "      set h[j] = h[j] +wrap 1_u64;",
      "      set a[i] = h[0_u64];", "    }"], first := [6] },
  { name := "two rows on elements through a parameter",
    source := referred ["    set h^[k] = h^[k] +wrap 1_u64;", "    set h^[k] = h^[k] *wrap 3_u64;"],
    fn := "count", first := [0] },
  { name := "the other branch reads the accumulated array",
    source := referred ["    if k == 2_u64 {", "      set h^[k] = h^[k] +wrap 1_u64;", "    } else {",
      "      if h^[0_u64] == 0_u64 {", "        set h^[k] = h^[k] +wrap 2_u64;", "      }", "    }"],
    fn := "count", first := [0] },
  { name := "a field read besides", source := tally ["    let o = s.count;", "    set s.count = s.count +wrap 1_u64;",
    "    set s.other = o;"], first := [1] },
  { name := "the struct written whole besides",
    -- Construct outside the member so only the write can refuse the site.
    source := mainWith record (["  let s = Tally(count: 1_u64, other: 2_u64);",
      "  let zero = Tally(count: 0_u64, other: 0_u64);"] ++ times 4
      ["    set s.count = s.count +wrap 1_u64;", "    set s = zero;"]),
    first := [2] },
  { name := "an element read whole beside its field",
    source := tallies ["    let w = h[k];", "    set h[k].count = h[k].count +wrap 1_u64;"], first := [6] },
  { name := "a field of an element written plainly", source := tallies ["    set h[k].count = i;"], first := [6] },
  { name := "a subscript read from the array added to", source := rows "m^[0_u64][0_u64]", fn := "count", first := [0] },
  { name := "a parameter's referent written plainly", source := total ["    set p^ = i;"], fn := "total", first := [0] },
  { name := "a value kept elsewhere through a reference the member forms",
    source := histogramWith ["    let r = &h[k];", "    set a[i] = r^;", "    set r^ = r^ +wrap 1_u64;"], first := [6] },
  { name := "such a reference bound to another variable, a limit of the model",
    checkResolvedWrite := true,
    source := histogram ["    let r = &h[k];", "    let q = r;", "    set q^ = q^ +wrap 1_u64;"] },
  { name := "a subscript assigned after a reference was formed by it",
    source := histogram ["    let r = &h[k];", "    set k = 0_u64;", "    set h[k] = r^ +wrap 1_u64;"] },
  { name := "the same by way of a temporary",
    source := histogram ["    let r = &h[k];", "    set k = 0_u64;", "    let t = r^;", "    set h[k] = t +wrap 1_u64;"] },
  { name := "a subscript assigned after an element was read by it",
    source := histogram ["    let t = h[k];", "    set k = 0_u64;", "    set h[k] = t +wrap 1_u64;"] },
  { name := "a subscript changed by a call after an element was read by it",
    source := histogram ["    let t = h[k];", "    bump(p: &k);", "    if k < 4_u64 {",
      "      set h[k] = t +wrap 1_u64;", "    }"] bump },
  { name := "a subscript changed through a reference after another was formed by it",
    source := histogram ["    let r = &h[k];", "    let q = &k;", "    set q^ = 0_u64;", "    if k < 4_u64 {",
      "      set h[k] = r^ +wrap 1_u64;", "    }"] },
  { name := "another element written between the read and the write",
    source := histogram ["    let t = h[k];", "    set h[0_u64] = h[0_u64] +wrap 1_u64;", "    set h[k] = t +wrap 1_u64;"] },
  { name := "an element kept across the steps of the loop that counts the subscript",
    source := nextSubscript, first := [1] },
  { name := "a callee that compares an element",
    source := histogram ["    below(p: &h[k], v: i);"]
      (over "below" ["  if p^ < 100_u64 {", "    set p^ = p^ +wrap v;", "  }"]) },
  { name := "a callee that compares a field",
    source := tally ["    below(p: &s.count, v: i);"]
      (over "below" ["  if p^ < 100_u64 {", "    set p^ = p^ +wrap v;", "  }"]), first := [1] },
  { name := "an array passed to a call that writes an element plainly",
    source := histogram ["    put(h: &h, k: k);"] (onArray "put" ["  if k < 4_u64 {", "    set h^[k] = k;", "  }"]) },
  { name := "an array passed to a call that compares an element",
    source := histogram ["    cap(h: &h, k: k);"] (onArray "cap" ["  if k < 4_u64 {", "    if h^[k] < 9_u64 {",
      "      set h^[k] = h^[k] +wrap 1_u64;", "    }", "  }"]) },
  { name := "an array passed to a call beside a read of an element",
    source := histogramWith ["    hit(h: &h, k: k);", "    set a[i] = h[0_u64];"] hit, first := [6] },
  -- Through a call [PAR-4] restricts reads of the entire referent. The
  -- sibling read in the direct loop above is outside the accumulated cell.
  { name := "the call writes the whole struct by its declared row beside a read of a sibling",
    source := tally ["    note(s: &s, v: i);", "    let o = s.other;"]
      (onTally ["  set s^.count = s^.count +wrap v;"]), first := [1] },
  { name := "a struct passed to a call that adds to a field and reads another",
    source := tally ["    note(s: &s, v: i);"] (onTally ["  set s^.count = s^.count +wrap s^.other;"]), first := [1] },
  { name := "an array passed to a call that adds to one element and reads another",
    source := histogram ["    put(h: &h, k: k);"]
      (onArray "put" ["  set h^[0_u64] = h^[0_u64] +wrap h^[1_u64];"]) },
  { name := "a struct passed to a call that adds to a field and writes another plainly",
    source := tally ["    note(s: &s, v: i);"]
      (onTally ["  set s^.count = s^.count +wrap v;", "  set s^.other = v;"]), first := [1] },
  { name := "a struct passed to a call that adds to two fields, a limit of the model",
    source := tally ["    note(s: &s, v: i);"]
      (onTally ["  set s^.count = s^.count +wrap v;", "  set s^.other = s^.other +wrap v;"]), first := [1] },
  { name := "two constants",
    source := histogram ["    set h[k] = 7_u64;", "    set h[k] = 8_u64;"] },
  { name := "a constant and a row", source := histogram [addOne, "    set h[k] = 7_u64;"] },
  { name := "one element by one row and any by another",
    source := histogram ["    set h[0_u64] = h[0_u64] +wrap 1_u64;", "    set h[k] = h[k] *wrap 3_u64;"] },
  { name := "one element written plainly",
    source := mainOf (array "h" 4 :: times 4 ["    set h[1_u64] = i;"]), first := [1] },
  { name := "a subscript that holds an element's old value",
    source := histogram ["    let t = h[k];", "    if t < 4_u64 {", "      set h[t] = h[t] +wrap 1_u64;", "    }"] }]

/-! ## The sites -/

/-- If the call takes a container, the part it accumulates is the part
below the argument. A field of a struct is not the whole struct. -/
def callsPlaced (s : SourceSite) (src : Source) : Bool :=
  let cs := s.cells DerivedSites.params src
  (s.members DerivedSites.params src).any fun ms => ms.all fun (m, _) => m.accesses.all fun u =>
    match u.use with
    | .callWrite i _ _ => (cs[i]?).any fun c => u.place.any fun q => c.shape.covers q.shape
    | _ => true

/-- What is wrong with the site of an accepted program. -/
def Accepted.problem (a : Accepted) : Option String :=
  let s : SourceSite := { fn := a.fn, first := a.first, form := .loop }
  if !sitePermitted DerivedSites.params a.source s then
    let d := SiteTypes.read a.source
    let why := match a.source.fn? a.fn with
      | none => "missing function"
      | some f =>
        let m := SoloMember.iteration a.first
        let c := MemberCtx.of DerivedSites.params a.source f [] m
        let gaps := m.unproved c.prm c.src f (soloCode c.prm c.src f [m])
        let types := c.tys.map fun (x : String × MT) => (x.1, x.2.text)
        s!"ready {d.ready f.name}, proved {c.proved}, gaps {gaps}, types {reprStr types}"
    some s!"{a.name}: no site, {why}"
  else
    let got := (s.cells DerivedSites.params a.source).map fun c => (told c, c.how.key)
    if got != a.cells then some s!"{a.name}: {got}"
    else if !callsPlaced s a.source then some s!"{a.name}: call does not name a part of its cell"
    else none

def Refused.problem (r : Refused) : Option String :=
  let s : SourceSite := { fn := r.fn, first := r.first, form := .loop }
  if sitePermitted DerivedSites.params r.source s then some s!"{r.name}: a site"
  else
    match s.members DerivedSites.params r.source with
    | some [(m, true)] =>
      let j := siteJudges DerivedSites.params r.source [] []
      if r.checkResolvedWrite && !(m.accesses.any fun a => a.use.writes && a.place.isSome) then
        some s!"{r.name}: no resolved write through the copied reference"
      else if m.barred j then some s!"{r.name}: the member is barred before comparing accesses"
      else none
    | _ => some s!"{r.name}: the member or the proof of its obligations is missing"

/-- The first entry to the inner loop also loses the identity of the
element when met with the back edge. Check the back edge on its own:
even if t held h[j], it no longer holds the element at the next j. -/
def binderChanged : Bool :=
  (nextSubscript.fn? "main").any fun f =>
    let c := MemberCtx.of DerivedSites.params nextSubscript f [] (.iteration [1])
    let t := binderName "t" [1, 0, 0]
    let j := binderName "j" [1, 0, 1, 0]
    let before : HeldState := [(t, .old [.value j []])]
    (c.after 0 false [1, 0, 1] before).held t == .varied

/-- Isolate the check of two cell roots. The control deliberately omits
both writes from the interface. It is not an accepted source. The reader
must not list the pair on the strength of distinct parameter names. -/
def pairOfTargets (row : String) (apart : Bool) : Bool :=
  let src := pour row (times 4 ["    set a^[0_u64] = a^[0_u64] +wrap i;",
    "    set b^[0_u64] = b^[0_u64] +wrap i;"])
  let site : SourceSite := { fn := "pour", first := [0], form := .loop }
  let cells := site.cells DerivedSites.params src
  let names := cells.map told
  sitePermitted DerivedSites.params src site == apart &&
    (if apart then names.length == 2 && names.contains "a^[0]" && names.contains "b^[0]" else names.isEmpty)

#eval show IO Unit from do
  unless pairOfTargets "writes(a), writes(b)" true do throw <| IO.userError "two cells separated by the row"
  unless pairOfTargets "reads(a), reads(b)" false do throw <| IO.userError "two cells without a separating write"

/-! ## Launches and executions -/

/-- Show the path that selects an element in storage. Every subscript goes
through the slots of one array, including the two in a matrix. -/
def elementText : List (Option Nat) → String
  | [] => ""
  | some 3 :: none :: rest => "[*]" ++ elementText rest
  | some 3 :: some i :: rest => s!"[{i}]" ++ elementText rest
  | some i :: rest => s!".{i}" ++ elementText rest
  | _ => "missing slot projection"

/-- Each source here reduces below the watched binding, including those
that take that binding by reference. Inspect the actual launch, before the
machine gives members copies. Check the operation on two distinct operands. -/
def Accepted.listed (a : Accepted) (act : ActId) (cs : List Cell) : Bool :=
  let (x, pos, _) := a.watch
  let base := Place.binding (if a.fn == "build" then act else ([], 0)) (binderName x pos)
  let name := if a.fn == "total" then "p^" else if a.fn == "count" then x ++ "^" else binderName x pos
  cs.length == a.cells.length && (cs.zip a.cells).all fun (c, place, how) =>
    let path := match c.elements with
      | none => String.join (c.cell.path.map fun i => s!".{i}")
      | some e => if c.cell.path.isEmpty && e.steps.contains (some Layout.slots) then elementText e.steps else "wrong base"
    c.cell.root == base.root && name ++ path == place &&
      match c.family with
      | .mark v => how == "7 u64" && v == u64V 7
      | .op v op =>
        (how == "+wrap u64" && v == u64V 0 && op (u64V 2) (u64V 3) == u64V 5) ||
        (how == "*wrap u64" && v == u64V 1 && op (u64V 2) (u64V 3) == u64V 6)

/-- Follow a schedule up to this loop itself. -/
def Accepted.launched (a : Accepted) (c : SiteCode) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m =>
    if m.strands.any fun st => st.frames.head?.any fun f =>
        f.point.fn == a.fn && f.point.pos == a.first &&
          match c.rowAt f.point f.act with
          | .finish (.overlap ms cs _) => ms.length == 4 && a.listed f.act cs
          | _ => false then true
    else (nextMachines c MemberProbe.taking.unordered m).head?.any (a.launched c n)

/-- Select the loop from the derived sites. Taking a site in the input
setup alone would satisfy the probe's check that a site was taken. -/
def loopCode (src : Source) (fn : String) (first : SPos) : SiteCode :=
  let base := MemberProbe.codeOf src
  ⟨base, (src.fn? fn).toList.flatMap fun f => (loopSite base.params src f [] [] first).toList⟩

def Accepted.runs (a : Accepted) : List String :=
  let sites := (loopCode a.source a.fn a.first).sites
  let p : MemberProbe.Program := { name := a.name, source := a.source, watch := [a.watch], sites := some sites }
  let c := p.code
  if !a.launched c MemberProbe.fuel (Machine.start c) then [s!"{a.name}: missing or wrong launch"]
  else MemberProbe.wrong p

/-! ## The same programs with a specified list of cells -/

/-- Only the loop is made a site. The choice of cells is independent of
the reader under test. -/
def forceBins (src : Source) (first : Nat) (path : Path) (elements : Option Elements) : Forced :=
  { code := ⟨MemberProbe.codeOf src, [{ fn := "main", first := [first], form := .loop }]⟩,
    cells := (byRow "+wrap").family?.toList.map fun family =>
      { cell := (Place.binding ([], 0) (binderName "h" [0])).below path, family, elements } }

/-- An extra read of bin zero into an output array. With the wide family
it sees the copy's identity. In the second program the read is disjoint
from all actual writes, and bin zero initially holds five. -/
def seesCopy (apart : Bool) : Bool :=
  let body := if apart then
    ["    if k < 3_u64 {", "      let j = k + 1_u64;", "      set h[j] = h[j] +wrap 1_u64;",
     "      set a[i] = h[0_u64];", "    }"]
    else ["    set a[i] = h[0_u64];", addOne]
  let init := if apart then ["  set h[0_u64] = 5_u64;"] else []
  let src := mainOf (subscripts ++ [array "a" 4] ++ init ++ guarded body)
  let c := forceBins src (6 + init.length) [] (some { steps := [some Layout.slots, none] })
  let seen := fun env vs => (ends c env [Place.binding ([], 0) (binderName "a" [5])]).all fun e =>
    e.any fun (got, m) => m.ended.isSome && got == [some (MemberProbe.cells vs)]
  seen {} (if apart then [5, 5, 5, 5] else [0, 1, 1, 1]) && seen MemberProbe.taking [0, 0, 0, 0]

/-- No pair reaches the write, so the derived site needs no cell. Supply
the shape to the ordinary launch conversion to exercise the sparse join. -/
def skipsAbsent : Bool :=
  let watch := [bins [0, 0, 0, 0]]
  let how := byRow "+wrap"
  let shape : CellShape := { root := .binding (binderName "h" [0]), steps := [.at 9], ty := some (.int 64 false) }
  let cells := how.family?.toList.map fun family =>
    (SiteCell.mk shape how family).launched { fn := "main", pos := [5] } ([], 0)
  let c : Forced := { code := loopCode absent "main" [5], cells }
  match MemberProbe.reference { name := "unused bin", source := absent, watch } with
  | none => false
  | some (expected, ref) =>
    cells.length == 1 && ref.ended.isSome && [(({} : Env), false), (MemberProbe.taking, true)].all fun (env, takes) =>
      (ends c env (MemberProbe.placesOf watch)).all fun e => e.any fun (got, m) =>
        got == expected && endsAlike (some ref) m && !racesE m.trace.toList &&
          (!takes || !m.members.isEmpty) && m.members.all (·.2.taken == takes)

/-- If a fixed subscript were a single place, the join would try to
read the ninth slot even though no member reached the write. -/
def joinsAbsent : Bool :=
  let c := forceBins absent 5 (Layout.slotPath 9) none
  (ends c {} []).all (fun e => e.any (·.2.ended.isSome)) &&
    (ends c MemberProbe.taking []).all fun e => e.any fun (_, m) =>
      match stepStrand c MemberProbe.taking.unordered m [] with
      | .stop (.stuck why) => why == "a reduced cell that holds no value"
      | _ => false

#eval show IO Unit from do
  unless seesCopy false do throw <| IO.userError "an extra read sees the member's copy"
  unless seesCopy true do throw <| IO.userError "a disjoint read sees the member's copy"
  unless skipsAbsent do throw <| IO.userError "the join must skip an untouched literal subscript"
  unless joinsAbsent do throw <| IO.userError "the join of a nonexistent single cell must stop"

#eval show IO Unit from do
  let problems := accepted.filterMap Accepted.problem ++ refused.filterMap Refused.problem ++
    accepted.flatMap Accepted.runs ++
    (if binderChanged then [] else ["a temporary kept across a change of the loop binder"])
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end AccumulatedPlaces
