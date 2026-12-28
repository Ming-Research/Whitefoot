import Fixtures.SiteCertificates
import Fixtures.DerivedSites

/-! # Corner cases of accesses through outer references

The reference is `spec/kernel-spec.md`: [REF-1] and [REF-4] say which place
a reference names, [STATE-3] which values are one without a proof, [OWN-7] when
two places overlap, [PAR-1], [PAR-2] and [PAR-3] what that permits.

Each program has one question, whether two adjacent statements are in one run or
whether a loop is a site. The programs come in pairs that differ where the
answer rests on it, so a refusal is not one for another reason. -/

namespace OuterReferencesTesting

open Kernel DerivedSites
open SiteCertificates (fill)

/-- An array of six, then the lines `body`, which start at position 1. -/
def sixth (body : List String) : Source := mainOf (array "a" 6 :: body)

/-- The lines `body`, which start at position 4, over an array of six and two
offsets of it, `lo` at most one and `hi` from four to six. -/
def inside (body : List String) : Source :=
  programOf (["fn part(lo: u64, hi: u64) -> result: unit pure {", array "a" 6] ++
    (["6_u64 < hi", "1_u64 < lo", "hi < 4_u64"].flatMap fun c => [s!"  if {c} \{", "    return unit;", "  }"]) ++
    body ++ ["  return unit;", "}"])

def atMost (x : String) (n : Nat) : List String := [s!"  if {n}_u64 < {x} \{", "    return unit;", "  }"]

/-- A function `pour` over the parameters `params`, with the effects `row`. -/
def pouring (params row : String) (body : List String) : Source :=
  programOf ([s!"fn pour({params}) -> result: unit {row} \{"] ++ body ++ ["  return unit;", "}"])

/-- The function `put` writes its referent, and `pad` its run. -/
def helpers : List String :=
  ["fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}",
    "fn pad(s: &[u64]) -> result: unit writes(s) {", "  return unit;", "}"]

/-- `helpers`, then a `main` with an array of six and the lines `body`. -/
def helped (body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;"] ++ helpers ++
    ["fn main() -> status: std::process::ExitStatus pure {", array "a" 6] ++ body ++
    ["  return exit_status(code: 0_u8);", "}"])

/-- What is asked of a program: whether the statement at a position is in one
run with the next, or whether the loop there is a site. -/
inductive Asked where
  | pair (p : SPos)
  | loop (p : SPos)
  deriving Repr

def Asked.given (src : Source) : Asked → Bool
  | .pair p => (sitesOf secondCaseParams src).any fun s =>
      s.form == .run && s.first.dropLast == p.dropLast && s.first.getLastD 0 ≤ p.getLastD 0 &&
        p.getLastD 0 + 1 < s.first.getLastD 0 + s.count
  | .loop p => (sitesOf secondCaseParams src).any fun s => s.form == .loop && s.first == p

/-- `part` with the starts `x` and `y`, each at most 4, of two runs up to 6. -/
def starts (first : List String) (i j : Nat) : Source :=
  inside (first ++ atMost "x" 4 ++ atMost "y" 4 ++ ["  let r = &a[x..6_u64];", "  let q = &a[y..6_u64];",
    s!"  set r^[{i}_u64] = 1_u64;", s!"  set q^[{j}_u64] = 2_u64;"])

/-- Below `r`, formed at `k`, and `q`, formed at `x` in a loop that moves `k`. -/
def moving (x : String) : Source :=
  inside ["  let k = lo;", "  let r = &a[k..hi];", "  loop {", "    if 3_u64 <= k {", "      break;", "    }",
    s!"    let q = &a[{x}..hi];", "    set r^[1_u64] = 1_u64;", "    set q^[0_u64] = 2_u64;",
    "    set k = k +wrap 1_u64;", "  }"]

/-- Two statements below parts `p` and `q` of the runs `x` and `y` of `a`. -/
def partsOf (x y u w : String) (i j : Nat) : Source :=
  sixth [s!"  let x = &a[{x}];", s!"  let y = &a[{y}];", s!"  let p = &x^[{u}];", s!"  let q = &y^[{w}];",
    s!"  set p^[{i}_u64] = 1_u64;", s!"  set q^[{j}_u64] = 2_u64;"]

/-- The third element of `a` through its run from 2, beside an element `x`. -/
def besideElement (x : String) : Source :=
  sixth ["  let r = &a[2_u64..6_u64];", "  let e = &r^[1_u64];", "  set e^ = 1_u64;", s!"  set {x} = 2_u64;"]

/-- Rows of two elements, `width` of which each iteration names. -/
def rowsOf (width : Nat) : Source :=
  sixth ["  for (i in 0_u64..2_u64) {", "    let o = i * 2_u64;", s!"    let e = o + {width}_u64;", "    let w = &a[o..e];",
    "    for (j in 0_u64..2_u64) {", "      set w^[j] = i;", "    }", "  }"]

def grid (body : List String) : Source :=
  programOf (["fn pour(m: &Array<Array<u64, 3>, 2>, k: u64) -> result: unit writes(m) contract {",
    "  requires k < 2_u64;", "} {"] ++ body ++ ["  return unit;", "}"])

/-- Two iterations write the elements 0 and 1 of a run of four at least, which
each forms again, and read the one at `k`, given by the line `offset`, of the
run formed before the loop. -/
def formedAgain (offset : String) : Source :=
  inside (["  let m = lo + 1_u64;", "  let r = &a[m..6_u64];"] ++ times 2 ["    let n = lo + 1_u64;",
    "    let q = &a[n..6_u64];", offset, "    let v = r^[k];", "    set q^[i] = v;"])

/-- Only a continuing path can change the next iteration's target [REF-1].
On the exit path the assignment still reaches the statements after the loop. -/
def onEdge (edge : String) : Source :=
  sixth ["  let r = &a[0_u64];", "  for (j in 0_u64..2_u64) {",
    "    set r^ = 1_u64;", "    set a[1_u64] = 2_u64;", "    if j == 0_u64 {",
    "      set r = &a[1_u64];", s!"      {edge};", "    }", "  }",
    "  set r^ = 3_u64;", "  set a[1_u64] = 4_u64;"]

/-- A single variant makes one arm exhaustive [ERR-2]. An integer match
would need at least one value arm in addition to its else arm [GRAM-14]. -/
def oneVariant (body : List String) : Source :=
  programOf (["enum Choice {", "  Only();", "}", "fn paint(tag: Choice) -> result: unit pure {",
    array "a" 2, "  let r = &a[0_u64];"] ++ body ++ ["  return unit;", "}"])

def singleArm (edge : String) : Source :=
  oneVariant ["  for (j in 0_u64..2_u64) {", "    set r^ = 1_u64;", "    set a[1_u64] = 2_u64;",
    "    set r = &a[1_u64];", "    match tag {", "      Only() => {", s!"        {edge};", "      }",
    "    }", "  }"]

/-- The delivery is the only way past the initializer. Use distinct roots
to test permission independently of subscript obligations after a value
match (#2208). -/
def singleDelivery (other : String) : Source :=
  oneVariant ["  let b = 0_u64;", "  let q = &a[0_u64];", "  let x = match tag {", "    Only() => {",
    "      set r = &b;", "      give 0_u64;", "    }", "  }", "  set r^ = 1_u64;", s!"  set {other} = 2_u64;"]

/-- Check the selected element directly when the old and new targets
are in the same array. No path past the match retains the old offset. -/
def deliveredElement : Bool := Id.run do
  let src := oneVariant ["  let x = match tag {", "    Only() => {", "      set r = &a[1_u64];",
    "      give 0_u64;", "    }", "  }", "  set r^ = 1_u64;", "  set a[0_u64] = 2_u64;"]
  let some f := src.fn? "paint" | return false
  let w := RefFlow.of (FnReads.of secondCaseParams src f)
  let [some target] := w.targets [3] (binderName "r" [1]) | return false
  return target.place.root == .binding (binderName "a" [0]) && target.offsets == [.lit 1]

#guard deliveredElement

/-- Each arm on its own writes distinct elements. With a swap, only comparing
one arm's target of x with the other arm's target of y finds an overlap. -/
def twoChoices (i j : Nat) : Source :=
  pouring "c: u64" "pure" [array "a" 4, "  let x = &a[0_u64];", "  let y = &a[1_u64];",
    "  if c == 0_u64 {", s!"    set x = &a[{i}_u64];", s!"    set y = &a[{j}_u64];", "  }",
    "  set x^ = 1_u64;", "  set y^ = 2_u64;"]

/-- At the write of x^, x may name either element 0 or element 2. Neither
alternative may be dropped to justify a reduction or an independent operand.
Element 1 stays independent. Also check an unresolved alternative explicitly. -/
def elementAlternatives : Bool := Id.run do
  let src := twoChoices 2 3
  let some f := src.fn? "pour" | return false
  let c := MemberCtx.of params src f [] (.statement [] [])
  let some stmt := c.stmt? [4] | return false
  let some t := stmt.kids.find? (·.prod == "place") | return false
  let places := c.placesAt [4] t
  let [some q, some _] := places | return false
  let test := fun (i : Nat) =>
    { c with cells := [{ root := .binding (binderName "a" [0]), steps := [.at i] }] }
  return (c.placeAt [4] t).isNone && !(test 0).independent 0 [] places &&
    !(test 2).independent 0 [] places && (test 1).independent 0 [] places &&
    !(test 1).independent 0 [] [some q, none] && !(test 1).independent 0 [] [] &&
    (MemberCtx.uniquePlace [some q, none]).isNone

#guard elementAlternatives

def questions : List (String × Source × Asked × Bool) := [
  ("a row of an array of arrays", grid ("  let r = &m^[k];" :: times 3 ["    set r^[i] = i;"]), .loop [1], true),
  ("two columns of rows not known apart",
    grid ["  let r = &m^[0_u64];", "  let q = &m^[k];", "  set r^[1_u64] = 1_u64;", "  set q^[2_u64] = 2_u64;"], .pair [2], true),
  ("the row by the parameter's name", grid (times 3 ["    set m^[k][i] = i;"]), .loop [0], true),
  ("the only match arm breaks", singleArm "break", .pair [2, 0, 0], true),
  ("the only match arm continues", singleArm "continue", .pair [2, 0, 0], false),
  ("the only delivery replaces the old target", singleDelivery "q^", .pair [5], true),
  ("the only delivery reaches the new target", singleDelivery "b", .pair [5], false),
  ("a rebinding on break never reaches the header", onEdge "break", .pair [2, 0, 0], true),
  ("a rebinding on continue reaches the next iteration", onEdge "continue", .pair [2, 0, 0], false),
  ("a rebinding on break reaches the loop exit", onEdge "break", .pair [3], false),
  ("two disjoint sets of targets", twoChoices 2 3, .pair [4], true),
  ("two sets overlapping only across arms", twoChoices 1 0, .pair [4], false),
  -- [STATE-3]: which starts are one value.
  ("products in the two orders", starts ["  let x = lo * hi;", "  let y = hi * lo;"] 0 1, .pair [10], true),
  ("the same, one element", starts ["  let x = lo * hi;", "  let y = hi * lo;"] 0 0, .pair [10], false),
  ("two remainders of the same operands in one order",
    starts ["  let u = 3_u64;", "  let w = 2_u64;", "  let x = u % w;", "  let y = u % w;"] 1 0, .pair [12], true),
  ("the same in the other order, one element",
    starts ["  let u = 3_u64;", "  let w = 2_u64;", "  let x = u % w;", "  let y = w % u;"] 1 0, .pair [12], false),
  ("one element of an array read twice",
    starts [array "b" 3, "  let x = b[0_u64];", "  let y = b[0_u64];"] 0 1, .pair [11], true),
  ("the same with a write between, one element",
    starts [array "b" 3, "  let x = b[0_u64];", "  set b[0_u64] = 1_u64;", "  let y = b[0_u64];"] 1 0, .pair [12], false),
  ("starts one row gives of two operands, one element",
    starts ["  let x = lo + 1_u64;", "  let y = lo + 2_u64;"] 1 0, .pair [10], false),
  ("a run formed before the loop and again in each iteration", formedAgain "    let k = i;", .loop [6], true),
  ("the same, the element after the binder's read", formedAgain "    let k = i + 1_u64;", .loop [6], false),
  ("the same, an element after every one written read", formedAgain "    let k = i + 2_u64;", .loop [6], true),
  -- [REF-1]: an offset keeps the value of the formation, past a loop's header too.
  ("two elements of a run formed before a loop and in it", moving "lo", .pair [6, 0, 2], true),
  ("the same from the binding the loop moves", moving "k", .pair [6, 0, 2], false),
  -- [OWN-7]: below two ranges only past an identical pair, at every level.
  ("two elements of one part of one run", partsOf "0_u64..4_u64" "0_u64..4_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
    .pair [5], true),
  ("the same with both levels starting at one",
    partsOf "1_u64..5_u64" "1_u64..5_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0, .pair [5], true),
  ("one element through equal parts of two runs", partsOf "0_u64..4_u64" "1_u64..5_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
    .pair [5], false),
  ("two parts of one run that are apart", partsOf "1_u64..5_u64" "1_u64..5_u64" "0_u64..2_u64" "2_u64..4_u64" 1 0,
    .pair [5], true),
  ("parts apart by their ends, of two runs that are not", partsOf "2_u64..6_u64" "0_u64..6_u64" "0_u64..2_u64" "2_u64..4_u64" 0 0,
    .pair [5], false),
  ("an element of a part beside a run with its ends",
    sixth ["  let x = &a[1_u64..5_u64];", "  let p = &x^[1_u64..3_u64];", "  let q = &a[1_u64..3_u64];",
      "  set p^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], .pair [4], false),
  ("a part each iteration forms of an outer run",
    inside ("  let r = &a[lo..hi];" :: times 2 ["    let q = &r^[1_u64..3_u64];", "    set q^[i] = i;"]), .loop [5], true),
  ("one element of it",
    inside ("  let r = &a[lo..hi];" :: times 2 ["    let q = &r^[1_u64..3_u64];", "    set q^[0_u64] = i;"]), .loop [5], false),
  ("an element of a run beside another of the run", besideElement "r^[2_u64]", .pair [3], true),
  ("the same element of the run", besideElement "r^[1_u64]", .pair [3], false),
  ("the same element by the array", besideElement "a[3_u64]", .pair [3], false),
  ("an element before the run", besideElement "a[1_u64]", .pair [3], true),
  ("an element before a run each iteration writes",
    sixth ("  let r = &a[1_u64..6_u64];" :: times 3 ["    let v = a[0_u64];", "    set r^[i] = v;"]), .loop [2], true),
  ("the element before the one written, in the run",
    sixth ("  let r = &a[1_u64..6_u64];" :: times 3 ["    let v = a[i];", "    set r^[i] = v;"]), .loop [2], false),
  -- Offsets that a loop around the site gives.
  ("an inner loop through a run its outer iteration forms",
    sixth ["  for (i in 0_u64..2_u64) {", "    let r = &a[i..6_u64];", "    for (j in 0_u64..2_u64) {", "      set r^[j] = i;",
      "    }", "  }"], .loop [1, 0, 1], true),
  ("the outer loop, whose runs share an element",
    sixth ["  for (i in 0_u64..2_u64) {", "    let r = &a[i..6_u64];", "    for (j in 0_u64..2_u64) {", "      set r^[j] = i;",
      "    }", "  }"], .loop [1], false),
  ("the loop over one row", rowsOf 2, .loop [1, 0, 3], true),
  ("the loop over rows that share an element", rowsOf 3, .loop [1], false),
  -- Conflicting accesses to arrays of arrays.
  ("one element of the row", grid ("  let r = &m^[k];" :: times 3 ["    set r^[0_u64] = i;"]), .loop [1], false),
  ("one column of them",
    grid ["  let r = &m^[0_u64];", "  let q = &m^[k];", "  set r^[1_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], .pair [2], false),
  -- Whole referents, copies and calls.
  ("two bindings through two references",
    mainOf (words ++ ["  let r = &x;", "  let q = &y;", "  set r^ = 1_u64;", "  set q^ = 2_u64;"]), .pair [4], true),
  ("one binding through both",
    mainOf (words ++ ["  let r = &x;", "  let q = &x;", "  set r^ = 1_u64;", "  set q^ = 2_u64;"]), .pair [4], false),
  ("a copy made before its source is rebound",
    mainOf [array "a" 3, array "b" 3, "  let r = &a;", "  let q = r;", "  set r = &b;", "  set q^[0_u64] = 1_u64;",
      "  set a[0_u64] = 2_u64;"], .pair [5], false),
  ("a reference that a conditional gives",
    mainOf [array "a" 3, array "b" 3, "  let x = 0_u64;", "  let r = if x == 1_u64 {", "    give &a;", "  } else {",
      "    give &b;", "  }", "  set r^[0_u64] = 1_u64;", "  set b[0_u64] = 2_u64;"], .pair [4], false),
  ("two calls, each given a reference to an element",
    helped ["  let e = &a[0_u64];", "  let g = &a[1_u64];", "  put(s: e, v: 1_u64);", "  put(s: g, v: 2_u64);"], .pair [3], true),
  ("the same for one element",
    helped ["  let e = &a[1_u64];", "  let g = &a[1_u64];", "  put(s: e, v: 1_u64);", "  put(s: g, v: 2_u64);"], .pair [3], false),
  -- Calls given a run, which `withoutTypes` refuses even where they are apart.
  ("two calls, each given a run, of runs that share an element",
    helped ["  let r = &a[0_u64..3_u64];", "  let q = &a[2_u64..4_u64];", "  pad(s: r);", "  pad(s: q);"], .pair [3], false),
  -- [OWN-7]: the referent of each reference parameter is a root of its own.
  ("an element of one parameter beside one of another",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "writes(a), writes(b)"
      ["  let e = &a^[0_u64];", "  set e^ = 1_u64;", "  set b^[0_u64] = 2_u64;"], .pair [1], true),
  ("the same through a run of the one",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "writes(a), writes(b)"
      ["  let r = &a^[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set b^[0_u64] = 2_u64;"], .pair [1], true),
  ("a loop that copies a run of one parameter to another",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "reads(b), writes(a)"
      ("  let r = &b^[0_u64..3_u64];" :: times 3 ["    let v = r^[i];", "    set a^[i] = v;"]), .loop [1], true),
  ("a loop that copies a run of a local to a parameter",
    pouring "a: &Array<u64, 3>" "writes(a)"
      ([array "b" 3, "  let r = &b[0_u64..3_u64];"] ++ times 3 ["    let v = r^[i];", "    set a^[i] = v;"]), .loop [2], true),
  -- What the row does not keep apart, or what is below one parameter.
  ("the copy of a run to one element of another parameter",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "reads(b), writes(a)"
      ("  let r = &b^[0_u64..3_u64];" :: times 3 ["    let v = r^[i];", "    set a^[0_u64] = v;"]), .loop [1], false),
  ("the copy of a run to other elements of its own parameter",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "writes(a), reads(b)"
      ("  let r = &a^[1_u64..3_u64];" :: times 2 ["    let v = r^[i];", "    set a^[i] = v;"]), .loop [1], false),
  ("two runs of two parameters",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "writes(a), writes(b)"
      ["  let r = &a^[0_u64..2_u64];", "  let q = &b^[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"],
    .pair [2], true),
  ("the same where the row names one of the two only, so no caller kept them apart [EFF-5]",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "writes(a)"
      ["  let r = &a^[0_u64..2_u64];", "  let q = &b^[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"],
    .pair [2], false),
  ("the same where the row reads both only",
    pouring "a: &Array<u64, 3>, b: &Array<u64, 3>" "reads(a), reads(b)"
      ["  let r = &a^[0_u64..2_u64];", "  let q = &b^[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"],
    .pair [2], false)]

/-- A loop over the elements of a run up to its length. -/
def lengthOfRun : Source :=
  inside ["  let r = &a[lo..hi];", "  let n = r^.len;", "  for (i in 0_u64..n) {", "    set r^[i] = i;", "  }"]

/-- The second case has no measure projection. The array reader must
resolve the very same loop using the copied length. -/
def lengthOfArray : Source :=
  sixth ["  let n = a.len;", "  for (i in 0_u64..n) {", "    set a[i] = i;", "  }"]

#guard (derived lengthOfArray).contains ([2], 1, .loop)

/-- Programs whose statements or loop [PAR-1] and [PAR-2] permit to overlap, and
which have no site because the types this model reads of a source are part
L3's to complete (#762): it lacks the type of the captured
run length, and takes a call with a run among its parameters to reach a
one-word cell [TYPE-12]. -/
def withoutTypes : List (String × Source × Asked) := [
  ("two calls, each given a run",
    helped ["  let r = &a[0_u64..2_u64];", "  let q = &a[2_u64..4_u64];", "  pad(s: r);", "  pad(s: q);"], .pair [3]),
  ("a loop up to the run's length",
    lengthOfRun, .loop [6]),
  ("a loop up to the array's length", lengthOfArray, .loop [2])]

-- The site reader supplies the nested array type missing from secondCaseParamTys.
-- Still missing are the type of the binding `n` and the fact that
-- a call of `pad` reaches no such cell, as it reads of one of `put`.
#guard (secondCaseParamTys (grid []) "pour").map (·.1) == ["k"]
#guard ((lengthOfRun.fn? "part").map fun f =>
  (secondCaseBindings lengthOfRun f).any fun x => x.1.startsWith "n@") == some false
#guard boundaryNodesOf (helped []) "put" == [] && boundaryNodesOf (helped []) "pad" != []

/-- The verdict on the one certificate of a program. -/
def verdictOf (src : Source) : Option CertificateVerdict :=
  match certifiedOf src with
  | [l] => some (l.verdict secondCaseParams src)
  | _ => none

/-- A slice of a slice of a run [REF-4]. Equal lower endpoints at two
different depths still give identical steps at each depth [OWN-7]. -/
def resliced (lo : Nat) (index : String) : Source :=
  programOf ["fn paint(r: &Run<u64>) -> result: unit writes(r) contract {",
    "  requires 4_u64 <= r^.len;", "} {", "  let t = &r^[0_u64..4_u64];",
    s!"  set t = &t^[{lo}_u64..3_u64];", "  for (", "    i in 0_u64..2_u64,",
    "    apart(p, q) {", "    }", "  ) {", s!"    set t^[{index}] = i;", "  }", "  return unit;", "}"]

/-- The copy keeps both alternatives [REF-1]. The certificate must separate
the two different ranges too, even though the branch precedes the loop. -/
def joinedCopy (lo : Nat) : Source :=
  programOf ["fn paint(c: u64) -> result: unit pure {", array "a" 4,
    "  let r = &a[0_u64..2_u64];", "  if c == 0_u64 {", s!"    set r = &a[{lo}_u64..4_u64];", "  }",
    "  if 2_u64 <= r^.len {", "    for (", "      i in 0_u64..2_u64,", "      apart(p, q) {",
    "      }", "    ) {", "      let t = r;", "      set t^[i] = i;", "    }", "  }", "  return unit;", "}"]

def local_ : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);"]

/-- Loops whose certificate [PAR-3] holds, by what stands before the loop and by
its body: a rejection is a verdict the draft does not give, and no verdict is a
limit of the reading. `b` is a second parameter. -/
def holding : List (String × List String × List String) := [
  ("one constant written to one element of a run [PAR-4]", local_ ++ ["  let r = &c[0_u64..64_u64];"],
    ["set r^[0_u64] = 7_u64;"]),
  ("a sum kept through a reference [PAR-4]", ["  let s = 0_u64;", "  let t = &s;"],
    ["let v = t^;", "let w = v +wrap i;", "set t^ = w;"]),
  ("one element of a run that one iteration forms", local_,
    ["if i == 1_u64 {", "  let q = &c[0_u64..64_u64];", "  set q^[0_u64] = i;", "}"]),
  ("an element at an offset the run's length gives", local_,
    ["if i < 63_u64 {", "  let q = &c[i..64_u64];", "  let n = q^.len;", "  let k = n - 1_u64;", "  set c[k] = i;", "}"]),
  ("a start each iteration reads from one element", local_,
    ["let m = b^[0_u64];", "if m < 3_u64 {", "  let q = &c[m..64_u64];", "  if i < 60_u64 {", "    set q^[i] = i;", "  }", "}"]),
  ("a start to which both branches give one value [STATE-3]", local_,
    ["let k = 0_u64;", "if i < 10_u64 {", "  set k = 1_u64;", "} else {", "  set k = 1_u64;", "}", "let q = &c[k..64_u64];",
      "if i < 60_u64 {", "  set q^[i] = i;", "}"])]

/-- A certificate over a copy from a run of one parameter to another: it holds. -/
def copying : Source :=
  fill [] ["if i < 64_u64 {", "  let v = r^[i];", "  set a^[i] = v;", "}"] (first := ["  let r = &b^[0_u64..64_u64];"])
    (second := true)

/-- Loops of which two iterations may touch one element, one writing it. -/
def failing : List (String × List String × List String) := [
  ("a start to which each branch gives another value", local_,
    ["let k = 0_u64;", "if i < 10_u64 {", "  set k = 2_u64;", "} else {", "  set k = 1_u64;", "}", "let q = &c[k..64_u64];",
      "if i < 60_u64 {", "  set q^[i] = i;", "}"]),
  ("one element of runs from half the binder", local_,
    ["if i < 64_u64 {", "  let m = i / 2_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]),
  ("an element of a run beside the next by the array", local_ ++ ["  let r = &c[0_u64..64_u64];"],
    ["if i < 63_u64 {", "  let k = i + 1_u64;", "  let v = c[k];", "  set r^[i] = v;", "}"]),
  ("one element through the reference and by the binder", local_ ++ ["  let r = &c;"],
    ["if i < 64_u64 {", "  set r^[0_u64] = i;", "  set c[i] = i;", "}"])]

#eval show IO Unit from do
  let shown := fun (v : Option CertificateVerdict) => match v with
    | none => "no certificate read" | some .holds => "holds" | some .unread => "unread"
    | some (.rejected r) => s!"rejected, {reprStr r}"
  let judged := fun (first body : List String) => verdictOf (fill [] body (first := first) (second := true))
  let holds := holding.map fun (what, first, body) => (what, judged first body)
  let fails := failing.map fun (what, first, body) => (what, judged first body)
  IO.println ("\n".intercalate ((holds ++ fails).map fun (what, v) => s!"{what}: {shown v}"))
  let problems :=
    ([("distinct starts", resliced 1 "i", [("holds", true)]),
      ("equal starts", resliced 0 "i", [("holds", true)]),
      ("equal starts and one element", resliced 0 "0_u64",
        [("PAR-3: write r[0][4][0][3][0], write r[0][4][0][3][0]", false)]),
      ("copy of disjoint ranges", joinedCopy 2, [("holds", true)])].filterMap fun (what, src, expected) =>
      let got := SiteCertificates.outcome src
      if got == expected then none else some s!"{what}: {got}") ++
    (match SiteCertificates.outcome (joinedCopy 1) with
    | [("PAR-3: write a[0][2][i], write a[1][4][i]", false)]
    | [("PAR-3: write a[1][4][i], write a[0][2][i]", false)] => []
    | got => [s!"copy of overlapping ranges: {got}"]) ++
    (questions.filterMap fun (what, src, asked, expected) =>
      if src.fns.isEmpty then some s!"{what}: does not read"
      else if asked.given src == expected then none
      else some s!"{what}: {reprStr asked} is {!expected}, sites {reprStr ((sitesOf secondCaseParams src).map fun s => (s.first, s.count, s.form))}") ++
    (withoutTypes.filterMap fun (what, src, asked) =>
      if src.fns.isEmpty then some s!"{what}: does not read"
      else if asked.given src then some s!"{what}: is a site now, so it belongs among the questions"
      else none) ++
    (if verdictOf copying == some .holds then [] else
      [s!"a certified copy from a run of one parameter to another: {shown (verdictOf copying)}"]) ++
    (holds.filterMap fun (what, v) => match v with
      | some .holds | some .unread => none
      | _ => some s!"{what}: {shown v}") ++
    (fails.filterMap fun (what, v) => match v with
      | some .unread | some (.rejected _) => none
      | _ => some s!"{what}: {shown v}")
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end OuterReferencesTesting
