import Whitefoot.SiteStates
import Whitefoot.Walk

/-! # What a member of a site may use to prove what it owes

Each line judges the obligations of one member of a program read from its
source, in the state [PAR-1] and [PAR-2] give it (`SoloMember.code`). The
controls lack one fact each, and two find it only where [PAR-1] and [PAR-2]
let no member read it: in an earlier member, or in the loop's own header. -/

namespace SiteStates

open Kernel

def programOf (lines : List String) : Source := readSource (.node "program" (judgedItems (linesBytes lines)))

def mainOf (body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;",
    "fn main() -> status: std::process::ExitStatus pure {"] ++
    body ++ ["  return exit_status(code: 0_u8);", "}"])

/-- What keeps the obligations of a member of `fn` from being proved, judged
inside the members `outer`. -/
def owed (src : Source) (fn : String) (m : SoloMember) (outer : List SoloMember := []) : List String :=
  match src.fn? fn with
  | some f => m.unproved secondCaseParams src f (soloCode secondCaseParams src f (outer ++ [m]))
  | none => ["no function"]

/-- A loop that writes the element after its binder's, of an array of `n`. -/
def computed (n : Nat) (op : String := "+") : Source :=
  mainOf [s!"  let a = array_filled::<u64, {n}>(value: 0_u64);", "  for (i in 0_u64..2_u64) {",
    s!"    let k = i {op} 1_u64;", "    set a[k] = i;", "  }"]

/-- Both the old cell and its replacement use the remainder as an offset.
The separate read of element three needs no fact about that remainder. -/
def indexedUpdate (d : Nat) : Source :=
  mainOf ["  let counts = array_filled::<u64, 4>(value: 5_u64);", "  for (i in 0_u64..8_u64) {",
    s!"    let e = i % {d}_u64;", "    let old = counts[e];", "    let observed = counts[3_u64];",
    "    let next = old +wrap 1_u64;", "    set counts[e] = next;", "  }"]

/-- `ask` returns only where its argument is below three. -/
def asked : Source :=
  programOf ["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {", "  if k < 3_u64 {",
    "    return unit;", "  }", "  loop {", "  }", "}", "fn write(k: u64) -> result: unit pure {",
    "  let a = array_filled::<u64, 3>(value: 0_u64);", "  ask(k: k);", "  set a[k] = 1_u64;", "  return unit;", "}"]

/-- A loop over any count that writes its binder's element of an array of three.
Its iterations stop at the third, so that an iteration begins with `i <= 2`
only because the ones before it completed, which is what a header's invariant
says. -/
def stopping (header body : List String) : Source :=
  programOf (["fn fill(a: &Array<u64, 3>, count: u64) -> result: unit writes(a) {"] ++ header ++ body ++
    ["    if i == 2_u64 {", "      return unit;", "    }", "  }", "  return unit;", "}"])

def ownInvariant : Source :=
  stopping ["  for (", "    i in 0_u64..count,", "    invariant below: i <= 2_u64", "  ) {"] ["    set a^[i] = 1_u64;"]

/-- The same loop with the bound in its body. -/
def boundInBody : Source :=
  stopping ["  for (i in 0_u64..count) {"] ["    if i < 3_u64 {", "      set a^[i] = 1_u64;", "    }"]

/-- A loop that writes the element `k` of a parameter that is a run of three
elements at the least. -/
def ofRun (type k : String) : Source :=
  programOf [s!"fn pour(r: {type}) -> result: unit writes(r) contract \{", "  requires 3_u64 <= r^.len;", "} {",
    "  for (i in 0_u64..3_u64) {", s!"    set r^[{k}] = i;", "  }", "  return unit;", "}"]

/-- A loop that writes the element `k` through a reference to `a`, after the
lines `rebinding`. -/
def rebound (rebinding : List String) (k : String) : Source :=
  mainOf (["  let a = array_filled::<u64, 3>(value: 0_u64);", "  let b = array_filled::<u64, 3>(value: 0_u64);",
    "  let r = &a;"] ++ rebinding ++ ["  for (i in 0_u64..3_u64) {", s!"    set r^[{k}] = i;", "  }"])

def inBranch : List String := ["  let c = a[0_u64];", "  if c == 0_u64 {", "    set r = &b;", "  }"]

/-- An iteration that reads `c` at its inner loop's `j`, which the header
`header` bounds. -/
def inner (header : List String) : Source :=
  mainOf (["  let c = array_filled::<u64, 3>(value: 0_u64);", "  for (i in 0_u64..2_u64) {", "    let j = 0_u64;", "    for ("] ++
    header.map ("      " ++ ·) ++ ["    ) {", "      let v = c[j];", "      set j = q;", "    }", "  }"])

/-- A loop whose iterations stop at the third, with an inner loop whose header
says that they do. Only the iterations before it say so. -/
def innerOfStopping : Source :=
  stopping ["  for (i in 0_u64..count) {"]
    ["    let c = array_filled::<u64, 3>(value: 0_u64);", "    let j = 0_u64;", "    for (", "      q in 0_u64..3_u64,",
      "      invariant low: i <= 2_u64,", "      invariant below: j <= q", "    ) {", "      let v = c[j];",
      "      set j = q;", "    }"]

/-- A statement after a call of `ask`, whose block states `low` and then runs
`use_`. The call alone says that `k` is below three. -/
def stated (use_ : List String) : Source :=
  programOf (["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {", "  if k < 3_u64 {",
    "    return unit;", "  }", "  loop {", "  }", "}", "fn write(k: u64) -> result: unit pure {",
    "  let a = array_filled::<u64, 3>(value: 0_u64);", "  ask(k: k);", "  if k != 1_u64 {", "    let gap = 0_u64;",
    "    invariant low: k <= 2_u64;"] ++ use_ ++ ["  }", "  return unit;", "}"])

/-- An iteration that needs `o + words <= e`, which follows from the product of
`words` and a comparison, and is stated with the steps `steps`. -/
def scaled (steps : List String) : Source :=
  programOf (["fn rows(words: u64, m: u64) -> result: unit pure contract {", "  requires words <= 8_u64;",
    "  requires m <= 8_u64;", "} {", "  for (i in 0_u64..m) {", "    let o = words * i;", "    let e = words * m;",
    "    let gap = 0_u64;", "    invariant fits: o + words <= e" ++ (if steps.isEmpty then ";" else " {")] ++
    steps.map ("      " ++ ·) ++ (if steps.isEmpty then [] else ["    }"]) ++
    ["    let last = o + words;", "    let left = e - last;", "  }", "  return unit;", "}"])

/-- The subtraction needs the local proof. Its second step needs a
product with z even though the first step already gives the target.
A gap after the branch puts the proof after the join. -/
def branchedProduct (other : List String) : Source :=
  programOf (["fn rows(n: u64, x: u64, y: u64, z: u64, b: Bool) -> result: unit pure contract {",
    "  requires n <= 8_u64;", "  requires y <= 8_u64;", "  requires x <= y;", "  requires z <= y;",
    "} {", "  for (i in 0_u64..2_u64) {", "    let p = n * x;", "    let q = n * y;",
    "    if b {", "      let t = n * z;", "    } else {"] ++ other ++
    ["    }", "    let gap = 0_u64;", "    invariant ordered: p <= q {",
     "      use n times (x <= y);", "      use n times (z <= y);", "    }",
     "    let left = q - p;", "  }", "  return unit;", "}"])

/-- The guard proves the domain of n * z only inside its arm. Judge
the invariant itself, separately from the multiplication's own obligation,
so that a rejection of the latter cannot make this control pass. -/
def domainAtProduct (early : Bool) : Nat × Nat :=
  let mul := ["    let t = n * z;"]
  let src := programOf (["fn rows(n: u64, x: u64, y: u64, z: u64) -> result: unit pure contract {",
    "  requires n <= 8_u64;", "  requires y <= 8_u64;", "  requires x <= y;", "} {",
    "  let p = n * x;", "  let q = n * y;"] ++ (if early then mul else []) ++
    ["  if z <= y {"] ++ (if early then [] else mul) ++
    ["    let gap = 0_u64;", "    invariant ordered: p <= q {",
     "      use n times (x <= y);", "      use n times (z <= y);", "    }",
     "  }", "  return unit;", "}"])
  match src.fn? "rows" with
  | none => (0, 0)
  | some f =>
    let code := siteSym secondCaseParams src f
    let owed := code.table.filter fun x => x.2 matches .invariant ..
    (owed.length, (invariantRejections code (siteDerivationFor src code)).length)

#eval show IO Unit from do
  let early := domainAtProduct true
  let late := domainAtProduct false
  unless early == (1, 1) && late == (1, 0) do
    throw <| IO.userError s!"product before and after its domain guard: {early}, {late}"

/-- An iteration whose subscript is an element of `seen`, all of which are below
`limit`. The subscript's own read says that `seen` has a value, which the
requirement speaks of. -/
def selected (limit : Nat) : Source :=
  programOf ["fn pick(seen: &Array<u64, 8>, count: u64) -> result: unit reads(seen) contract {",
    "  requires count <= 8_u64;", s!"  requires forall low(x in 0_u64..8_u64): seen^[x] < {limit}_u64;", "} {",
    "  let c = array_filled::<u64, 3>(value: 0_u64);", "  for (i in 0_u64..count) {", "    let at = seen^[i];",
    "    let v = c[at];", "  }", "  return unit;", "}"]

#eval show IO Unit from do
  let proved : List (String × List String) := [
    ("both arms form the product in opposite orders",
      owed (branchedProduct ["      let u = z * n;"]) "rows" (.iteration [0])),
    ("a computed offset", owed (computed 3) "main" (.iteration [1])),
    ("a wrapping sum within bounds", owed (computed 3 "+wrap") "main" (.iteration [1])),
    ("a remainder at the read and write", owed (indexedUpdate 2) "main" (.iteration [1])),
    ("fill", owed secondCaseSource "fill" (.iteration [0])),
    ("total", owed secondCaseSource "total" (.iteration [1])),
    ("a run that starts at the statement", owed asked "write" (.statement [2] [2])),
    ("a bound in the body", owed boundInBody "fill" (.iteration [0])),
    ("a loop as a member of a run", owed (computed 3) "main" (.statement [1] [1])),
    ("what an inner loop's invariant gives",
      owed (inner ["q in 0_u64..3_u64,", "invariant below: j <= q"]) "main" (.iteration [1])),
    ("the same where the invariant rests on another of the header",
      owed (inner ["q in 0_u64..3_u64,", "invariant low: j <= 2_u64,", "invariant below: j <= q"]) "main" (.iteration [1])),
    ("a local invariant the member does not derive and nothing needs", owed (stated []) "write" (.statement [1] [2])),
    ("what a local invariant's steps give", owed (scaled ["use words times (i + 1_u64 <= m);"]) "rows" (.iteration [0])),
    ("a subscript that a range requirement bounds", owed (selected 3) "pick" (.iteration [1])),
    ("an iteration inside a member", owed (computed 3) "main" (.iteration [1]) [.statement [1] [1]]),
    ("an element of a run", owed (ofRun "&[u64]" "i") "pour" (.iteration [0])),
    ("an element of a run that may cross pages", owed (ofRun "&Run<u64>" "i") "pour" (.iteration [0])),
    ("an element through a rebound reference", owed (rebound ["  set r = &b;"] "i") "main" (.iteration [4])),
    ("one through a reference a branch rebinds", owed (rebound inBranch "i") "main" (.iteration [5]))]
  let refused : List (String × List String) := [
    ("only one arm forms the product",
      owed (branchedProduct ["      let u = z;"]) "rows" (.iteration [0])),
    ("a computed offset past the end", owed (computed 2) "main" (.iteration [1])),
    ("fill without its requirement", owed secondCaseUnboundSource "fill" (.iteration [0])),
    ("an inner invariant that says nothing of the subscript", owed (inner ["q in 0_u64..3_u64,", "invariant some: 0_u64 <= q"]) "main" (.iteration [1])),
    ("a subscript that needs a local invariant the member does not derive",
      owed (stated ["    let v = a[k];"]) "write" (.statement [1] [2])),
    ("the same difference without the invariant's steps", owed (scaled []) "rows" (.iteration [0])),
    ("a range requirement that bounds the subscript too high", owed (selected 4) "pick" (.iteration [1])),
    ("a bound an earlier member establishes", owed asked "write" (.statement [1] [2])),
    ("an element past what the run holds", owed (ofRun "&[u64]" "3_u64") "pour" (.iteration [0])),
    ("an element past the end of either array", owed (rebound inBranch "3_u64") "main" (.iteration [5]))]
  -- What only the loop's own header gives is the subscript's bound: nothing else
  -- of the iteration is left unproved.
  let own := owed ownInvariant "fill" (.iteration [0])
  let named := !own.isEmpty && own.all fun x => x.startsWith "an obligation at [0, 0, 0],"
  -- Of the inner loop's two invariants the member derives the one its subscript
  -- needs, and not the one that the iterations before it say.
  let one := owed innerOfStopping "fill" (.iteration [0])
  let kept := one.length == 1 && one.all fun x => x.startsWith "an invariant of a header at [0, 0, 2],"
  let short := owed (computed 2 "+wrap") "main" (.iteration [1])
  let bad := owed (indexedUpdate 5) "main" (.iteration [1])
  let both := bad.length == 2 && [1, 4].all fun i => bad.any fun x => x.startsWith s!"an obligation at [1, 0, {i}],"
  let problems := (if short == ["an obligation at [1, 0, 1], phase 0"] then []
      else [s!"expected only the wrapping subscript: {short}"]) ++
    (if both then [] else [s!"expected two out-of-bounds subscripts: {bad}"]) ++
    (if kept then [] else [s!"an inner invariant that only the iterations before it give: {one}"]) ++
    (if named then [] else [s!"a bound only the loop's own invariant gives: {own}"]) ++
    (proved.filter fun x => !x.2.isEmpty).map (fun x => s!"{x.1}: {x.2}") ++
    (refused.filter fun x => x.2.isEmpty).map fun x => s!"{x.1}: proved"
  unless problems.isEmpty do throw <| IO.userError (" | ".intercalate problems)

/-! ## What the branches of an input state

The relation `e != c`, asked by an invariant one statement after the joins of
the two values, so that both joins are in its problem. DER-1 probes a join's
choice, and what a case says is what the facts under that input state. -/

/-- `x` takes its value from one of two branches on `at_ < 10`. -/
def chosen (x at_ : String) (first second : List String) : List String :=
  [s!"  let {x} = 0_u64;", s!"  if {at_} < 10_u64 \{"] ++ first ++ ["  } else {"] ++ second ++ ["  }"]

/-- How many invariants of the program that gives `e` and `c` their values by
`body` are owed, and how many of them the derivation refuses. -/
def refusedOf (body : List String) : Nat × Nat :=
  let src := programOf (["fn same(k: u64) -> result: u64 pure contract {", "  ensures result == k;", "} {", "  return k;", "}",
    "fn pair(i: u64, j: u64, w: u64) -> result: unit pure contract {", "  requires i < j;", "  requires j <= 20_u64;",
    "  requires w <= 20_u64;", "} {"] ++ body ++ ["  let gap = 0_u64;", "  invariant told: e != c;", "  return unit;", "}"])
  match src.fn? "pair" with
  | none => (0, 0)
  | some f =>
    let code := siteSym secondCaseParams src f
    let owed := code.table.filter fun x => match x.2 with
      | .invariant .. => true
      | _ => false
    (owed.length, (invariantRejections code (siteDerivationFor src code)).length)

def bySum (x at_ : String) : List String := [s!"    let m = {at_} + 0_u64;", s!"    set {x} = m;"]
def byCall (x at_ : String) : List String := [s!"    let m = same(k: {at_});", s!"    set {x} = m;"]
def evens : List String := ["  let e = i * 2_u64;"]

#eval show IO Unit from do
  let derived : List (String × List String) := [
    ("both by a branch's sum", chosen "e" "i" ["    set e = i;"] (bySum "e" "i") ++ chosen "c" "j" ["    set c = j;"] (bySum "c" "j")),
    ("both by what a call ensures",
      chosen "e" "i" ["    set e = i;"] (byCall "e" "i") ++ chosen "c" "j" ["    set c = j;"] (byCall "c" "j")),
    ("one branch", chosen "e" "i" ["    set e = i;"] (bySum "e" "i") ++ ["  let c = j;"]),
    ("a branch inside a branch", chosen "e" "i" ["    set e = i;"]
      (["    if w < 5_u64 {", "      set e = i;", "    } else {"] ++ bySum "e" "i" ++ ["    }"]) ++ ["  let c = j;"]),
    ("1 or 3 against an even value", evens ++ chosen "c" "j" ["    set c = 1_u64;"] ["    set c = 3_u64;"])]
  let refused : List (String × List String) := [
    ("one branch off by one", chosen "e" "i" ["    set e = i;"] ["    let m = i + 1_u64;", "    set e = m;"] ++ ["  let c = j;"]),
    ("two branches off by one", chosen "e" "i" ["    set e = i;"] ["    let m = i + 1_u64;", "    set e = m;"] ++
      chosen "c" "j" ["    set c = j;"] (bySum "c" "j")),
    ("1 or 4 against an even value", evens ++ chosen "c" "j" ["    set c = 1_u64;"] ["    set c = 4_u64;"])]
  let problems := (derived.map fun x => (x, (1, 0))).append (refused.map fun x => (x, (1, 1))) |>.filterMap fun ((what, body), listed) =>
    let got := refusedOf body
    if got == listed then none else some s!"{what}: owed and refused {got}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteStates
