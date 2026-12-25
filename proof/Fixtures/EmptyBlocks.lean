import Fixtures.DeclaredPlaces
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.Forms

/-!
# Conditionals and matches with blocks that run no statement

Each program has a block of a conditional or a `match` that runs no
statement, in the places such a block can stand; an `else` holds an
invariant statement there, since an empty one is refused [GRAM-6]. Such a
block has a point of its own (`emptyBlockPhase`), its normal exit [FN-11],
so a join after it has an input from it as from a block with a statement. The
code of each program is ordered, goes on from every point a run may reach,
and gives no join two inputs from one point. A run of each satisfies STATE-1
at every machine, read with the input each join took.
-/

namespace EmptyBlocks

open Kernel DeclaredPlaces

/-- The joins of a code that list a predecessor twice. -/
def givenTwice {σ : StateSetting} (c : SrcCode σ) : List SourcePt :=
  (c.joins.filter fun j => !decide (c.preds j.1).Nodup).map (·.1)

/-- What the parts that type a program say of these: a comparison alone is a
`Bool`. -/
def context : Context :=
  { classOf := fun e => if e.tokens.any fun t => ["==", "<="].contains t.text then .bool else .other
    declared := fun _ => none, constOf := fun _ => none, integerBound := fun _ => false, delivery := fun _ => "" }

/-- What is wrong with a program's text and code, whatever setting its code
is in. -/
def wrongCode {σ : StateSetting} (what : String) (tree : Tree) (c : SrcCode σ) : List String :=
  (tree.subtrees.flatMap (conditionalFailures context)).map (s!"{what}: " ++ ·) ++
    (if c.order.isEmpty then [s!"{what}: no code"] else []) ++
    (if c.order.eraseDups.length == c.order.length && SymCode.orderedOn c (c.table.map (·.1)) then []
      else [s!"{what}: not ordered"]) ++
    (givenTwice c).map fun p => s!"{what}: the join at {p.pos}, phase {p.phase} has two inputs from one point"

def wrong (what text : String) : List String :=
  match treeOf text with
  | none => [s!"{what}: the source does not parse"]
  | some tree => wrongCode what tree (symOf tree) ++ unfinished what text ++ problems what text

def main_ (body : List String) (decls : String := choiceDecl) : String :=
  program decls (["  let a = 1_u64;"] ++ body ++ ["  let z = a;"])

def programs : List (String × String) := [
  ("taken", main_ ["  if a == 1_u64 {", "  }"]),
  ("not taken", main_ ["  if a == 2_u64 {", "  }"]),
  ("both blocks", main_ ["  if a == 1_u64 {", "  } else {", "    invariant one: a <= 1_u64;", "  }"]),
  ("both blocks, the second taken", main_ ["  if a == 2_u64 {", "  } else {", "    invariant one: a <= 1_u64;", "  }"]),
  ("the second block", main_ ["  if a == 2_u64 {", "    set a = 3_u64;", "  } else {", "    invariant one: a <= 1_u64;",
    "  }"]),
  ("chained", main_ ["  if a == 2_u64 {", "  } else if a == 1_u64 {", "  } else {", "    invariant one: a <= 1_u64;",
    "  }"]),
  ("nested", main_ ["  if a == 1_u64 {", "    if a == 2_u64 {", "    }", "  } else {", "    invariant one: a <= 1_u64;",
    "  }"]),
  ("only invariants", main_ ["  if a == 1_u64 {", "    invariant one: a <= 1_u64;", "  } else {",
    "    invariant two: a <= 1_u64;", "  }"]),
  ("counted", main_ ["  for (i in 0_u64..3_u64) {", "    if i == 1_u64 {", "    }", "  }"]),
  ("loop", main_ ["  loop (", "    invariant small: a <= 4_u64", "  ) {", "    if a == 4_u64 {", "      break;", "    } else {",
    "      invariant within: a <= 4_u64;", "    }", "    if a == 2_u64 {", "    }", "    set a = 4_u64;", "  }"]),
  ("beside a block that leaves the loop", main_ ["  loop {", "    if a == 1_u64 {", "    } else {", "      break;", "    }",
    "    set a = 4_u64;", "  }"]),
  ("last in a loop", main_ ["  loop {", "    if a == 4_u64 {", "      break;", "    }", "    set a = 4_u64;",
    "    if a == 4_u64 {", "    }", "  }"]),
  ("arms with binders", main_ ["  let c = choose(count: 2_u64);", "  match c {", "    Missing() => {", "    }",
    "    Taken(amount: x, spare: y) => {", "    }", "  }"]),
  ("a tested call", main_ ["  match choose(count: a) {", "    Missing() => {", "    }",
    "    Taken(amount: x, spare: y) => {", "    }", "  }"]),
  ("a test that moves a part", main_ ["  let o = make_folder(first: 6_u64);", "  match move o.ticket {", "    Blank() => {",
    "    }", "    Issued(serial: n, seat: w) => {", "    }", "  }"] folderDecl),
  ("arms of a counted loop", main_ ["  for (i in 0_u64..3_u64) {", "    match choose(count: i) {", "      Missing() => {",
    "      }", "      Taken(amount: x, spare: y) => {", "      }", "    }", "  }"])]

#eval show IO Unit from do
  let bad := programs.flatMap fun (what, text) => wrong what text
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## In an atomic block -/

/-- What is wrong with a `main` that opens an atomic block over `block`,
under the first case's parameters. -/
def wrongAtomic (what : String) (block : List String) : List String :=
  let text := "\n".intercalate (["fn main() -> status: std::process::ExitStatus pure waits {",
    "  let cell = shared_new::<u64>(value: 0_u64);", "  atomic value = &cell {"] ++ block ++
    ["  }", "  return std::process::exit_status(code: 0_u8);", "}"]) ++ "\n"
  match treeOf text with
  | none => [s!"{what}: the source does not parse"]
  | some tree =>
    let src := readSource tree
    let c := srcCode firstCaseParams (stateParamsOf firstCaseParams src) src
    wrongCode what tree c ++
      (codeProblems firstCaseParams src c firstCaseDerives ++
        (runProblemsOf { source := src, params := firstCaseParams }
          ({ src, sym := c, derives := firstCaseDerives, hist := fun _ => (), referent := referentBinding } :
            FactsSpec firstCaseStateSetting)).take 2).map (s!"{what}: " ++ ·)

#eval show IO Unit from do
  let bad := wrongAtomic "atomic, taken" ["    let c = value^;", "    if c == 0_u64 {", "    }", "    set value^ = 1_u64;"] ++
    wrongAtomic "atomic, last" ["    let c = value^;", "    if c == 1_u64 {", "    }"]
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## Controls -/

/-- For each join of a program, where its inputs come from. -/
def inputs (text : String) : List (List (SPos × Nat)) :=
  (treeOf text).toList.flatMap fun tree =>
    let c := symOf tree
    c.joins.map fun j => (c.preds j.1).map fun p => (p.pos, p.phase)

-- Each block of the conditional gives the join one input.
#guard inputs (main_ ["  if a == 1_u64 {", "  }"]) == [[([1], emptyBlockPhase 0), ([1], 0)]] ||
  inputs (main_ ["  if a == 1_u64 {", "  }"]) == [[([1], 0), ([1], emptyBlockPhase 0)]]

-- A code with one edge into a join a second time is reported.
#guard (treeOf (main_ ["  if a == 1_u64 {", "  }"])).any fun tree =>
  let c := symOf tree
  let twice := { c with predecessors := c.predecessors.map fun (p, ps) => (p, ps.take 1 ++ ps) }
  (givenTwice c).isEmpty && (givenTwice twice).map (·.pos) == [[2]]

-- A program with an empty `else` block is reported.
#guard !(wrong "an empty else block" (main_ ["  if a == 1_u64 {", "  } else {", "  }"])).isEmpty

end EmptyBlocks
