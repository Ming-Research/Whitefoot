import Fixtures.ProgramEntryPoints
import Whitefoot.ReadProgram.Report

/-! # The report of a program

What `lake exe reader` prints, on a program that is accepted, one refused by
a judgment of a body, one refused by its syntax, one with a form that is not
read and one without an entry. -/

namespace ProgramReader.Reports
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

/-- The report without the process signature of the entry, which is judged
apart (`functionVerdict`): the programs below are of one function each, with a
`main` that returns no exit status. -/
def functionReport (g : Kernel.ReadProgram.Given) (p : SourceProgram) : Result × Reading × List Failed :=
  let (result, r, failed) := report g p
  if isAccept (functionVerdict (programReader p g.entry g.fuel) p) then
    let rest := failed.filter (·.name != modulesCheck)
    (resultOf r rest, r, rest)
  else (result, r, failed)

/-- The result, whether there is an entry, whether each form was read, and
each failing check given, with the rules, the class and the place of what it
finds first. -/
def shape (p : SourceProgram) :
    Result × Bool × Bool × List (String × List String × Option SyntaxClass × Option (Nat × Nat × Bool)) :=
  let g := inputs p none 64
  let (result, r, failed) := functionReport g p
  (result, r.entry, r.unread.isEmpty, failed.map fun (f : Failed) =>
    (f.name, (f.found.head?.map fun (x : Finding) => (x.rules, x.cls, (locate g p (project g p) x.spot).map fun (l : Location) =>
      (l.site.start, l.site.stop, l.exact))).getD ([], none, none)))

def accepted := bundle "fn main() -> result: unit pure {\n  return unit;\n}\n"

#guard shape accepted == (Result.accepted, true, true, [])

-- The whole report refuses that `main` at PROG-3 and accepts a process entry.
private def whole (g : Kernel.ReadProgram.Given) (p : SourceProgram) :=
  let (result, _, failed) := report g p
  (result, failed.map fun (f : Failed) => (f.name, f.found.flatMap Finding.rules))

#guard whole (inputs accepted none 64) accepted == (Result.refused, [("modules", ["PROG-3"])])
#guard whole (inputs processGraph (selecting "first").entry 64) processGraph == (Result.accepted, [])

-- OP-17 is not met in the one statement, at bytes 34 to 55.
#guard shape bad == (Result.refused, true, true, [("states", ["OP-17"], none, some (34, 55, false))])

-- The space in the place of a line break is no canonical rendering [FORM-2].
-- The model names its class, and neither its rule nor its place.
#guard shape invalid == (Result.refused, true, true, [("records", [], some SyntaxClass.rendering, none)])

def misspelt := bundle "fn main() -> result: unit pure {\n  return unit\n}\n"

#guard (shape misspelt).1 == Result.refused &&
  (shape misspelt).2.2.2 == [("records", [], some SyntaxClass.derivation, none)]

-- A program without `main` is judged by every other check.
def entryless (divisor : String) :=
  bundle ("fn ratio() -> result: u64 pure {\n  return 1_u64 / " ++ divisor ++ ";\n}\n")

#guard shape (entryless "2_u64") == (Result.noEntry, false, true, [])
#guard ((shape (entryless "0_u64")).1, (shape (entryless "0_u64")).2.2.2.map (·.1)) == (Result.refused, ["states"])

private def branchReport (p : SourceProgram) :=
  let (result, _, failed) := functionReport (inputs p none 64) p
  (result, failed.map fun (f : Failed) => (f.name, f.found.map Finding.rule))

#guard branchReport ParallelPaths.branch == (Result.refused, [("branches", ["OP-5"])])

-- The constructor fixes the value of inner. Passing the test through a
-- function without a postcondition leaves the branch undecided.
private def boxBranch (indirect : Bool) := bundle ("fn seen_at_run(value: Bool) -> result: Bool pure {
  return value;
}

fn main() -> result: unit pure {
  let b = box_new::<u64>(value: 7_u64);
  let seen = b.inner;
" ++ (if indirect then "  let tested = seen == 7_u64;
  let outcome = seen_at_run(value: tested);
  if outcome {
" else "  if seen == 7_u64 {
") ++ "    return unit;
  } else {
    return unit;
  }
}
")

#guard branchReport (boxBranch false) == (Result.refused, [("branches", ["OP-5"])])
#guard branchReport (boxBranch true) == (Result.accepted, [])

-- Every element of the filled array is 0, so a subscript nothing bounds
-- further still reads 0. A write of one element leaves the others unknown to
-- this fact, and so does a fill with a value that is no literal.
private def filledBranch (fill before : String) := bundle ("fn pick(x: u64) -> at: u64 pure contract {
  ensures at < 4_u64;
} {
  return 3_u64;
}

fn main() -> result: unit pure {
  let at = pick(x: 1_u64);
" ++ before ++ "  let values = array_filled::<u64, 4>(value: " ++ fill ++ ");
" ++ (if fill == "0_u64" && before != "" then "  set values[1_u64] = at;
" else "") ++ "  let seen = values[at];
  if seen == 0_u64 {
    return unit;
  }
  return unit;
}
")

#guard branchReport (filledBranch "0_u64" "") == (Result.refused, [("branches", ["OP-5"])])
#guard branchReport (filledBranch "0_u64" "  let other = at;\n") == (Result.accepted, [])
#guard branchReport (filledBranch "at" "") == (Result.accepted, [])

private def scaled (hi : Nat) (proof : Bool) : SourceProgram :=
  let src := "fn probe(x: u64, y: u64) -> result: unit pure contract {\n  requires x <= 100_u64;\n  requires y <= 100_u64;\n  requires x <= y;\n} {\n  for (i in 3_u64.." ++ toString hi ++ "_u64) {\n    let scaled_x = i * x;\n    let scaled_y = i * y;\n    invariant scaled: scaled_x <= scaled_y" ++
    (if proof then " {\n      use i times (x <= y);\n    }" else ";") ++
    "\n  }\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"
  bundle src

private def productReport (hi : Nat) (steps : Bool) :=
  let p := scaled hi steps
  let (result, _, failed) := functionReport (inputs p none 64) p
  let first : Option Finding := failed.head?.bind fun (f : Failed) => f.found.head?
  (result, first.map fun (f : Finding) => (f.rules, f.what == "redundant certificate"))

-- The singleton gives the multiplier a known value. A second possible
-- value makes the same certificate necessary.
#guard productReport 4 true == (Result.refused, some (["PRF-1"], true))
#guard productReport 4 false == (Result.accepted, none)
#guard productReport 5 true == (Result.accepted, none)
#guard productReport 5 false == (Result.refused, some (["REL-6"], false))

end ProgramReader.Reports
