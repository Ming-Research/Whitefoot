import Fixtures.ProgramReaderDefs
import Whitefoot.ReadProgram.Report

/-! # The report of a program

What `lake exe reader` prints, on a program that is accepted, one refused by
a judgment of a body, one refused by its syntax, one with a form that is not
read and one without an entry. -/

namespace ProgramReader.Reports
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

/-- The result, whether there is an entry, whether each form was read, and
each failing check given, with the rules, the class and the place of what it
finds first. -/
def shape (p : SourceProgram) :
    Result × Bool × Bool × List (String × List String × Option SyntaxClass × Option (Nat × Nat × Bool)) :=
  let g := inputs p none 64
  let (result, r, failed) := report g p
  (result, r.entry, r.unread.isEmpty, failed.map fun (f : Failed) =>
    (f.name, (f.found.head?.map fun (x : Finding) => (x.rules, x.cls, (locate g p (project g p) x.spot).map fun (l : Location) =>
      (l.site.start, l.site.stop, l.exact))).getD ([], none, none)))

def accepted := bundle "fn main() -> result: unit pure {\n  return unit;\n}\n"

#guard shape accepted == (Result.accepted, true, true, [])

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

end ProgramReader.Reports
