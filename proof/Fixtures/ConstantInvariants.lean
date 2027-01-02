import Fixtures.ProgramReaderDefs

/-!
# Constants and the invariants of their types (INV-2, REL-6)

The rejected and accepted twins of
`inv2-neg-a-constant-of-a-generic-struct-owes-its-invariant` and
`inv2-neg-a-constant-owes-an-invariant-over-a-sum`, with values nested in
another struct, in an array and in an enum, an invariant that reads a named
integer, and a type no constant has.
-/

namespace Kernel.ReadProgram.Fixtures.ConstantInvariants
open Kernel Kernel.ReadProgram ProgramReader
local instance : DecidableEq Ty := Ty.decEq

private def over (items : String) := bundle (items ++ "
fn main() -> result: unit pure {
  return unit;
}
")

private def below := "struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}
"

def generic (v : String) := over (below ++ "
const it: Below<u8> = Below<u8>(value: 1_u8, v: " ++ v ++ "_u64);
")

def sum (right : String) := over ("struct Split {
  whole: u64;
  left: u64;
  right: u64;
  invariant adds(s): s.left + s.right == s.whole;
}

const it: Split = Split(whole: 5_u64, left: 2_u64, right: " ++ right ++ "_u64);
")

def nested (v : String) := over (below ++ "
struct Outer {
  inner: Below<u8>;
  size: u64;
  invariant larger(o): o.inner.v <= o.size;
}

const it: Outer = Outer(inner: Below<u8>(value: 1_u8, v: 7_u64), size: " ++ v ++ "_u64);
")

def deep (v : String) := over (below ++ "
struct Outer {
  inner: Below<u8>;
}

const it: Outer = Outer(inner: Below<u8>(value: 1_u8, v: " ++ v ++ "_u64));
")

def element (v : String) := over (below ++ "
const it: Array<Below<u8>, 2> =[Below<u8>(value: 1_u8, v: 1_u64), Below<u8>(value: 1_u8, v: " ++ v ++ "_u64)];
")

def named (v : String) := over ("const limit: u64 = 6_u64;

struct Fits {
  size: u64;
  invariant fits(f): f.size <= limit;
}

const it: Fits = Fits(size: " ++ v ++ "_u64);
")

def unused := over below

/-- An invariant's row lists its binder alone, so no read of it begins at a
constant [REL-3, REL-5]. -/
def reads := over ("const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];

struct Fits {
  size: u64;
  invariant fits(f): f.size <= table[1_u64];
}

const it: Fits = Fits(size: 4_u64);
")

/-- The elements of an array have no value in the state, so the reading has no
answer where the invariant reads one and is not derived. -/
def slots := over ("struct Fits {
  items: Array<u64, 2>;
  size: u64;
  invariant fits(f): f.items[0_u64] <= f.size;
}

const it: Fits = Fits(items:[9_u64, 1_u64], size: 6_u64);
")

/-- The invariant is false and reads only integers. The value holds an array
beside them, which is enough for the reading to have no answer. -/
def beside := over ("struct Split {
  whole: u64;
  left: u64;
  right: u64;
  items: Array<u64, 2>;
  invariant adds(s): s.left + s.right == s.whole;
}

const it: Split = Split(whole: 5_u64, left: 2_u64, right: 2_u64, items:[0_u64, 0_u64]);
")

/-- A constant nested deeper than the declarations of the types and functions
have tokens, since a constant's own type may nest without a declaration. -/
def buried (v : String) :=
  let levels := 48
  let wrap (l r : String) (x : String) := String.join (List.replicate levels l) ++ x ++ String.join (List.replicate levels r)
  over (below ++ "
const it: " ++ wrap "Array<" ", 1>" "Below<u8>" ++ " =" ++ wrap "[" "]" ("Below<u8>(value: 1_u8, v: " ++ v ++ "_u64)") ++ ";
")

/-- What the check says of a value in place of the first constant's. -/
def judged (p : SourceProgram) (v : Owned) : Option Nat :=
  let r := project (inputs p none 64) p
  r.built.constants.head?.bind fun c =>
    (constantFaults r.input r.declaredInvariants (localDerives r.built r.outer r.code.base.params r.input)
      "it" 64 (.owned c.type) v).map List.length

/-- A range invariant over the elements is not derived either, so the constant
that breaks it has no answer. -/
def ranged := over ("struct Low {
  items: Array<u64, 2>;
  invariant (l): forall low(k in 0_u64..2_u64): l.items[k] <= 9_u64;
}

const it: Low = Low(items:[9_u64, 10_u64]);
")

def failures (p : SourceProgram) : Option (List String) :=
  (project (inputs p none 64) p).constantFailures.map (·.map fun f => ((f.form.splitOn " ").headD ""))

/-- The value owes its invariant, which is all that refuses the program. -/
def owes (p : SourceProgram) : Bool :=
  (R p).readable p && failures p == some ["REL-6"] && ((R p).invariantFailures p).length == 1

def meets (p : SourceProgram) : Bool := failures p == some [] && functionChecks (R p) p

#guard owes (generic "99")
#guard owes (sum "2")
#guard owes (nested "6")
#guard owes (deep "10")
#guard owes (element "10")
#guard owes (named "7")
#guard meets (generic "9")
#guard meets (sum "3")
#guard meets (nested "7")
#guard meets (deep "9")
#guard meets (element "9")
#guard meets (named "6")
#guard meets unused
#guard (project (inputs (buried "9") none 64) (buried "9")).input.partDepth + 1 < 48
#guard owes (buried "10")
#guard meets (buried "9")
-- A value that gives no parts at a type that has them has no answer: a struct's
-- with a missing field or of another shape, an array's with an empty slot.
#guard judged (deep "9") (.agg false 0 (.vacant .nil)) == none
#guard judged (deep "9") (.agg true 0 .nil) == none
#guard judged (element "9") (.arrayParts 2 (.vacant (.vacant .nil))) == none
#guard judged (element "9") (.agg false 0 .nil) == none
#guard judged (element "9") (.arrayParts 0 .nil) == some 0
#guard failures reads == some ["REL-5"] && !functionChecks (R reads) reads
#guard failures slots == none && !(R slots).readable slots
#guard failures beside == none && !(R beside).readable beside
#guard failures ranged == none && !(R ranged).readable ranged
#guard (project (inputs ranged none 64) ranged).unread.isEmpty
-- The constant itself is read.
#guard (project (inputs beside none 64) beside).built.constants.length == 1

end Kernel.ReadProgram.Fixtures.ConstantInvariants
