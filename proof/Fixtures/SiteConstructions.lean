import Fixtures.ProgramReaderDefs

/-!
# The value a member's reading gives a construction (OP-13, PAR-1)

An overlap site judges its members in a setting of its own. A call of
`array_filled` must give there the value it gives in the program's setting,
which depends on the type and the length it is applied to.
-/

namespace Kernel.ReadProgram.Fixtures.SiteConstructions
open Kernel Kernel.ReadProgram ProgramReader
local instance : DecidableEq Ty := Ty.decEq

private def over (array : String) := bundle ("fn make() -> result: Array<u64, 2> pure {
  let b = array_filled::<u64, 2>(value: 0_u64);
  return b;
}

fn main() -> result: u64 pure {
  let a = " ++ array ++ ";
  let c = array_filled::<u64, 3>(value: 0_u64);
  let d = array_filled::<u8, 2>(value: 0_u8);
  set a[1_u64] = 7_u64;
  for (i in 0_u64..2_u64) {
    let q = i;
    let y = a[q];
    let z = y;
  }
  return 0_u64;
}
")

def direct := over "array_filled::<u64, 2>(value: 0_u64)"
def returned := over "make()"

def zero (bits : Nat) : MT × Owned := (.owned (.int bits false), .int bits false 0)

/-- For each construction called, whether a member's setting names it by its
instance, and the values the two settings give it at a zero of 64 and of 8
bits. -/
def gives (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  let src := (R p).source p
  let site := siteInput src
  src.linked.filterMap fun (fn, d) =>
    if d.operation != some "array_filled" then none else
      let value := fun (I : ChapterInput) bits => (I.rowOp fn).bind fun op => I.rowStored op [zero bits]
      some (site.rowOp fn == some fn, value site 64, value r.input 64, value site 8, value r.input 8)

def filled (bits n : Nat) : Option (List Owned × Owned) := some ([], Prelude.arrayFilled n (.int bits false 0))

def popping := bundle "fn main(w: &Slots<u64, 2>) -> result: u64 writes(w.last), writes(w.len) contract {
  requires w^.len == 2_u64;
} {
  let x = take_back(window: w);
  return x;
}
"

/-- Each instance gives its own length. -/
def expected (p : SourceProgram) (ns : List Nat) : Bool :=
  (gives p).length == ns.length &&
    ((gives p).all fun (named, a, b, c, d) => named && decide (a = b) && decide (c = d)) &&
    ns.all fun n => (gives p).any fun (_, a, _) => decide (a = filled 64 n)

#guard (R direct).readable direct
#guard (R returned).readable returned
#guard expected direct [2, 3, 2]
#guard expected returned [2, 3, 2]
-- A window row keeps its name, and no setting takes it for a construction.
#guard (((R popping).source popping).linked.map fun (fn, _) => (siteInput ((R popping).source popping)).rowOp fn) ==
  [some "take_back"]

end Kernel.ReadProgram.Fixtures.SiteConstructions
