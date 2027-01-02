import Fixtures.ProgramCorrespondenceDefs
import Fixtures.ProgramFilesDefs
import Fixtures.ProgramInventoryDefs
import Fixtures.ProgramHostsDefs
import Fixtures.ProgramAliasesDefs
import Fixtures.ProgramBodiesDefs

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def divProgram (generic : Bool) (divisor : Nat) :=
  bundle ("fn divide" ++ (if generic then "<T: copy>" else "") ++ "() -> result: u64 pure {
  return 1_u64 / " ++ toString divisor ++ "_u64;
}

fn main() -> result: unit pure {
  return unit;
}
")

def observations (p : SourceProgram) :=
  let g := inputs p none 64
  (functionChecks (R p) p, (R p).readable p, (uninstantiated g p).length, ((R p).bodies p).length)

/-- The same function at an instance that `main` reaches. -/
def divInstance (divisor : Nat) := bundle ("fn divide<T: copy>() -> result: u64 pure {
  return 1_u64 / " ++ toString divisor ++ "_u64;
}

fn main() -> result: u64 pure {
  let x = divide::<u8>();
  return x;
}
")

def stale := bundle "fn main(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  let length = &entries^.len;
  set keys^ = key_set_new(capacity: 0_u64);
  return length^;
}
"

end Review2173
