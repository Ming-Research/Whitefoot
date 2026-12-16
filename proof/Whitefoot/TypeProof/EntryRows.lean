import Whitefoot.TypeProof.InstanceChecks

/-! # Full instances behind the entry's closure rows (L3, piece 14.4) -/

namespace Kernel
namespace L3
open Modules (Params Inst DeclRef)

namespace EntryRows

private abbrev Table := Array (Option Instance)

private def lookup (table : Table) (k : Nat) : Option Instance :=
  table[k]?.join

private def next (enc : Encoding) (calls : Instance → List (Modules.Site × Instance))
    (table : Table) (row : Inst × Option Nat) : Option Instance := do
  match row.2 with
  | none =>
    if table.isEmpty then some (root row.1.fn) else none
  | some j =>
    let caller ← lookup table j
    let hit ← (calls caller).find? fun call => row.1.fn == (enc.pack call.2).fn
    return hit.2

private def build (enc : Encoding) (calls : Instance → List (Modules.Site × Instance))
    (vs : ClosureRows) : Table :=
  vs.foldl (fun table row => table.push (next enc calls table row)) #[]

/-- Bind the result on a closure once and use it for all its indices.
Failed lookups keep their slots so that parent indices never shift. -/
def liftRows (enc : Encoding) (ops : RequestOps) : RowReader :=
  fun pr l3 p vs => lookup (build enc (ops.calls pr l3 p) vs)

end EntryRows
end L3
end Kernel
