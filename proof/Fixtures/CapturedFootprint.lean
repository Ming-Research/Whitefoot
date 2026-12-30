import Fixtures.Calls
import Whitefoot.TypeProof.ActualCells

/-! # EFF-5 distinguishes the two REF-4 kinds from PRE-1 selections -/

namespace CapturedFootprint

open Kernel Probe.Calls

local instance : DecidableEq Ty := Ty.decEq

def boundary (ty : Ty) : Boundary Ty Clause :=
  { params := [l3Param "r" ty .rangeRef, l3Param "owner" arrayU8x4]
    results := [], row := [ent .writes "owner" []], waits := false, requires := []
    ensures := [⟨[⟨"r", [.plain (.measure "len")]⟩]⟩], supplied := false }

-- Isolate the contract read from the additional comparison of key sets.
def site : CallSite :=
  { callee := "f", args := [.ref [loc "x"], .ref [loc "x"]] }

def overlap : OverlapAt Ty :=
  { tc := L3.actualCells (Inventory.of []) L3.segmentsLengths, pr := fun _ => false
    resolve := fun p => some (.path ⟨p.root, []⟩), opened := [] }

def compares (ty : Ty) : Nat × Bool :=
  let b := boundary ty
  ((footprintAt false b site.args).length, (eff5Check overlap b site).isSome)

#guard (keySetReads site).isEmpty
#guard compares (.run false Ty.u8) == (0, false)
#guard compares (.run true Ty.u8) == (0, false)
#guard compares (.named (.prelude "Entries") [Ty.u8] [] []) == (1, true)

end CapturedFootprint
