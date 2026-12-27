import Fixtures.AccumulatedPlaces

/-! # Lengths and reads outside an indexed accumulation [OWN-7, PAR-2, PAR-4] -/

namespace IndexedMembers

open Kernel DerivedSites AccumulatedPlaces

/-- The loop of `reduce` follows the construction of its target array. -/
def reduction (id root steps : String) : IO Accepted := do
  let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/par2-{id}.wf"
  let src := readSource (.node "program" (judgedItems (bytes.toList.map (·.toNat))))
  unless (src.fn? "reduce").isSome do throw <| IO.userError s!"{id}: missing reduce"
  return { name := id, source := src, fn := "reduce", first := [1], cells := [(below root 0 steps, "+wrap u64")] }

/-- Only the first element is observed. Adding one to the guarded index
keeps each update off that element, even in another iteration. -/
def observing (offset : Nat) : Source :=
  histogramWith ["    if k < 3_u64 {", s!"      let j = k + {offset}_u64;",
    "      set h[j] = h[j] +wrap 1_u64;", "      set a[i] = h[0_u64];", "    }"]

/-- The observed value supplies the operand. With offset one, the four
updates must leave [5, 5, 5, 10], even when run on private copies. -/
def addingFirst (offset : Nat) : Source :=
  mainOf (subscripts ++ ["  set h[0_u64] = 5_u64;"] ++
    guarded ["    if k < 3_u64 {", s!"      let j = k + {offset}_u64;",
      "      set h[j] = h[j] +wrap h[0_u64];", "    }"])

#eval show IO Unit from do
  let boxed ← reduction "pos-indexed-add-wrap" "cells" ".0[0]"
  let guardedBox ← reduction "pos-indexed-measures" "cells" ".0[*]"
  let copied ← reduction "neg-indexed-copied-cell-root-read" "counts" "[*]"
  let cases : List Accepted := [
    { name := "operand outside the accumulated range", source := addingFirst 1, first := [6] },
    boxed, guardedBox, copied,
    { name := "fixed array length", source := histogram ["    if k < h.len {", "  " ++ AccumulatedPlaces.addOne, "    }"] },
    { name := "read before the accumulated range", source := observing 1, first := [6] }]
  let clashes : List Refused := [
    { name := "operand in the accumulated range", source := addingFirst 0, first := [6] },
    { name := "read in the accumulated range", source := observing 0, first := [6] }]
  let problems := clashes.filterMap Refused.problem ++ cases.filterMap Accepted.problem
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end IndexedMembers
