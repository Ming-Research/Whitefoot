import Fixtures.AccumulatedPlaces

/-! # Lengths and reads outside an indexed accumulation [OWN-7, PAR-2, PAR-4] -/

namespace IndexedMembers

open Kernel DerivedSites AccumulatedPlaces

/-- The loop of `reduce` follows the construction of `cells`. -/
def reduction (id steps : String) : IO Accepted := do
  let bytes ← IO.FS.readBinFile s!"../tests/conformance/cases/par2-{id}.wf"
  let src := readSource (.node "program" (judgedItems (bytes.toList.map (·.toNat))))
  unless (src.fn? "reduce").isSome do throw <| IO.userError s!"{id}: missing reduce"
  return { name := id, source := src, fn := "reduce", first := [1], cells := [(below "cells" 0 steps, "+wrap u64")] }

/-- Only the first element is observed. Adding one to the guarded index
keeps each update off that element, even in another iteration. -/
def observing (offset : Nat) : Source :=
  histogramWith ["    if k < 3_u64 {", s!"      let j = k + {offset}_u64;",
    "      set h[j] = h[j] +wrap 1_u64;", "      set a[i] = h[0_u64];", "    }"]

#eval show IO Unit from do
  let boxed ← reduction "pos-indexed-add-wrap" ".0[0]"
  let guardedBox ← reduction "pos-indexed-measures" ".0[*]"
  let copied ← reduction "neg-indexed-copied-cell-root-read" "[*]"
  let cases : List Accepted := [boxed, guardedBox, copied,
    { name := "fixed array length", source := histogram ["    if k < h.len {", "  " ++ AccumulatedPlaces.addOne, "    }"] },
    { name := "read before the accumulated range", source := observing 1, first := [6] }]
  let clash : Refused := { name := "read in the accumulated range", source := observing 0, first := [6] }
  let problems := cases.filterMap Accepted.problem ++ (Refused.problem clash).toList
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end IndexedMembers
