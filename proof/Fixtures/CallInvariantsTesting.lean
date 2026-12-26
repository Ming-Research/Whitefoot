import Fixtures.Calls
import Fixtures.Invariants
import Whitefoot.StateCallsAgree

/-!
# Tests of the invariants a call reads, over a carried set part L11 computes

`Fixtures/Calls.lean` writes the carried invariants of its types by hand, each
a relation. Here `carriedReads` reads the sets INV-2 gives the types of
`Fixtures/Invariants.lean`: a range invariant, an enum's payload, two
subscripts and several paths of one type. Each `#guard` states what a sentence
of EFF-5, INV-2 or REL-3 in `spec/next/kernel-spec.md` gives.
-/

namespace CallInvariantsTesting

open Kernel
open Probe.Calls (Clause ent loc)
open CarryProbe (base inputs)

abbrev Ty := CarryProbe.T

def word : Ty := .int 64 false

local instance : TypeSys Ty where
  values _ _ := True
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads t x requirement := carriedReads base inputs [] t x requirement

def param (name : String) (type : Ty) (mode : PassMode := .ref) : BoundaryParam Ty := { name, mode, type }

/-- A function with no written contract. -/
def callee (params : List (BoundaryParam Ty)) (row : EffRow) : Boundary Ty Clause :=
  { params, results := [], row, waits := false, requires := [], ensures := [], supplied := false }

def same (a b : List CodePath) : Bool := a.all b.contains && b.all a.contains

/-- What a call reads for the invariants of `name: &t`, or of a parameter of
another mode, at the argument `x`; `written` where the callee writes it. -/
def readsOf (t : Ty) (name : String := "part") (mode : PassMode := .ref) (written : Bool := false) : List CodePath :=
  (footprint (callee [param name t mode] (if written then [ent .writes name []] else [])) [.ref [loc "x"]]).map
    (·.access.path)

/-! ## The places the invariants of a type read [EFF-5, INV-2] -/

/-- What `cursor` and `bounded` of a `Window` at `steps` below `x` read. -/
def windowAt (steps : List RStep) : List CodePath :=
  [loc "x" (steps ++ [.field "next"]), loc "x" (steps ++ [.field "slots", .measure "len"])]

/-- The array of a `Zeroes`: its length, which ends the clause's range, and
its elements, whose subscript the clause binds, so it widens. -/
def zeroesOf (x : String) : List CodePath := [loc x [.field "cells", .measure "len"], loc x [.field "cells"]]

#guard same (readsOf .window) (windowAt [])
#guard same (readsOf .window (written := true)) (windowAt [])
#guard same (readsOf .zeroes) (zeroesOf "x")
#guard same (readsOf .holder) (windowAt [.field "first"])
#guard same (readsOf (.opt .window)) (windowAt [.payload "Some" "value"])
#guard same (readsOf .twin) (windowAt [.field "a"] ++ windowAt [.field "b", .payload "Some" "value"])
-- A subscript a path adds is bound too, so the read is of the whole run, an
-- array's or a range reference's, at one subscript and at two.
#guard same (readsOf (.arr .window)) [loc "x"]
#guard same (readsOf (.arr .window) (mode := .rangeRef)) [loc "x"]
#guard same (readsOf (.arr (.arr .window))) [loc "x"]
#guard same (readsOf (.arr .zeroes)) [loc "x"]
-- INV-2 lifts no invariant to three bound variables, so nothing is read.
#guard (readsOf (.arr (.arr .zeroes))).isEmpty
#guard (readsOf word).isEmpty

-- A by-value parameter's invariants are read through no reference parameter.
#guard (footprint (callee [param "taken" .window .owned, param "other" word] [ent .writes "other" []])
  [.byValue true (some (loc "x")) [] "x", .ref [loc "y"]]).isEmpty

/-! ## A parameter spelled as a name of the invariant

A type's binder and bound variables are the declaring type's own [REL-3], and
declarations of unrelated owners never compete [TYPE-6], so a callee may name
a parameter `c` or `k` beside `forall zero(k in 0..c.cells.len)`. -/

#guard same (readsOf .zeroes "c") (zeroesOf "x")
#guard same (readsOf .zeroes "k") (zeroesOf "x")
#guard same (readsOf .window "w") (windowAt [])

/-- `helper(part: &Zeroes, <name>: &u64, other: &u64) writes(other)`. -/
def beside (name : String) : Boundary Ty Clause :=
  callee [param "part" .zeroes, param name word, param "other" word] [ent .writes "other" []]

/-- Whether two paths are apart: by their roots alone. -/
def byRoots : OverlapAt Ty where
  tc := {
    copy _ := true
    dropStatus _ := .allowed
    fields _ := []
    variants _ := []
    elem _ := none
    window _ := false
    subscript _ := ⟨true, false, fun _ _ i => i⟩
    rangeKind _ := none
    pageSize _ := 1
    segmentExtent _ _ _ := none
    segmented _ := false
    handle _ := false
    primitive _ := false
    releaseAction _ := false
    word := word }
  pr _ := false
  resolve p := some (.path ⟨p.root, []⟩)
  opened := []

/-- EFF-5's judgment of `helper(part: &z, <name>: &x, other: &<other>)`. -/
def accepts (name other : String) : Bool :=
  (eff5Check byRoots (beside name) { callee := "helper", args := [.ref [loc "z"], .ref [loc "x"], .ref [loc other]] }).isNone

-- The invariant reads `part` alone, and the row does not name the second
-- parameter, so EFF-5 compares nothing under it and the call is accepted. A
-- write under `part` is refused.
#guard accepts "flag" "x"
#guard !accepts "flag" "z"
#guard !accepts "k" "z"
-- The same with the second parameter spelled as the clause's bound variable,
-- which is no place read through that parameter.
#guard accepts "k" "x"
#guard (footprint (beside "k") [.ref [loc "z"], .ref [loc "x"], .ref [loc "x"]]).all (·.arg == 0)
#guard ((beside "k").contractPaths "k").isEmpty

end CallInvariantsTesting
