import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# More references a loop rebinds (#1835)

Programs beside those of `ReboundReferences.lean`, where the reference is a
`match`'s binder or its scrutinee, a parameter, a run of a parameter, or one
of two that trade places, or where a binding of the loop's body is its place
for a while. What each run holds is worked out by hand from the draft: a
rebinding writes no storage [REF-1], a write changes the place the reference
has then [STATE-3], and a binder is a reference below its scrutinee [OWN-13].
Then the loop invariants that read through such a reference, owed at the
entering and at each next-header input [STATE-5], and the rule that joins two
locations [REF-1].
-/

namespace DeclaredPlaces.ReboundReferencesTesting

open Kernel Fixture

private def lines (body : List String) : List String := body.map ("  " ++ ·)
private def loop (n : Nat) (i : String) (body : List String) : List String :=
  [s!"for ({i} in 0_u64..{n}_u64) \{"] ++ lines body ++ ["}"]

private def bumpDecl := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n"

private def choices := "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\nstruct Both {\n  first: Choice;\n  second: Choice;\n}\n\n"
private def matched (scrut : String) (body : List String) := [s!"match {scrut} \{", "  Missing() => {", "  }", "  Taken(amount: a, spare: b) => {"] ++ body.map ("    " ++ ·) ++ ["  }", "}"]

private def pairFn (sig : String) (body : List String) := pairDecl ++ bumpDecl ++ s!"fn work({sig}) -> made: u64 writes(a), writes(b) \{\n" ++
  "".intercalate (lines body |>.map (· ++ "\n")) ++ "  return 3_u64;\n}\n\n"
private def usePair := ["let p = Pair(left: 1_u64, right: 2_u64);", "work(a: &p.left, b: &p.right);", "let e = p.left;", "let o = p.right;"]
private def runFn (body : List String) := bumpDecl ++ "fn work(part: &[u64]) -> made: u64 writes(part) {\n" ++
  "".intercalate (lines body |>.map (· ++ "\n")) ++ "  return 3_u64;\n}\n\n"
private def useRun := ["let v = array_filled::<u64, 4>(value: 1_u64);", "work(part: &v[0_u64..4_u64]);", "let e = v[0_u64];", "let o = v[1_u64];", "let u = v[2_u64];"]
private def arrs := ["let v = array_filled::<u64, 4>(value: 1_u64);", "let w = array_filled::<u64, 4>(value: 2_u64);"]
private def readArrs := ["let e = v[0_u64];", "let o = v[1_u64];", "let u = w[0_u64];", "let t = w[1_u64];"]

private def others : List (String × List (String × SPos × Int) × String) := [
  ("binders of a rebound scrutinee, two roots", [("e", [4], 9), ("o", [5], 9)],
    program choices (lines (["let m = Taken(amount: 1_u64, spare: 2_u64);", "let n = Taken(amount: 3_u64, spare: 4_u64);", "let x = &m;"] ++
    loop 2 "i" (matched "x^" ["set a^ = 9_u64;"] ++ ["set x = &n;"]) ++ ["let e = m.Taken.amount;", "let o = n.Taken.amount;"]))),
  ("binders of a rebound scrutinee, one prefix", [("e", [5], 9), ("o", [6], 9)],
    program choices (lines (["let m = Taken(amount: 1_u64, spare: 2_u64);", "let n = Taken(amount: 3_u64, spare: 4_u64);", "let z = Both(first: m, second: n);", "let x = &z.first;"] ++
    loop 2 "i" (matched "x^" ["set a^ = 9_u64;"] ++ ["set x = &z.second;"]) ++ ["let e = z.first.Taken.amount;", "let o = z.second.Taken.amount;"]))),
  ("rebound to a binder", [("e", [4], 9), ("o", [5], 9)],
    program choices (lines (["let m = Taken(amount: 1_u64, spare: 2_u64);", "let k = 5_u64;", "let x = &k;"] ++
    loop 2 "i" (["set x^ = 9_u64;"] ++ matched "&m" ["set x = b;"]) ++ ["let e = m.Taken.spare;", "let o = k;"]))),
  ("parameters, local rebound", [("e", [2], 9), ("o", [3], 9)],
    program (pairFn "a: &u64, b: &u64" (["let x = a;"] ++ loop 2 "i" ["set x^ = 9_u64;", "set x = b;"])) (lines usePair)),
  ("parameters, local rebound, called", [("e", [2], 9), ("o", [3], 9)],
    program (pairFn "a: &u64, b: &u64" (["let x = a;"] ++ loop 2 "i" ["bump(slot: x);", "set x = b;"])) (lines usePair)),
  ("parameter field", [("e", [2], 9), ("o", [3], 9)],
    program (pairDecl ++ "fn work(a: &Pair) -> made: u64 writes(a) {\n  let x = &a^.left;\n  for (i in 0_u64..2_u64) {\n    set x^ = 9_u64;\n    set x = &a^.right;\n  }\n  let z = a^.right;\n  return z;\n}\n\n")
    (lines ["let p = Pair(left: 1_u64, right: 2_u64);", "work(a: &p);", "let e = p.left;", "let o = p.right;"])),
  ("run parameter's element", [("e", [2], 9), ("o", [3], 9), ("u", [4], 1)],
    program (runFn (["let x = &part^[0_u64];"] ++ loop 2 "i" ["set x^ = 9_u64;", "set x = &part^[1_u64];"])) (lines useRun)),
  ("run parameter sliced", [("e", [2], 9), ("o", [3], 9), ("u", [4], 1)],
    program (runFn (["let r = part;"] ++ loop 2 "i" ["set r^[0_u64] = 9_u64;", "if i == 0_u64 {", "  set r = &r^[1_u64..4_u64];", "}"])) (lines useRun)),
  ("run parameter sliced by its length", [("e", [2], 9), ("o", [3], 9), ("u", [4], 1)],
    program (runFn (["let r = part;"] ++ loop 2 "i" ["set r^[0_u64] = 9_u64;", "set r = &r^[1_u64..r^.len];"])) (lines useRun)),
  ("run parameter, two intervals", [("e", [2], 9), ("o", [3], 9), ("u", [4], 1)],
    program (runFn (["let r = &part^[0_u64..2_u64];"] ++ loop 2 "i" ["set r^[0_u64] = 9_u64;", "set r = &part^[1_u64..3_u64];"])) (lines useRun)),
  ("runs of two roots", [("e", [4], 9), ("o", [5], 1), ("u", [6], 2), ("t", [7], 9)],
    program bumpDecl (lines (arrs ++ ["let r = &v[0_u64..2_u64];"] ++ loop 2 "i" ["set r^[0_u64] = 9_u64;", "set r = &w[1_u64..3_u64];"] ++ readArrs))),
  ("length of a rebound run", [("z", [5], 3), ("e", [6], 1), ("t", [9], 2)],
    program bumpDecl (lines (arrs ++ ["let r = &v[0_u64..2_u64];", "let n = 0_u64;"] ++ loop 2 "i" ["set n = r^.len;", "set r = &w[1_u64..4_u64];"] ++ ["let z = r^.len;"] ++ readArrs))),
  ("empty run", [("e", [5], 1), ("s", [9], 9)],
    program bumpDecl (lines (arrs ++ ["let r = &v[0_u64..2_u64];"] ++ loop 2 "i" ["set r = &r^[1_u64..1_u64];", "set r = &v[2_u64..4_u64];"] ++ ["set r^[0_u64] = 9_u64;"] ++ readArrs ++ ["let s = v[2_u64];"]))),
  ("whole array rebound", [("e", [4], 9), ("o", [5], 1), ("u", [6], 2), ("t", [7], 9)],
    program bumpDecl (lines (arrs ++ ["let r = &v;"] ++ loop 2 "i" ["set r^[i] = 9_u64;", "set r = &w;"] ++ readArrs))),
  ("element of a rebound array", [("e", [4], 1), ("o", [5], 9), ("u", [6], 2), ("t", [7], 9)],
    program bumpDecl (lines (arrs ++ ["let r = &v;"] ++ loop 2 "i" ["let q = &r^[1_u64];", "set r = &w;", "bump(slot: q);"] ++ readArrs))),
  ("subscript changed after formation", [("e", [5], 9), ("o", [6], 1), ("u", [7], 2), ("t", [8], 9)],
    program bumpDecl (lines (arrs ++ ["let k = 0_u64;", "let x = &v[k];"] ++ loop 2 "i" ["set x^ = 9_u64;", "set k = 1_u64;", "set x = &w[k];", "set k = 0_u64;"] ++ readArrs))),
  ("swapped", [("e", [4], 1), ("o", [5], 2)],
    program pairDecl (lines (["let p = Pair(left: 1_u64, right: 2_u64);", "let x = &p.left;", "let y = &p.right;"] ++ loop 3 "i" ["let t = x;", "set x = y;", "set y = t;", "set x^ = i;"] ++
    ["let e = p.left;", "let o = p.right;"]))),
  ("body local, unused after", [("e", [4], 5)],
    program "" (lines (["let a = 1_u64;", "let x = &a;", "let y = &a;"] ++ loop 2 "i" ["let t = 2_u64;", "set x = &t;", "set x^ = 9_u64;", "set y^ = 5_u64;", "set y = &a;"] ++ ["let e = a;"]))),
  ("body local, bound back", [("e", [4], 7), ("o", [5], 7)],
    program "" (lines (["let a = 1_u64;", "let b = 2_u64;", "let x = &a;"] ++ loop 2 "i" ["let t = 2_u64;", "set x^ = 7_u64;", "set x = &t;", "set x^ = 9_u64;", "set x = &b;"] ++ ["let e = a;", "let o = b;"]))),
  ("outer body local, inner loop", [("e", [2], 9)],
    program "" (lines (["let a = 1_u64;"] ++ loop 2 "i" (["let t = 2_u64;", "let x = &a;"] ++ loop 2 "j" ["set x^ = 9_u64;", "set x = &t;"] ++ ["let s = t;"]) ++ ["let e = a;"]))),
  ("two loops in a row", [("e", [4], 9), ("o", [5], 9)],
    program pairDecl (lines (["let p = Pair(left: 1_u64, right: 2_u64);", "let x = &p.left;"] ++ loop 2 "i" ["set x = &p.right;"] ++ loop 2 "j" ["set x^ = 9_u64;", "set x = &p.left;"] ++
    ["let e = p.left;", "let o = p.right;"]))),
  ("whole pair replaced beside", [("e", [4], 9), ("o", [5], 1)],
    program pairDecl (lines (["let p = Pair(left: 1_u64, right: 2_u64);", "let q = Pair(left: 3_u64, right: 4_u64);", "let h = &p;"] ++
    loop 2 "i" ["set h^ = Pair(left: 9_u64, right: i);", "set h = &q;"] ++ ["let e = p.left;", "let o = q.right;"]))) ]

#eval show IO Unit from do
  let bad := others.flatMap fun (what, holds, text) =>
    problems what text ++ unfinished what text ++ holds.filterMap fun (x, pos, n) =>
      if endHolds text x pos n then none else some s!"{what}: {x} never holds {n}"
  unless bad.isEmpty do throw (IO.userError ("more references a loop rebinds:\n" ++ "\n".intercalate bad))

/-! ## Loop invariants through a rebound reference [STATE-5, REL-6] -/

/-- Whether every step is formed and the loop's invariant is derived at each
input of its header, where `x` enters the loop at `a` and leaves an iteration
at `b`. That `x^` may be read at all is owed beside it, which the stand-in
derivation decides for no reference, rebound or not, so it is left out. -/
private def invariantHolds (a b : Nat) (body : List String) : Option Bool :=
  (treeOf (program "" (lines ([s!"let a = {a}_u64;", s!"let b = {b}_u64;", "let x = &a;", "for (", "  i in 0_u64..2_u64,",
      "  invariant low: x^ <= 4_u64", ") {"] ++ lines body ++ ["}", "let e = a;"])))).map fun tree =>
    let c := symOf tree
    (unformedSteps c srcDerives (Kernel.statesOf c srcDerives)).isEmpty && c.table.all fun (q, i) => match i with
      | .header e acts h =>
        let own := h.batch.filter fun | .holds .. => true | _ => false
        let derived := fun (point : SPt × List (Act _)) (input : State _ → State _) =>
          (stateAt c srcDerives point.1).any fun st => own.all (srcDerives (input (st.applyAll point.2)))
        !own.isEmpty && derived (e, acts) (baseBatchState · h) &&
          !(SymCode.nextInputs c q).isEmpty && (SymCode.nextInputs c q).all (derived · (nextBatchState · h))
      | _ => true

#guard invariantHolds 1 2 ["set x = &b;"] == some true
-- Broken where the loop is entered, by the place it is rebound to, and by a
-- write to that place after the rebinding.
#guard invariantHolds 5 2 ["set x = &b;"] == some false
#guard invariantHolds 1 5 ["set x = &b;"] == some false
#guard invariantHolds 1 2 ["set x = &b;", "set b = 5_u64;"] == some false

/-! ## The join of two locations [REF-1]

The setting's arrays hold integers alone, so no program here reaches a prefix
that holds a subscript. -/

private def at_ (steps : List ShapeStep) (cover : Bool := false) : HeaderLoc := { root := "r", steps, cover }
private def fld (f : String) : ShapeStep := .place (.field f)
private def any_ : ShapeStep := .place (.index "*")

-- Two fields of the elements of one array share the prefix down to the element.
#guard joinLoc [at_ [fld "rows", any_, fld "left"]] (at_ [fld "rows", any_, fld "right"]) == [at_ [fld "rows", any_] true]
-- A place and one below it share the shorter one, in either order.
#guard joinLoc [at_ [fld "next"]] (at_ [fld "next", fld "next"]) == [at_ [fld "next"] true]
#guard joinLoc [at_ [fld "next", fld "next"]] (at_ [fld "next"]) == [at_ [fld "next"] true]
-- A prefix takes in what lies below it, never turns back into a shape, and
-- only shortens.
#guard joinLoc [at_ [fld "next"] true] (at_ [fld "next", fld "next"]) == [at_ [fld "next"] true]
#guard joinLoc [at_ [fld "next"] true] (at_ [fld "next"]) == [at_ [fld "next"] true]
#guard joinLoc [at_ [fld "next"] true] (at_ [fld "side"]) == [at_ [] true]
-- An incoming prefix makes a shape a prefix, and is a new root's description.
#guard joinLoc [at_ [fld "next"]] (at_ [fld "next"] true) == [at_ [fld "next"] true]
#guard joinLoc [at_ [fld "next"]] { root := "s", steps := [], cover := true } == [at_ [fld "next"], { root := "s", steps := [], cover := true }]

end DeclaredPlaces.ReboundReferencesTesting
