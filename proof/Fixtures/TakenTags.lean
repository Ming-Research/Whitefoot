import Fixtures.PlacePremises

/-!
# The tags above a place that a projection or a slice takes, along real runs

`PartsTagged` (`DescribeProof/Expressions/PlacePremises.lean`) says that the version of a
parameter's referent has the tags of the store above the place that a projection or a slice
takes through a reference. Here it is decided at each such act of the programs' runs: where
the parameter's binding is given another reference first, below the payload of an enum, also
of one the function has just written, and for an interval with no element.

The control gives the outermost value in the store another tag. It is found wherever that
value is strictly above the place, and in no other case.
-/

namespace TakenTags

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences DescribeProof PlacePremises

variable {d : TypeDecls}

/-- The reference and the path an act takes a place by (`TakesBelow`), with the act's kind. -/
def taken? : Act (tracedOf d) → Option (String × String × SPath)
  | .refPart _ ref path _ => some ("part", ref, path)
  | .slice _ _ ref .. => some ("slice", ref, [])
  | _ => none

/-- The arrival with another tag on the outermost value above the place. -/
def retagged (a : ArrivalAt (tracedOf d)) (p : Place) : Except String (ArrivalAt (tracedOf d)) :=
  match a.store.root? p.root with
  | some (.owned (.agg heap tag parts)) =>
    .ok { a with store := a.store.setRoot p.root (some (.owned (.agg heap (tag + 1) parts))) }
  | _ => .error "no value with a tag above the place"

/-- What is taken, whether below a parameter's referent, and how many steps below the
outermost value. An act whose reference leads nowhere, or whose tags differ, is an error. -/
def takenIn (text : String) : Except String (List (String × Bool × Nat)) := do
  let ⟨d, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let σ := tracedOf d
  let found ← cuts.mapM fun c => show Except String (Option (String × Bool × Nat)) from do
    let some (kind, ref, path) := taken? c.act | return none
    let some t := c.target? | throw s!"no selected target of {ref}"
    let some p := throughPlace σ c.st c.v c.a.store ref t path | throw s!"{ref} leads nowhere"
    let agree := fun a => tagsAlike σ c.st c.v a t.root (some (.ref p []))
    unless agree c.a do throw s!"other tags above what {kind} takes of {ref}"
    let formal := (c.st.formal? t.root).isSome
    let other ← retagged c.a p
    unless agree other == !(formal && !p.path.isEmpty) do throw s!"the control at {ref}"
    if let .slice name .. := c.act then
      let after := c.st.perform c.act
      let made := contentIn (evalAll σ c.next after) (after.canon name)
      unless isRun made && runInVersion σ c.st c.v c.a t.root made do throw s!"no such run of {ref}"
    return some (kind, formal, p.path.length)
  return found.filterMap id

/-! ## The programs -/

def filled (x value : String) : String := s!"let {x} = array_filled::<u64, 3>(value: {value}_u64);"

/-- The parameter is given a local value where `i` is zero, and a part of what it then
refers to is taken. The calls take both ways. -/
def reassigned (interval : String) : String := program ("struct Boxed {\n  cells: Array<u64, 3>;\n}\n\n" ++
  "fn sample(p: &Boxed, i: u64) -> n: u64 reads(p) {\n  " ++ filled "c" "5" ++ "\n  let z = Boxed(cells: c);\n" ++
  "  if i == 0_u64 {\n    set p = &z;\n  }\n" ++ s!"  let b = p^.cells[{interval}].len;\n  return b;\n}\n\n")
  ["  " ++ filled "v" "1", "  let w = Boxed(cells: v);", "  let x = sample(p: &w, i: 1_u64);",
   "  let y = sample(p: &w, i: 0_u64);"]

/-- The same of a parameter that refers to the array itself. -/
def whole : String := program ("fn sample(p: &Array<u64, 3>, i: u64) -> n: u64 reads(p) {\n  " ++ filled "z" "5" ++
  "\n  if i == 0_u64 {\n    set p = &z;\n  }\n  let b = p^[1_u64..3_u64].len;\n  return b;\n}\n\n")
  ["  " ++ filled "v" "1", "  let x = sample(p: &v, i: 1_u64);"]

/-- A slice of the payload of the enum a parameter refers to, through a reference that one
branch gives a local array. The function can write the enum first, which gives it its variant. -/
def payload (written : Bool) (interval : String) : String :=
  program ("enum Crate {\n  Bare();\n  Full(cells: Array<u64, 3>, rank: u64);\n}\n\n" ++
    "fn sample(p: &Crate, i: u64) -> n: u64 " ++ (if written then "writes(p)" else "reads(p)") ++ " {\n  " ++
    filled "z" "5" ++ "\n  let n = 0_u64;\n" ++
    (if written then "  set p^ = Full(cells: z, rank: 2_u64);\n" else "") ++
    "  match p^ {\n    Bare() => {\n    }\n    Full(cells: c, rank: k) => {\n      let r = c;\n" ++
    "      if i == 0_u64 {\n        set r = &z;\n      }\n" ++
    s!"      set n = r^[{interval}].len;\n    }\n  }\n  return n;\n}\n\n")
  (["  " ++ filled "v" "1"] ++
    (if written then ["  let w = Bare();"] else ["  let w = Full(cells: v, rank: 1_u64);"]) ++
    ["  let x = sample(p: &w, i: 1_u64);"])

/-! ## What is found -/

def boxed : List (String × Bool × Nat) := [("part", true, 1), ("slice", true, 1), ("part", false, 1), ("slice", false, 1)]

#eval expectRun "a parameter given another reference" (· == boxed) (takenIn (reassigned "1_u64..3_u64"))
#eval expectRun "the same with no element" (· == boxed) (takenIn (reassigned "1_u64..1_u64"))
#eval expectRun "a whole array" (· == [("slice", true, 0)]) (takenIn whole)
#eval expectRun "a payload" (· == [("slice", true, 1)]) (takenIn (payload false "1_u64..3_u64"))
#eval expectRun "a payload with no element" (· == [("slice", true, 1)]) (takenIn (payload false "2_u64..2_u64"))
#eval expectRun "a payload just written" (· == [("slice", true, 1)]) (takenIn (payload true "1_u64..3_u64"))

end TakenTags
