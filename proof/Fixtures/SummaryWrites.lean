import Fixtures.SelectedReferences
import Whitefoot.ReadBodies.SummaryWrites

/-! # A write inside a loop whose range is empty [STATE-5]

The loop has a syntactic path back to the header. Its call uses a holder
which can designate either field there. Removing just the call leaves
the rebinding in place but removes the change of the pair.
-/

namespace DeclaredPlaces.SummaryWrites

open Kernel

private def changes (limit : Nat) (call : Bool) : Option (List (List ChangedPlace)) := do
  let tree ← treeOf (program (pairDecl ++
    "fn mark(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 1_u64;\n}\n\n" ++
    "fn work(p: &Pair) -> made: u64 writes(p) {\n  let x = &p^.left;\n" ++
    "  for (i in 0_u64.." ++ toString limit ++ "_u64) {\n" ++
    (if call then "    mark(slot: x);\n" else "") ++
    "    set x = &p^.right;\n  }\n  return 3_u64;\n}\n\n")
    ["  let c = Pair(left: 1_u64, right: 2_u64);", "  work(p: &c);"])
  return (symOf tree).table.filterMap fun (p, into) =>
    match into with
    | .header _ _ h => if p.fn == "work" then some (h.placesOf (referentName "p")) else none
    | _ => none

private def check (limit : Nat) (call : Bool) (expected : List ChangedPlace) : IO Unit :=
  SelectedReferences.expectRun s!"summary for upper bound {limit}, call {call}"
    (fun xs : List (List ChangedPlace) => xs == [expected]) (match changes limit call with
      | some xs => .ok xs
      | none => .error "source did not parse")

#eval check 0 true [{ path := [] }]
#eval check 1 true [{ path := [] }]
#eval check 0 false []

-- Both kinds of write must stop at the shared field, neither changing
-- the enclosing record wholesale nor choosing just one of the two leaves.
private def nested (statement : String) : Except String (List (List ChangedPlace)) := do
  let some tree := treeOf (program (pairDecl ++
    "struct Crate {\n  pair: Pair;\n  spare: u64;\n}\n\n" ++
    "fn mark(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 1_u64;\n}\n\n" ++
    "fn work(p: &Crate) -> made: u64 writes(p.pair) {\n  let x = &p^.pair.left;\n" ++
    "  for (i in 0_u64..0_u64) {\n    " ++ statement ++
    "\n    set x = &p^.pair.right;\n  }\n  return 3_u64;\n}\n\n")
    ["  let pair = Pair(left: 1_u64, right: 2_u64);", "  let c = Crate(pair: pair, spare: 3_u64);", "  work(p: &c);"])
    | .error "nested source did not parse"
  return (symOf tree).table.filterMap fun (p, into) =>
    match into with
    | .header _ _ h => if p.fn == "work" then some (h.placesOf (referentName "p")) else none
    | _ => none

private def checkNested (statement : String) : IO Unit :=
  SelectedReferences.expectRun statement (fun xs : List (List ChangedPlace) =>
    xs == [[{ path := [.field "pair"] }]]) (nested statement)

#eval checkNested "mark(slot: x);"
#eval checkNested "set x^ = 9_u64;"

-- Keep the part after the unknown descendant separate from the anchor.
-- Only the subscript is widened, and the row is appended after the suffix.
private def covered : HeaderLoc :=
  { root := "p^", steps := [.place (.field "pair")], cover := true,
    suffix := [.place (.field "items"), .place (.index "i")] }

#guard covered.changed { path := [.field "value"] } ==
  some ("p^", { path := [.field "items", .index "*", .field "value"], above := some [.field "pair"] })
#guard covered.changed { path := [], selection := .measure "len" } ==
  some ("p^", { path := [.field "items", .index "*"], word := some "len", above := some [.field "pair"] })
#guard (covered.changed { path := [], selection := .measure "len", suffix := [.field "value"] }).isNone

-- The current binding alone decides whether the loop target survives.
-- The same anchor under another holder has a different cover identity.
private def anchor (holder : String) : Loc Nat :=
  .cover ⟨.refParam "p", []⟩ (4, holder) [] false

private def initial : AState Nat := ({} : AState Nat).bindRef "x" [anchor "x"]
private def rebound := initial.bindRef "x" [anchor "y"]
private def joined := initial.bindRef "x" [anchor "y", anchor "x"]
private def writePlace : RPlace Nat := ⟨.binding "x", [.deref, .field 1]⟩

-- A later same-name entry cannot rescue the first lookup.
private def shadowed : AState Nat := { holders := rebound.holders ++ initial.holders }
example : anchor "x" ∉ shadowed.targetsAtWrite "x" := by decide
example : anchor "x" ∉ rebound.targetsAtWrite "x" := by decide
example : (anchor "x").extend [.field 1] ∉ resolve rebound writePlace := by decide
example : resolve rebound writePlace = [(anchor "y").extend [.field 1]] := by decide
example : initial.holders ≠ joined.holders := by decide
example : (anchor "x").extend [.field 1] ∈ resolve joined writePlace := by
  exact AState.resolve_target (st := joined) (r := "x") (tail := [.field 1])
    (l := anchor "x") (by decide)
example : (initial.bindRef "y" []).targetsAtWrite "x" = [anchor "x"] := by decide

end DeclaredPlaces.SummaryWrites
