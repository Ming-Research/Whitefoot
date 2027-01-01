import Fixtures.Calls
import Fixtures.ReferentVersions

/-!
# A loop header's place below a known prefix and the row of its function

A reference a loop takes from one field to a field of another depth may refer
to any value at or below their longest common prefix [REF-1]. A write through
it contributes the nearest path a row can name above that [EFF-2], so an entry
for the prefix declares it and entries for the two written fields do not.
-/

namespace DeclaredHeaderWritesTesting

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def decls := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "struct Inner {\n  pair: Pair;\n}\n\nstruct Holder {\n  pair: Pair;\n  deep: Inner;\n}\n\n" ++
  "struct Outer {\n  holder: Holder;\n  other: u64;\n}\n\n"

private def cursor (row : String) := ReferentVersions.calling decls "w: &Outer" row
  ["let part = &w^.holder.pair;", "for (i in 0_u64..2_u64) {", "  set part^.left = i;",
   "  set part = &w^.holder.deep.pair;", "}", "return w^.holder.deep.pair.left;"]
  ["  let a = Pair(left: 5_u64, right: 6_u64);", "  let b = Inner(pair: a);",
   "  let c = Holder(pair: a, deep: b);", "  let o = Outer(holder: c, other: 7_u64);"] "w: &o"

private def holder : SPath := [.field "holder"]
private def below : ChangedPlace := { path := [.field "left"], above := some holder }
private def written : List RowRegion :=
  [{ path := [.field "holder", .field "deep", .field "pair", .field "left"] },
   { path := [.field "holder", .field "pair", .field "left"] }]

/-- The places the loop's header of `f` lists of the parameter, and whether
the function's row declares them, as written and with each other row. -/
private def seen (text : String) (rows : List (List RowRegion)) : Except String (List ChangedPlace × List Bool) := do
  let r ← followRun DeclaredPlaces.params text
  let [(e, acts, h)] := r.sym.table.filterMap (fun (q, into) => match into with
    | .header e acts h => if q.fn == "f" then some (e, acts, h) else none
    | _ => none) | throw "expected one loop"
  let some st := stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d)) e | throw "no state enters the loop"
  let entering := st.applyAll acts
  let places := h.writes.filterMap fun (root, c) => (entering.formal? root).map fun _ => c
  let declared := fun (row : List RowRegion) => h.partsDeclared
    { entering with known := entering.known.map fun (x, d) => (x, { d with writes := row }) }
  return (places, h.partsDeclared entering :: rows.map declared)

#eval show IO Unit from do
  let text := cursor "writes(w.holder)"
  let bad := DeclaredPlaces.unfinished "cursor" text ++ DeclaredPlaces.problems "cursor" text
  unless bad.isEmpty do throw (IO.userError (reprStr bad))
  unless endHolds text "e" [4] 1 do throw (IO.userError "the second write is not read")
  -- The whole referent, the prefix, the two written fields, a part of the
  -- prefix, another field.
  match seen text [[{ path := [] }], [{ path := holder }], written,
      [{ path := [.field "holder", .field "deep"] }], [{ path := [.field "other"] }]] with
  | .error why => throw (IO.userError why)
  | .ok got => unless got == ([below], [true, true, true, false, false, false]) do throw (IO.userError (reprStr got))

-- The compiler refuses this row too: the written path is not under it.
#eval show IO Unit from do
  let text := cursor "writes(w.holder.deep.pair.left), writes(w.holder.pair.left)"
  match seen text [[{ path := holder }]] with
  | .error why => throw (IO.userError why)
  | .ok got => unless got == ([below], [false, true]) do throw (IO.userError (reprStr got))
  if (DeclaredPlaces.unfinished "cursor" text).isEmpty then throw (IO.userError "the loop is formed")

/-! ## Entries beside a place below a known prefix -/

private def under (row : RowRegion) (c : ChangedPlace) : Bool := placesListed row.declaredPlaces [c]

-- A word below the prefix lies under the prefix's entry, not under the entry
-- of the prefix's own word.
#guard under { path := holder } { path := [], word := some "len", above := some holder }
#guard !under { path := holder, selection := .measure "len" } { path := [], word := some "len", above := some holder }
-- A prefix below the entry is under it, and one above it is not.
#guard under { path := holder } { below with above := some (holder ++ [.field "deep"]) }
#guard !under { path := holder } { below with above := some [] }
-- A run's entry covers what lies below one of its elements. It does not cover
-- a prefix known only as the storage the run lies in, as the compiler also
-- asks for the whole storage where a loop slices its own run.
#guard ["lo"].all fun x => [SRowSelection.interval x "hi", .segment x, .window "filled", .all].all fun sel =>
  under { path := [], selection := sel } { below with above := some [.index "*"] } &&
  !under { path := [], selection := sel } { path := [.index "*"], above := some [] }
#guard !under { path := [], selection := .page "k" } { path := [.index "*"], above := some [.field "pages"] }

end DeclaredHeaderWritesTesting
