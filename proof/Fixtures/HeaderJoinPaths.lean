import Fixtures.Calls
import Fixtures.ReferentVersions
import Whitefoot.WriteActs

/-! # A rebound reference joined under a loop invariant (#2263) -/

namespace HeaderJoinPaths

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def sourceText (limit : Nat) := ReferentVersions.calling pairDecl
  "p: &Pair, q: &Pair" "writes(p.left), writes(q.right)"
  ["let k = 0_u64;", "for (", "  i in 0_u64..2_u64,", "  invariant small: k <= 1_u64", ") {",
   "  let r = &p^.left;", "  if k > " ++ toString limit ++ "_u64 {", "    set r = &q^.right;",
   "  }", "  set r^ = i;", "  set k = 1_u64;", "}", "return p^.left;"]
  ReferentVersions.pair "p: &s, q: &t"

/-- Whether every listed place of a parameter's referent is at or below a
place the function declares to write. The widened offsets of STATE-5 are used
on both sides. This is evaluated here only and is not part of acceptance. -/
private def listedDeclared (formal? : String → Option FormalReads) (writes : List (String × ChangedPlace)) : Bool :=
  writes.all fun w => match formal? w.1 with
    | some d => placesListed (d.writes.filterMap (·.changed [])) [w.2]
    | none => true

/-- Compare the input after the same actions in the last summary
round and at the program point with the invariant published. -/
private def inspect (limit : Nat) : Except String Unit := do
  let text := sourceText limit
  let bad := DeclaredPlaces.unfinished "join" text ++ DeclaredPlaces.problems "join" text
  unless bad.isEmpty do throw (reprStr bad)
  let r ← followRun DeclaredPlaces.params text
  unless endHolds text "e" [2] (if limit == 0 then 0 else 1) do throw "unexpected returned field"
  let some f := r.src.fn? "f" | throw "missing f"
  let some decl := r.src.fnDecl? "f" | throw "missing declaration"
  let tokens := [("p", [".", "left"]), ("q", [".", "right"])]
  unless writtenEffects decl "writes" == tokens &&
      ((tracedOf r.d).rowWrites "f").map (fun w => (w.1, w.2.rowTokens)) ==
        tokens.map (fun w => (w.1, some w.2)) do throw "wrong declaration"
  let c := buildFn r.prm r.params r.src f []
  let [(point, opened)] := c.headers | throw "expected one loop"
  unless opened.holders.isEmpty do throw "r must be local to the body"
  let start := [(point, opened.header fun _ _ _ => none)]
  let some hs := FnCode.settle.go c start 1 1 [] | throw "no final round"
  let some result := c.settle (stepBound f) | throw "no settled header"
  let some h := result.lookup point | throw "missing loop"
  let [.through input ref row] := opened.written.filter (fun
    | .through .. => true
    | _ => false) | throw "expected one indirect assignment"
  let states := c.statesWith hs
  let finalStates := Kernel.statesOf r.sym (ObligationProblem.derives (σ := tracedOf r.d))
  let .join _ _ arms := SymCode.into r.sym input.1 | throw "assignment must follow the join"
  let omitted := fun (table : List (SPt × State (tracedOf r.d))) => arms.filter fun (p, acts) =>
    ((table.lookup p).map (·.applyAll acts)).any (basisContradictory _)
  unless arms.length == 2 && (omitted states).isEmpty &&
      (omitted finalStates).length == limit do throw "unexpected contradictory arms"
  let some a := states.lookup input.1 | throw "missing temporary input"
  let some b := stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d)) input.1 |
    throw "missing program input"
  let temp := a.applyAll input.2
  let actual := b.applyAll input.2
  let left := FnCode.locations hs temp (temp.canon ref)
  let right := FnCode.locations result actual (actual.canon ref)
  let some writes := left.mapM (·.changed row) | throw "unknown temporary path"
  unless writes.all (fun w => h.writes.contains w) do throw "lost a header write"
  let expected : List (String × SPath) := [("p^", [.field "left"]), ("q^", [.field "right"])]
  unless (left.map fun l => (l.root, l.storage)).eraseDups.length == 2 &&
      expected.all (fun p => left.any fun l => (l.root, l.storage) == p) do
    throw s!"unexpected temporary paths {repr left}"
  for (root, path) in expected do
    unless h.placesOf root == [{ path }] do throw s!"wrong overlay for {root}"
  -- The declaration covers the discarded target too. Dropping either
  -- region leaves a listed place with no declaration.
  let without := fun (path : SPath) root => (temp.formal? root).map fun d =>
    { d with writes := d.writes.filter (·.path != path) }
  unless expected.all (fun p => (temp.formal? p.1).isSome) do throw "the roots must be parameters' referents"
  unless listedDeclared temp.formal? h.writes &&
      expected.all (fun p => !listedDeclared (without p.2) h.writes) do
    throw "unexpected comparison of the header writes with the declaration"
  -- The original implication failed with limit 1. Pin down both the
  -- missing location and the resulting difference in the listing check.
  let retained := left.all (fun l => right.any fun other => other.root == l.root && other.storage == l.storage)
  let both : List CodePath := [⟨.refParam "p", [.field "left"]⟩, ⟨.refParam "q", [.field "right"]⟩]
  unless temp.writtenListed ref row.path both && actual.writtenListed ref row.path both &&
      !temp.writtenListed ref row.path (both.take 1) &&
      actual.writtenListed ref row.path (both.take 1) == (limit == 1) do
    throw "unexpected path listing"
  unless retained == (limit == 0) &&
      (right.map fun l => (l.root, l.storage)).eraseDups.length == 2 - limit &&
      right.any (fun l => l.root == "p^" && l.storage == [.field "left"]) do
    throw s!"limit {limit}, temporary {repr left}, final {repr right}"

#eval show IO Unit from do
  for limit in [0, 1] do
    if let .error why := inspect limit then throw (IO.userError why)

end HeaderJoinPaths

namespace HeaderJoinPaths

open Kernel Probe.Calls

private def leftWrite : PathAccess := ⟨true, ⟨.refParam "p", [.field "left"]⟩⟩
private def rightWrite : PathAccess := ⟨true, ⟨.refParam "q", [.field "right"]⟩⟩
private def leftEntry := ent .writes "p" [.field "left"]
private def rightEntry := ent .writes "q" [.field "right"]
private def effects (row : EffRow) (writes : List PathAccess) :=
  eff2Check [] (bnd [refP "p", refP "q"] row) (oneNode writes)

-- Vary the structural contribution and the declaration independently.
#guard effects [leftEntry, rightEntry] [leftWrite, rightWrite] == none
#guard effects [leftEntry, rightEntry] [leftWrite] == some (.unexhibited rightEntry)
#guard effects [leftEntry] [leftWrite, rightWrite] == some (.undeclared rightWrite)
#guard effects [leftEntry, ent .writes "q" [.field "left"]] [leftWrite, rightWrite] ==
  some (.undeclared rightWrite)

end HeaderJoinPaths
