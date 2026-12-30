import Fixtures.ReferentVersions
import Whitefoot.DescribeProof.ReferentVersions.HeaderInputs

/-! # A rebound reference joined under a loop invariant (#2263) -/

namespace HeaderJoinPaths

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def sourceText (limit : Nat) := ReferentVersions.calling pairDecl
  "p: &Pair, q: &Pair" "writes(p.left), writes(q.right)"
  ["let k = 0_u64;", "for (", "  i in 0_u64..2_u64,", "  invariant small: k <= 1_u64", ") {",
   "  let r = &p^.left;", "  if k > " ++ toString limit ++ "_u64 {", "    set r = &q^.right;",
   "  }", "  set r^ = i;", "  set k = 1_u64;", "}", "return p^.left;"]
  ReferentVersions.pair "p: &s, q: &t"

/-- Compare the input after the same actions in the last summary
round and at the program point with the invariant published. -/
private def inspect (limit : Nat) : Except String Unit := do
  let text := sourceText limit
  let bad := DeclaredPlaces.unfinished "join" text ++ DeclaredPlaces.problems "join" text
  unless bad.isEmpty do throw (reprStr bad)
  let r ← followRun DeclaredPlaces.params text
  unless endHolds text "e" [2] (if limit == 0 then 0 else 1) do throw "unexpected returned field"
  let some f := r.src.fn? "f" | throw "missing f"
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
  let some a := (c.statesWith hs).lookup input.1 | throw "missing temporary input"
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
  unless left.all (fun l => right.any fun other => other.root == l.root && other.storage == l.storage) do
    throw s!"limit {limit}, temporary {repr left}, final {repr right}"

#eval show IO Unit from do
  for limit in [0, 1] do
    if let .error why := inspect limit then throw (IO.userError why)

end HeaderJoinPaths
