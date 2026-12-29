import Whitefoot.SiteStates
import Fixtures.ReferentVersions
import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-! # A partial loop overlay beside a declared payload write (#2263) -/

namespace InactivePayload

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def sourceText (n : Nat) := ReferentVersions.calling
  (choiceDecl ++ "struct Bundle {\n  choice: Choice;\n  count: u64;\n}\n\n")
  "p: &Bundle" "reads(p.choice), writes(p.choice.Taken.spare), writes(p.count)"
  ["match p^.choice {", "  Missing() => {", "    let z = 1_u64;", "  }",
   "  Taken(amount: a, spare: b) => {", "    set p^.choice.Taken.spare = 5_u64;", "  }", "}",
   "for (i in 0_u64..2_u64) {", "  set p^.count = i;", "}", "return 1_u64;"]
  [s!"  let c = choose(count: {n}_u64);", "  let s = Bundle(choice: c, count: 4_u64);"] "p: &s"

/-- The physical cut is defined even when the current variant has no such child. -/
theorem missing (x : Owned) (e : RowEntry) (z : Place)
    (path : e.path.below = [0, 1])
    (empty : (x.at? [0]).map Owned.partCount = some 0) :
    ¬ StateProof.Reaches x (e.path.below) ∧
    Kernel.ReferentVersions.CutPath e (.ref z []) [0, 1] (z.below [0, 1]) := by
  refine ⟨?_, path.symm, rfl⟩
  rw [path]
  intro reaches
  obtain ⟨hp, t, ps, atChoice, lt⟩ := reaches [0] 1 (List.prefix_refl _)
  rw [atChoice] at empty
  have len : ps.length = 0 := Option.some.inj empty
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq len) (Nat.zero_le 1)) lt

private def inspectLoop (n : Nat) : Except String Unit := do
  let text := sourceText n
  let bad := DeclaredPlaces.problems "payload" text ++ DeclaredPlaces.unfinished "payload" text
  unless bad.isEmpty do throw (reprStr bad)
  let r ← followRun DeclaredPlaces.params text
  let some fn := r.src.fn? "f" | throw "missing f"
  -- FragmentRelations records non-field writes as whole. Read the actual
  -- declaration independently and resolve both steps in the declared types.
  let some decl := r.src.fnDecl? "f" | throw "missing declaration"
  let paths := ((Kernel.rowEntries decl).filter fun e => e.writes && e.param == "p").map
    fun e => (e.steps.flatMap (·.tokens)).map (·.text)
  unless paths == [[".", "choice", ".", "Taken", ".", "spare"], [".", "count"]] do
    throw s!"unexpected declared paths {repr paths}"
  let some (0, ty) := r.d.field (.named ["Bundle"]) "choice" | throw "choice index"
  let some (1, _) := r.d.payloadField ty "Taken" "spare" | throw "payload index"
  let some (1, _) := r.d.field (.named ["Bundle"]) "count" | throw "count index"
  let mut first : Option Owned := none
  let mut counts : List (Option Owned) := []
  for (k, i) in r.carries.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != "f" then continue
    let some (later, g) := (r.carries.drop (i + 1)).findSome? (fun next =>
      (atPoint next.prev).bind fun g => if g.act == f.act then some (next, g) else none) | continue
    for edge in symEdgesOf r.prm r.params r.src fn f.point do
      if edge.dst != g.point then continue
      for passed in edge.passed do
        let .header pos := passed | continue
        let q : SPt := { fn := "f", pos, tag := "header" }
        let .header _ _ h := SymCode.into r.sym q | throw "missing header"
        unless h.overlayRoots.contains "p^" && !(h.placesOf "p^").any ChangedPlace.whole do
          throw "expected a partial overlay"
        let st ← r.stateOf f
        let (_, before, b, _) ← ReferentVersions.cuts (recorded (d := r.d)) "loop"
          (r.value later g) st (r.read k f) (r.value k f) edge.acts
        let some d := before.formal? "p^" | throw "missing p"
        if d.mode.isSome then throw "unexpected range"
        let some (.ref z _) := b.capture d | throw "missing capture"
        let some x := ownedAt b.store z | throw "missing Bundle"
        let some c := x.at? [0] | throw "missing choice"
        unless x.partCount == 2 && c.partCount == (if n == 0 then 0 else 2) &&
            (x.at? [0, 1]).isSome == (n != 0) do throw "unexpected payload layout"
        let old := first.getD x
        first := some old
        let overlay := headerOverlay (tracedOf r.d) false old x (.named ["Bundle"]) (h.placesOf "p^")
        unless overlay == x && old.at? [0] == x.at? [0] do throw "unexpected overlay"
        counts := counts ++ [x.at? [1]]
  unless counts.length == 3 && counts.all (·.isSome) && counts.eraseDups.length == 3 do
    throw "expected entry and two count changes"

#eval show IO Unit from do
  for n in [0, 6] do
    if let .error why := inspectLoop n then throw (IO.userError s!"choice {n}: {why}")

end InactivePayload
