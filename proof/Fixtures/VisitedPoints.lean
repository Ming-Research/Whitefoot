import Fixtures.SelectedReferences
import Whitefoot.DescribeProof.VisitedPoints

/-!
# The earlier visits of a loop's header, along real runs

`Since` (`Whitefoot/DescribeProof/VisitedPoints.lean`) asks that each point
left from an earlier visit of a header on keeps the nodes of the state on
entering the loop. Here the points that `main` passes in a run are listed,
those where no machine stands among them, and at each edge back to a header
the condition is decided of every earlier visit. The nearest one always meets
it. Of an inner loop, a visit in the outer loop's iteration before does not:
the outer header keeps only what was there before the outer loop.
-/

namespace VisitedPoints

open Kernel Fixture DeclaredPlaces StatementInstances SelectedReferences

/-- The ways from `p` to `q` through points where no machine stands, each
without `p`. -/
def waysTo {σ : StateSetting} (c : SrcCode σ) (p : SPt) : Nat → SPt → List (List SPt)
  | 0, _ => []
  | n + 1, q =>
    (((SymCode.into c q).incoming ++ (SymCode.nextInputs c q).map (·.1)).eraseDups).flatMap fun r =>
      if r == p then [[q]] else if r.tag.isEmpty then [] else (waysTo c p n r).map (· ++ [q])

/-- The points `main` passes, in order. -/
def passed (r : Followed) : Except String (List SPt) := do
  let ms := r.carries.map (·.prev)
  let some f := ms.head?.bind atPoint | .error "no first point"
  let arrived := (ms.zip (ms.drop 1)).flatMap fun ((m, m') : Machine SourcePt × Machine SourcePt) =>
    ((stepArrivals m m').filter (·.frame.point.fn == "main")).map fun a => SPt.of a.frame.point
  let points := SPt.of f.point :: arrived
  let ways ← (points.zip (points.drop 1)).mapM fun ((p, q) : SPt × SPt) =>
    match waysTo r.sym p 12 q with
    | [way] => Except.ok way
    | ways => .error s!"{ways.length} ways from {repr p} to {repr q}"
  return SPt.of f.point :: ways.flatten

/-- An edge back to a header, with whether each earlier visit of the header,
the nearest first, meets the condition. -/
structure Returned where
  pos : SPos
  visits : List Bool
  deriving Repr

def hasNodes {σ : StateSetting} [DecidableEq σ.Ty] (E st : State σ) : Bool :=
  E.nodes.all fun n => st.nodes.any fun m => decide (m.name = n.name ∧ m.kind = n.kind)

def returns (prm : RowParams) (text : String) : Except String (List Returned) := do
  let r ← followRun prm text
  let points := (← passed r).toArray
  let state := stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d))
  let entering := fun (q : SPt) => match SymCode.into r.sym q with
    | .header e eacts _ => (state e).map (·.applyAll eacts)
    | _ => none
  -- The state on entering, where the edge from the point listed there goes back to a header.
  let back := fun (i : Nat) => do
    let p ← points[i]?
    let q ← points[i + 1]?
    if (SymCode.nextInputs r.sym q).any (·.1 == p) then entering q else none
  let holds := fun (E : State (tracedOf r.d)) (i : Nat) =>
    ((points[i]?).bind state).any (hasNodes E) && (back i).all (hasNodes E)
  return (List.range points.size).filterMap fun i => do
    let E ← back i
    let q ← points[i + 1]?
    let earlier := (List.range (i + 1)).reverse.filter fun j => points[j]? == some q
    return { pos := q.pos, visits := earlier.map fun j => ((List.range (i + 1)).drop j).all (holds E) }

def nested : String := program ""
  ["  let k = 1_u64;", "  for (i in 0_u64..2_u64) {", "    let a = k;", "    for (j in 0_u64..2_u64) {",
   "      let b = a;", "    }", "    let c = k;", "  }", "  let e = k;"]

private def fourDecl : String := "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"

/-- A loop after a conditional, one of whose arms calls `four`, and that arm
is taken or not. No arrival settles the call's result where it is not. -/
def afterArm (taken : Bool) : String := program fourDecl
  ["  let k = 1_u64;", "  let z = four();", s!"  if z == {if taken then "5" else "4"}_u64 \{", "    set k = 2_u64;", "  } else {",
   "    set k = four();", "  }", "  for (i in 0_u64..2_u64) {", "    let b = k;", "  }", "  let e = k;"]

/-- Of each loop, by its position, the visits at each of its edges back. -/
def at_ (pos : SPos) (found : List Returned) : List (List Bool) :=
  (found.filter (·.pos == pos)).map (·.visits)

#eval expectRun "nested" (fun found =>
    at_ [1] found == [[true], [true, true]] &&
    at_ [1, 0, 1] found ==
      [[true], [true, true], [true, false, false, false], [true, true, false, false, false]])
  (returns DeclaredPlaces.params nested)
#eval expectRun "the skipped arm" (fun found => at_ [3] found == [[true], [true, true]])
  (returns DeclaredPlaces.params (afterArm false))
#eval expectRun "the taken arm" (fun found => at_ [3] found == [[true], [true, true]])
  (returns DeclaredPlaces.params (afterArm true))

#print axioms DescribeProof.walked_back
#print axioms DescribeProof.carried_forward
#print axioms DescribeProof.traced_walked
#print axioms DescribeProof.leg_traced

end VisitedPoints
