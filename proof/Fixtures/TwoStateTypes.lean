import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipCounterexamples

/-!
# Programs that create objects of two state types (#1943)

`bothTypes` creates a `Shared<u64>` and a `Shared<Outer>` and begins a
statement on each. In `branchTypes` the root context reads a flag that a
started context may have set, and creates an object of the one type or of the
other: the object has the same identity, origin and count, on both branches,
and which type it has depends on the path. No list of types fixed for each object
fits either program: the walk judges each begin against the creations on its
own path (`Created`, `WalkRealizes.lean`), and accepts both.
-/

namespace OwnFixture

open Kernel

/-- An `Outer`. -/
def outerValue : Owned := strct [strct [u 1], u 2]

/-- The body that creates both. -/
def bothMain : Body T :=
  { locals := [("h", "Shared", .own), ("k", "Shared<Outer>", .own), ("v", "u64", .ref), ("w", "Outer", .ref)]
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.share "k" (.leaf (lit outerValue)) "Outer"] [2],
      nd [.atomicBegin "v" (B "h") []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.atomicBegin "w" (B "k") []] [6],
      nd [.atomicEnd "w"] [7],
      nd [.scopeExit [["w"]]] [8],
      nd [.scopeExit [["h", "k"]]] [9],
      nd [retStatus 0] []] }

def bothTypes : Lowered :=
  { prog := [bothMain], ins := [(0, lit% (analyzeBody cells (noFacts 0) bothMain).pass.ins)] }

/-- The root context's body. Nodes 9 to 13 are the branch of the `u64`
object, nodes 14 to 18 the branch of the `Outer` object. Each branch leaves
every scope at once and returns, so that a path is short after the branch. -/
def branchMain : Body T :=
  { locals := [("h", "Shared<bool>", .own), ("g", "Shared<bool>", .own), ("p", "Shared<bool>", .own),
      ("c", "bool", .own), ("v", "bool", .ref), ("a", "Shared", .own), ("x", "u64", .ref),
      ("b", "Shared<Outer>", .own), ("y", "Outer", .ref)]
    nodes := [
      nd [.share "h" (.leaf (lit (bool false))) "bool"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.start 1 [mv (B "g")] (some "p")] [3],
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.init "c" (.leaf (bare (via "v")))] [5],
      nd [.atomicEnd "v"] [6],
      nd [.scopeExit [["v"]]] [7],
      nd [.joinOne "p"] [8],
      nd [.branch (B "c")] [9, 14],
      nd [.share "a" (.leaf (lit (u 0))) "u64"] [10],
      nd [.atomicBegin "x" (B "a") []] [11],
      nd [.atomicEnd "x"] [12],
      nd [.scopeExit [["x"], ["a"], ["h", "g", "p", "c"]]] [13],
      nd [retStatus 0] [],
      nd [.share "b" (.leaf (lit outerValue)) "Outer"] [15],
      nd [.atomicBegin "y" (B "b") []] [16],
      nd [.atomicEnd "y"] [17],
      nd [.scopeExit [["y"], ["b"], ["h", "g", "p", "c"]]] [18],
      nd [retStatus 0] []] }

/-- The started context sets the flag and returns its handle, so that it
releases nothing while the root context runs beside it. -/
def branchSet : Body T :=
  { params := [("cell", "Shared<bool>", .own)], locals := [("w", "bool", .ref)], result := some "Shared<bool>"
    nodes := [
      nd [.atomicBegin "w" (B "cell") []] [1],
      nd [.assign (via "w") (.leaf (lit (bool true))), .scopeExit []] [2],
      nd [.atomicEnd "w"] [3],
      nd [.scopeExit [["w"]]] [4],
      nd [.ret (some (.leaf (mv (B "cell")))) none] []] }

def branchTypes : Lowered :=
  { prog := [branchMain, branchSet],
    ins := [(0, lit% (analyzeBody cells (noFacts 0) branchMain).pass.ins),
      (1, lit% (analyzeBody cells (noFacts 1) branchSet).pass.ins)] }

/-- The object the branch creates. -/
def branchObject : ObjId := ([], 1)

#eval expectNone "both types" (walksClean "both types" bothTypes)
#eval expectNone "types by branch" (walksClean "types by branch" branchTypes)
#guard bothTypes.insAgree && branchTypes.insAgree
#guard [bothTypes, branchTypes].all fun L =>
  staticPremises cells L.pr L.prog && noReboundHolders cells L.pr L.prog

/-- The walk that carries the creations of its path. -/
private def typedWalk (L : Lowered) (n : Nat) (a : Created T) (m : Machine Pt) : Bool :=
  walk L ({} : Env).unordered (realizedTest L) (createdAlong L) typedEnd n a m

#guard typedWalk bothTypes 19 (createdStart bothTypes) (Machine.start bothTypes)
#guard typedWalk branchTypes 60 (createdStart branchTypes) (Machine.start branchTypes)

/-- The machines a walk visits, and the least number of steps it needs. -/
private partial def size (L : Lowered) (m : Machine Pt) : Nat × Nat :=
  (nextMachines L ({} : Env).unordered m).foldl (fun (n, d) m' =>
    let (k, e) := size L m'
    (n + k, max d (e + 1))) (1, 1)

#eval size branchTypes (Machine.start branchTypes)
-- For each depth: the paths there, and the machines of the largest subtree and of all.
#eval (List.range 24).map fun d =>
  let ps := pathsAt branchTypes ({} : Env).unordered d (Machine.start branchTypes)
  let ns := ps.map fun p =>
    ((carriedAt branchTypes ({} : Env).unordered (fun _ _ => ()) p () (Machine.start branchTypes)).map
      fun (_, m) => (size branchTypes m).1).getD 0
  (d, ps.length, ns.foldl max 0, ns.sum)

/-- The machines, along every path from `m`, where a next step first begins on
the object the branch creates, each with the value carried to it. -/
private partial def atBranchBegin (a : Created T) (m : Machine Pt) : List (Created T × Machine Pt) :=
  if m.strands.any fun st => (beginCapture branchTypes m st).any (·.2.2 == branchObject) then [(a, m)]
  else (nextMachines branchTypes ({} : Env).unordered m).flatMap fun m' =>
    atBranchBegin (createdAlong branchTypes a m') m'

private def branchBegins : List (Created T × Machine Pt) :=
  atBranchBegin (createdStart branchTypes) (Machine.start branchTypes)

-- Both types reach a begin on the one object, each on paths of its own.
#guard ["u64", "Outer"].all fun t => branchBegins.any fun (a, _) =>
  (a.made.filter (·.1 == branchObject)).map (·.2) == [t]
-- From each such begin the walk is true with the creations of its path, and
-- false with none, or with the other branch's.
#guard branchBegins.all fun (a, m) => typedWalk branchTypes 60 a m
#guard branchBegins.all fun (_, m) => !typedWalk branchTypes 60 (createdAlong branchTypes {} m) m
#guard branchBegins.all fun (a, m) =>
  let other := a.made.map fun (o, t) => (o, if o != branchObject then t else if t == "u64" then "Outer" else "u64")
  !typedWalk branchTypes 60 (createdAlong branchTypes { made := other } m) m

/-! ## The first program realizes -/

theorem bothTypes_walk :
    walk bothTypes ({} : Env).unordered (realizedTest bothTypes) (createdAlong bothTypes) typedEnd 19
      (createdStart bothTypes) (Machine.start bothTypes) = true := by
  decide +kernel

/-- The program that creates objects of two types realizes its program under
every environment. -/
theorem bothTypes_realizes (env : Env) :
    RealizesProgram bothTypes env cells bothTypes.pr bothTypes.prog (fun p => some p)
      (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (lowering_creationsWalkTheirType bothTypes rfl) cells_lawful
    (by decide +kernel) (insOf_eq bothTypes (by decide +kernel)) bothTypes_walk
    (realizedTest_parts bothTypes) typedEnd_ok (realizedTest_live bothTypes) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- Every machine it reaches meets the premises of the statements about
runs. -/
theorem bothTypes_premises (env : Env) (m : Machine Pt)
    (hr : Reaches bothTypes env (Machine.start bothTypes) m) :
    RunPremises bothTypes env cells bothTypes.pr bothTypes.prog (fun p => some p)
      (fun _ _ => Sym.own) m :=
  runPremises_of_walk bothTypes_realizes bothTypes_walk (realizedTest_parts bothTypes)
    typedEnd_raceFree (fun _ _ _ => rfl) (by decide +kernel) env m hr

end OwnFixture
