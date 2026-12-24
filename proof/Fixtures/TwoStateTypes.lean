import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipCounterexamples

/-!
# Programs that create objects of two state types (#1943)

`bothTypes` creates a `Shared<u64>` and a `Shared<Outer>` and begins a
statement on each. In `branchTypes` the root context reads a flag that a
started context may have set, and creates an object of the one type or of the
other: the object has the same identity, origin and count, on both branches,
and which type it has depends on the path. A walk that checks each begin
against a list of types fixed for its object accepts neither.
-/

namespace OwnFixture

open Kernel

/-- An `Outer`. -/
def outerValue : Owned := strct [strct [u 1], u 2]

def bothTypes : Lowered :=
  let main : Body T := {
    locals := [("h", "Shared", .own), ("k", "Shared<Outer>", .own), ("v", "u64", .ref), ("w", "Outer", .ref)]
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
  { prog := [main], ins := [(0, (analyzeBody cells (noFacts 0) main).pass.ins)] }

/-- The root context's body. Nodes 9 to 13 are the branch of the `u64`
object, nodes 14 to 18 the branch of the `Outer` object. -/
def branchMain : Body T :=
  { locals := [("h", "Shared<bool>", .own), ("g", "Shared<bool>", .own), ("p", "unit", .own),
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
      nd [.scopeExit [["x"]]] [13],
      nd [.scopeExit [["a"]]] [19],
      nd [.share "b" (.leaf (lit outerValue)) "Outer"] [15],
      nd [.atomicBegin "y" (B "b") []] [16],
      nd [.atomicEnd "y"] [17],
      nd [.scopeExit [["y"]]] [18],
      nd [.scopeExit [["b"]]] [19],
      nd [.scopeExit [["h", "g", "p", "c"]]] [20],
      nd [retStatus 0] []] }

/-- The started context sets the flag. -/
def branchSet : Body T :=
  { params := [("cell", "Shared<bool>", .own)], locals := [("w", "bool", .ref)], result := some "unit"
    nodes := [
      nd [.atomicBegin "w" (B "cell") []] [1],
      nd [.assign (via "w") (.leaf (lit (bool true))), .scopeExit []] [2],
      nd [.atomicEnd "w"] [3],
      nd [.scopeExit [["w"]]] [4],
      nd [.scopeExit [["cell"]]] [5],
      nd [retUnit] []] }

def branchTypes : Lowered :=
  { prog := [branchMain, branchSet],
    ins := [(0, (analyzeBody cells (noFacts 0) branchMain).pass.ins),
      (1, (analyzeBody cells (noFacts 1) branchSet).pass.ins)] }

/-- The object the branch creates. -/
def branchObject : ObjId := ([], 1)

#eval expectNone "both types" (walksClean "both types" bothTypes)
#eval expectNone "types by branch" (walksClean "types by branch" branchTypes)
#guard bothTypes.insAgree && branchTypes.insAgree
#guard [bothTypes, branchTypes].all fun L =>
  staticPremises cells L.pr L.prog && noReboundHolders cells L.pr L.prog

/-- The walk with the types of each object fixed. -/
private def fixedWalk (L : Lowered) (types : ObjId → List T) : Bool :=
  walk L ({} : Env).unordered (fun m =>
      envFree L m && m.record && statementObjectsLiveB m &&
        realizedAt L cells L.prog L.pr (fun p => some p) Sym.own L.insOf m types)
    (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start L)

-- Before the walk carried the creations: the program's creation types refuse
-- the first program, and the exact types of each object the second.
#guard !fixedWalk bothTypes fun _ => bothTypes.prog.creationTypes
#guard !fixedWalk branchTypes fun o => if o == branchObject then ["u64", "Outer"] else ["bool"]
-- Neither is refused for anything else: with no type to check, both pass.
#guard fixedWalk bothTypes fun _ => []
#guard fixedWalk branchTypes fun _ => []

/-- The machines a walk visits, and the least number of steps it needs. -/
private partial def size (L : Lowered) (m : Machine Pt) : Nat × Nat :=
  (nextMachines L ({} : Env).unordered m).foldl (fun (n, d) m' =>
    let (k, e) := size L m'
    (n + k, max d (e + 1))) (1, 1)

#eval size firstAtomic (Machine.start firstAtomic)
#eval size bothTypes (Machine.start bothTypes)
#eval size branchTypes (Machine.start branchTypes)
#eval (List.range 24).map fun d => (pathsAt branchTypes ({} : Env).unordered d (Machine.start branchTypes)).length

end OwnFixture
