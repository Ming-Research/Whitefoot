import Fixtures.TemporaryReferences

/-!
# A run taken below a reference the statement forms for it

In `let tail = &part^[1_u64][1_u64..3_u64];` the code knows no place of the
element, so the acts first form a reference to it that no variable holds
(`runActs`, `refPart`), and then take the run of that reference. `ActTaken` takes
that last act as the machine's row forms the run, since `sliceAt` counts such a
reference (`referenceValid`). It counts none whose binding has ended [REF-1].
-/

namespace TemporaryBases

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- One act, taken as `TemporaryReferences.takeOne` does, and two it has no case
for: the taking of a run of a reference, where the machine selects the run its
operands name (`sliceAt`), and the read of a run's length, both as `ActTaken` asks. -/
def takeOne {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) (st : State σ)
    (act : Act σ) (a : ArrivalAt σ) (v : SValuation) : Option (ArrivalAt σ × SValuation) :=
  match act with
  | .slice name _ ref mode lo hi ty extent =>
    let batch := supplied st act later
    let u := v.supply batch
    if (st.nodes.all fun n => (batch.lookup n.name).isNone) && newNodesB st u act &&
        sliceAt σ st u a name ref mode lo hi ty (st.canonTerm extent)
    then some (a, placed u a) else none
  | .lengthOf name ref =>
    let batch := supplied st act later
    let u := v.supply batch
    let next := st.perform act
    if (st.nodes.all fun n => (batch.lookup n.name).isNone) && newNodesB st u act && referenceValid st a u ref &&
        (contentIn (evalAll σ u next) (next.canon name)).isSome
    then some (a, placed u a) else none
  | _ => TemporaryReferences.takeOne history later st act a v

/-- What the acts of an edge do from an arrival: how many runs of a reference are
taken, and the first act that is not taken, by its place among them. Each run is
taken from the arrival `edit` gives. -/
def slicesOn {σ : StateSetting} [DecidableEq σ.Ty] (edit : ArrivalAt σ → ArrivalAt σ) (history : HistoryOf σ)
    (later : SValuation) : Nat → State σ → List (Act σ) → ArrivalAt σ → SValuation → Nat × Option Nat
  | _, _, [], _, _ => (0, none)
  | i, st, act :: acts, a, v =>
    let slice := match act with | .slice .. => true | _ => false
    match takeOne history later st act (if slice then edit a else a) v with
    | none => (0, some i)
    | some (b, w) =>
      let (n, stop) := slicesOn edit history later (i + 1) (st.perform act) acts b w
      (if slice then n + 1 else n, stop)

/-- The runs of references that the run of a program takes, and the edges with an
act it does not take. The run ends with status 0, so no row stops. -/
def slicesFrom (edit : (d : TypeDecls) → ArrivalAt (tracedOf d) → ArrivalAt (tracedOf d)) (text : String) :
    Except String (Nat × List SPos) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List (Nat × List SPos)) from do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) => e.dst == g.point
    return edges.map fun (e : SymEdge (tracedOf r.d)) =>
      let (n, stop) := slicesOn (edit r.d) recorded (r.value k' g) 0 st e.acts (r.read k f) (r.value k f)
      (n, (stop.map fun _ => f.point.pos).toList)
  return ((found.flatten.map (·.1)).sum, found.flatten.flatMap (·.2))

def slices : String → Except String (Nat × List SPos) := slicesFrom fun _ a => a

/-- The arrival after the scopes of all its reference variables have ended. -/
def endedAll (d : TypeDecls) (a : ArrivalAt (tracedOf d)) : ArrivalAt (tracedOf d) :=
  let holders := a.store.roots.filterMap fun ((root, held) : Root × Held) =>
    match held with | .owned _ => none | _ => some root
  { a with history := (show History from a.history).push ⟨[], .scopeEnd holders, [], false⟩ }

private def grid := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let grid = array_filled::<Array<u64, 3>, 2>(value: v);",
  "  let part = &grid[0_u64..2_u64];"]
private def named := program "" (grid ++ ["  let slot = &part^[1_u64];", "  let tail = &slot^[1_u64..3_u64];", "  let e = 1_u64;"])
private def inOne := program "" (grid ++ ["  let tail = &part^[1_u64][1_u64..3_u64];", "  let e = 1_u64;"])

#eval expectRun "a run of an element a variable refers to" (· == (1, [])) (slices named)
#eval expectRun "a run of an element in one borrow" (· == (1, [])) (slices inOne)
#eval expectRun "the length of a run of an element" (· == (1, []))
  (slices (program "" (grid ++ ["  let n = part^[1_u64][1_u64..3_u64].len;", "  let e = n;"])))
#eval expectRun "a run of an element of a run no variable holds" (· == (1, []))
  (slices (program "" (grid.take 2 ++ ["  let tail = &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "  let e = 1_u64;"])))
#eval expectRun "a read through a run no variable holds" (· == (0, []))
  (slices (program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let a = v[1_u64..3_u64][0_u64];", "  let b = a;"]))

-- The same acts from an arrival where the variables' scopes have ended: the run of
-- what the variable `slot` held is not taken.
#eval expectRun "a run of what an ended variable held" (· == (0, [[4]])) (slicesFrom endedAll named)

/-- A run taken in each visit of a loop, below a reference the loop binds again. -/
private def boundAgain := program
  ("struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" ++
    "fn edit(a: &Row, b: &Row) -> made: u64 writes(a.cells), writes(b.cells) {\n  let slot = a;\n" ++
    "  for (i in 0_u64..2_u64) {\n    let run = &slot^.cells[1_u64..3_u64];\n    set run^[0_u64] = 1_u64;\n    set slot = b;\n  }\n" ++
    "  return 1_u64;\n}\n\n")
  ["  let v = array_filled::<u64, 3>(value: 4_u64);", "  let p = Row(used: 1_u64, cells: v);", "  let q = Row(used: 2_u64, cells: v);",
    "  let x = edit(a: &p, b: &q);", "  let y = x;"]
#eval expectRun "a run below a reference a loop binds again" (fun ((n, left) : Nat × List SPos) => n == 2 && !left.any (·.length == 2))
  (slices boundAgain)

/-- A run of a run no variable holds, for which `rangeAt` asks a parent that a
binding holds: the machine's row stops there, for a form no accepted program has. -/
private def runOfRun := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let tail = &v[0_u64..3_u64][0_u64..2_u64];",
  "  let e = 1_u64;"]
#guard (treeOf runOfRun).any fun tree =>
  let shown := FirstCaseCorners.shown (some (Kernel.run ({ source := readSource tree, params := DeclaredPlaces.params } : SourceCode) {} 900))
  (shown.splitOn "a run of elements outside a borrow").length == 2

end TemporaryBases
