import Fixtures.SelectedReferences

/-!
# A run taken below a reference the statement forms for it

In `let tail = &part^[1_u64][1_u64..3_u64];` the code knows no place of the
element, so the acts first form a reference to it that no variable holds
(`runActs`, `refPart`), and then take the run of that reference. The machine's row
forms the run. `ActTaken` does not take that last act: `sliceAt` asks that a
binding hold the reference, or that the history have one of its name.
`ExpressionsTakeActs` is false of these programs until `sliceAt` counts such a
reference (#2033).
-/

namespace TemporaryBases

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- One act, taken as `takeAct` does, and the forming of a run, which that has no
case for, where what `ActTaken` asks of it holds. The laws of the setting's cells
are not decided. -/
def takeOne {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) (st : State σ)
    (act : Act σ) (a : ArrivalAt σ) (v : SValuation) : Option (ArrivalAt σ × SValuation) :=
  let run := fun (asks : SValuation → Bool) =>
    let batch := supplied st act later
    let u := v.supply batch
    if (st.nodes.all fun n => (batch.lookup n.name).isNone) && newNodesB st u act && asks u then some (a, placed u a)
    else none
  match act with
  | .formRange name _ root path ty selector extent =>
    run fun u => rangeAt σ st u a name root path ty selector (st.canonTerm extent)
  | .slice name _ ref mode lo hi ty extent => run fun u => sliceAt σ st u a name ref mode lo hi ty (st.canonTerm extent)
  | _ => takeActsWith history later st [act] a v

def kindOf {σ : StateSetting} : Act σ → String
  | .slice .. => "slice"
  | .formRange .. => "formRange"
  | .refPart .. => "refPart"
  | .readThrough .. => "readThrough"
  | .read .. => "read"
  | _ => "other"

/-- The kind of the first act of an edge that is not taken from an arrival. -/
def firstLeft {σ : StateSetting} [DecidableEq σ.Ty] (history : HistoryOf σ) (later : SValuation) :
    State σ → List (Act σ) → ArrivalAt σ → SValuation → Option String
  | _, [], _, _ => none
  | st, act :: acts, a, v =>
    match takeOne history later st act a v with
    | none => some (kindOf act)
    | some (b, w) => firstLeft history later (st.perform act) acts b w

/-- Each edge the run of a program's `main` takes with an act that is not taken: its
position, and that act's kind. The run ends with status 0, so no row stops. -/
def left (text : String) : Except String (List (SPos × String)) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) => e.dst == g.point
    return edges.filterMap fun (e : SymEdge (tracedOf r.d)) =>
      (firstLeft recorded (r.value k' g) st e.acts (r.read k f) (r.value k f)).map fun kind => (f.point.pos, kind)
  return found.flatten

private def grid := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let grid = array_filled::<Array<u64, 3>, 2>(value: v);",
  "  let part = &grid[0_u64..2_u64];"]

-- The control: the element has a variable of its own.
#eval expectRun "a run of an element a variable refers to" (· == [])
  (left (program "" (grid ++ ["  let slot = &part^[1_u64];", "  let tail = &slot^[1_u64..3_u64];", "  let e = 1_u64;"])))
#eval expectRun "a run of an element in one borrow" (· == [([3], "slice")])
  (left (program "" (grid ++ ["  let tail = &part^[1_u64][1_u64..3_u64];", "  let e = 1_u64;"])))
#eval expectRun "the length of a run of an element" (· == [([3], "slice")])
  (left (program "" (grid ++ ["  let n = part^[1_u64][1_u64..3_u64].len;", "  let e = n;"])))
#eval expectRun "a read through a run no variable holds" (· == [([1], "readThrough")])
  (left (program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let a = v[1_u64..3_u64][0_u64];", "  let b = a;"]))

end TemporaryBases
