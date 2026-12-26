import Fixtures.EdgesTaken

/-!
# The upper endpoint of a counted loop

The row of a counted loop keeps the lower endpoint's value in its hidden
binding before it evaluates the upper endpoint. [GRAM-13] evaluates both and
then copies their values, and so does the statement's edge. Where the row comes
to the walk of the upper endpoint, its store therefore has a complete value
that the arrival's lacks, and the condition `ExpressionsTake.values` puts on a
walk (`KeepsComplete`) fails there: no proof of the statement's form can use
that walk (#2025).

The guard says what the two are now. Once the row evaluates both endpoints
before it writes, the first store it leaves is after both walks.
-/

namespace CountedEndpoints

open Kernel Fixture DeclaredPlaces

/-- The stores a row that only reads and writes leaves by each of its writes. -/
def storesOf {P : Type} : Row P → Store → List Store
  | .read p k, s =>
    match s.get? p with
    | some h => storesOf (k h) s
    | none => []
  | .write p v next, s =>
    match s.put p (some v) with
    | some t => t :: storesOf next t
    | none => []
  | _, _ => []

/-- Whether an act declares a binding, and whether it reads one. -/
def declares {σ : StateSetting} : Act σ → Bool
  | .declare .. => true
  | _ => false

def reads {σ : StateSetting} : Act σ → Bool
  | .read .. => true
  | _ => false

/-- A loop whose upper endpoint reads a binding. -/
def counted : String := program "" ["  let n = 2_u64;", "  for (i in 0_u64..n) {", "    let t = i;", "  }"]

/-- At the loop's entry in the run: the hidden bindings the row has written
where it comes to the upper endpoint, with whether the value is complete, that
the arrival's store lacks; and whether the edge reads the upper endpoint before
it declares a binding. -/
def found : List (List (String × Bool) × Bool) :=
  (treeOf counted).toList.flatMap fun tree =>
    let src := readSource tree
    let code : SourceCode := { source := src, params := DeclaredPlaces.params }
    (DeclaredPlaces.machines code).filterMap fun m => do
      let f ← StatementInstances.atPoint m
      guard (f.point.pos == [1] && f.point.phase == 0)
      let row : Row SourcePt := Code.rowAt code f.point f.act
      let s ← (storesOf row m.store).head?
      let fn ← src.fn? f.point.fn
      let e ← (symEdgesOf DeclaredPlaces.params (declaredParams tree none) src fn f.point).head?
      let lacking := [hiddenName "lower" [1], hiddenName "upper" [1]].filterMap fun x => do
        let h ← s.get? (Place.binding f.act x)
        guard (m.store.get? (Place.binding f.act x)).isNone
        return (x, h.complete)
      return (lacking, (e.acts.takeWhile fun act => !declares act).any reads)

#guard found == [([(hiddenName "lower" [1], true)], true)]

end CountedEndpoints
