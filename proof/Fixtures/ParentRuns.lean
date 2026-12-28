import Fixtures.RunSlots

/-!
# The run an element's reference was taken of, once nothing holds it

A place found through a reference to an element is compared with the locations of the
run the element was taken of (`throughPlace`, `Capture.source`), also where the
variable that had the run holds another one. The reference to the element is still
valid there [REF-2]. Here `x` is `&s^[0]` and `s` is bound again before `x^` is read,
in a whole program: at the read no binding holds the first run, and the run's places
are still ones its locations name (`heldWithin`).
-/

namespace ParentRuns

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences RunSlots

/-- A read through a reference taken of another one. -/
structure Read where
  /-- Whether a binding holds the reference it was taken of. -/
  parentHeld : Bool
  /-- Whether that one's locations name the places it has. -/
  parentWithin : Bool
  /-- Whether a valid binding holds the reference read. -/
  valid : Bool
  /-- Whether the place is found. -/
  found : Bool
  deriving BEq, Repr

/-- The reads along the run of a program's `main` through references to elements. -/
def readsOf (text : String) : Except String (List Read) := do
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) =>
      e.dst == g.point
    let found ← edges.mapM fun (e : SymEdge (tracedOf r.d)) => do
      let found ← e.acts.zipIdx.mapM fun ((act, n) : Act (tracedOf r.d) × Nat) => do
        let .readThrough _ ref path := act | return []
        let some (b, w) := takeActsWith recorded (r.value k' g) st (e.acts.take n) (r.read k f) (r.value k f)
          | .error s!"an act before the read at {f.point.pos} is not taken"
        let now := st.applyAll (e.acts.take n)
        let ts := (now.targetsOf now.nodes.length ref).filter (RefTarget.selected w (evalAll _ w now))
        return ts.filterMap fun t =>
          let parent := t.capture.source (now.canon ref)
          if parent == now.canon ref then none
          else some ({ parentHeld := !(now.holdersOf parent).isEmpty, parentWithin := heldWithin _ now w t parent
                       valid := heldReferenceValid now b w ref
                       found := (throughPlace _ now w b.store ref t path).isSome } : Read)
      return found.flatten
    return found.flatten
  return found.flatten

def body (between : List String) : String :=
  program "" (lines ([four, "let s = &v[0_u64..4_u64];", "let x = &s^[0_u64];"] ++ between ++
    ["let e = x^;", "let g = e;"]))

def rebound := body ["set s = &v[1_u64..3_u64];"]
def kept := body []

#guard DeclaredPlaces.problems "rebound" rebound == []
#guard (readsOf rebound).toOption == some [{ parentHeld := false, parentWithin := true, valid := true, found := true }]
-- The control: a run its variable still holds.
#guard (readsOf kept).toOption == some [{ parentHeld := true, parentWithin := true, valid := true, found := true }]

end ParentRuns
