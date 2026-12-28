import Whitefoot.StateCode
import Whitefoot.StateSource

/-!
# Where a loop's header says a rebound reference may refer (part L8)

A reference variable the loop rebinds has at the header one location for each
root it may refer below [REF-1]: a static shape, or every place at or below a
known prefix. This file joins those locations and reads them from a state's
reference values, whatever aliases, joins and parts gave them. The rounds
that settle the locations of a function's headers are in
`StateSourceCode.lean`.
-/

namespace Kernel

/-- A storage path's steps in a shape, each subscript standing for any
value. -/
def SPath.shape (p : SPath) : List ShapeStep :=
  p.map fun
    | .index _ => .place (.index "*")
    | s => .place s

/-- The longest common prefix of two shapes. -/
def commonShape : List ShapeStep → List ShapeStep → List ShapeStep
  | a :: as, b :: bs => if a == b then a :: commonShape as bs else []
  | _, _ => []

/-- Join one location to a holder's: the first of a root is its location, a
location of the same static shape keeps that shape, and any other gives every
place at or below the longest common prefix, which can then only shorten. A
description's unknown tail absorbs what the location has below its own
[REF-1]. -/
def joinLoc (ls : List HeaderLoc) (l : HeaderLoc) : List HeaderLoc :=
  if ls.any (·.root == l.root) then
    ls.map fun d =>
      if d.root != l.root || (!d.cover && !l.cover && d.steps == l.steps) then d
      else { d with steps := commonShape d.steps l.steps, cover := true }
  else ls ++ [{ l with suffix := [] }]

/-- The storage steps of a shape. -/
def shapeStorage (steps : List ShapeStep) : SPath :=
  steps.filterMap fun
    | .place s => some s
    | .run _ => none

/-- The storage path of a location below its root, without the steps that
select a run: an element of a run is an element of the place the run lies
in. -/
def HeaderLoc.storage (l : HeaderLoc) : SPath := shapeStorage l.steps

/-- The locations of a reference value of the state, over every path to the
point, with those of each value read on the way: a run several paths slice is
read once. A target a header saved has the location that header gives its
choice (`known`), and a part of a run, or a place below one of its elements or
below a saved reference, is below the locations of what it is taken of. The
nesting of those, each older than its part, is at most the number given. -/
def State.locationsIn {σ : StateSetting} (st : State σ) (known : String → Option HeaderLoc) :
    Nat → String → List (String × List HeaderLoc) → List HeaderLoc × List (String × List HeaderLoc)
  | 0, _, seen => ([], seen)
  | n + 1, x, seen =>
    match seen.lookup x with
    | some ls => (ls, seen)
    | none =>
      let (ls, seen) := (st.targetsOf st.nodes.length x).foldl (fun (ls, seen) t =>
        let below := fun (l : HeaderLoc) =>
          if l.cover then { l with mode := t.capture.mode? }
          else { l with steps := l.steps ++ t.capture.steps.map .run, mode := t.capture.mode? }
        match t.capture, t.capture.parent? with
        | .saved _, _ => (ls ++ (t.choice.bind known).toList, seen)
        | .element parent path, _ =>
          let (ps, seen) := st.locationsIn known n parent seen
          (ls ++ (ps.filter (·.root == t.root)).map fun l =>
            if l.cover then { l with suffix := l.suffix ++ path.shape, mode := none }
            else { l with steps := l.steps ++ path.shape, mode := none }, seen)
        | _, some parent =>
          let (ps, seen) := st.locationsIn known n parent seen
          (ls ++ (ps.filter (·.root == t.root)).map below, seen)
        | _, none =>
          let keyed := t.capture.isRun && (st.tyOf x).any fun ty =>
            (σ.referent ty).any fun base => (σ.entryElement base).isSome
          let steps := t.path.shape ++ (if keyed then [.run .entries] else [])
          (ls ++ [below { root := t.root, steps }], seen)) ([], seen)
      let ls := ls.eraseDups
      (ls, (x, ls) :: seen)

/-- The locations of a reference value of the state. -/
def State.locations {σ : StateSetting} (st : State σ) (known : String → Option HeaderLoc) (x : String) :
    List HeaderLoc :=
  (st.locationsIn known (st.nodes.length + 1) x []).1

/-- The location a header gives one of its choices. -/
def HeaderInfo.locOf (h : HeaderInfo) (choice : String) : Option HeaderLoc :=
  h.summaries.findSome? fun (r, ls) => ls.find? fun l => h.choiceName r l.root == choice

/-- What a change of `row` below a reference at the location changes: the
row's place below the location's (`ReferentPlace.changed`), and below a known
prefix that place under any value at or below the prefix [STATE-5]. -/
def HeaderLoc.changed (l : HeaderLoc) (row : RowRegion) : Option (String × ChangedPlace) :=
  let base := if l.cover then shapeStorage l.suffix else l.storage
  (({ root := l.root, path := base, elements := l.mode.isSome } : ReferentPlace).changed row).map fun c =>
    let c := { c with path := c.path.map fun | .index _ => SStep.index "*" | step => step }
    (l.root, if l.cover then c.belowAny l.storage else c)

end Kernel
