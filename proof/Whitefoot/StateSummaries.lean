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

/-- The locations of a reference value of the state. -/
def State.locations {σ : StateSetting} (st : State σ) (known : String → Option HeaderLoc) (x : String) :
    List HeaderLoc :=
  (st.locationsIn (fun t _ => t.choice.bind known) (st.nodes.length + 1) x []).1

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
