import Whitefoot.RootPlaces

/-!
# What a root holds in a store, with a reference's referent

`rootHeld` reads a root of an activation at the place `placesAt` gives it and
`entryBaseOf` reads a parameter's version at the function's entry. These
guards give them stores where the binding `x` of an activation holds a
reference to a place `cell`: the root `x^` that stands for the referent is
read at `cell`, also after the body binds the parameter again, a plain binding at itself, and a referent root whose binding
holds no reference, or no binding, has no content; and the entry version of a
reference parameter's referent is the content of the place the entry store's
reference pointed to, where a value parameter's version is its binding's. A
reference to a run of elements has the run's elements in order for its
referent's content [REF-4].
-/

namespace RootPlacesFixture

open Kernel

def act : ActId := ([], 0)

/-- The place the reference `x` points to. -/
def cell : Place := Place.binding act "cell"

def five : Held := .owned (.int 64 false 5)

def zero : Held := .owned (.int 64 false 0)

/-- A store where `x` holds a reference to `cell`, which holds 5, and the
binding `y` holds 5. -/
def live : Store :=
  { roots := [(Root.binding act "x", Held.ref cell), (cell.root, five), (Root.binding act "y", five)] }

/-- The store `live` was entered from, where `cell` held 0. -/
def atEntry : Store :=
  { roots := [(Root.binding act "x", Held.ref cell), (cell.root, zero), (Root.binding act "n", five)] }

/-- `live` without the binding `x`. -/
def noReference : Store :=
  { live with roots := live.roots.filter fun (r, _) => r != Root.binding act "x" }

-- The referent root is read where the reference points, not at a binding of
-- its own name.
#guard rootHeld live act "x^" == some five
#guard rootHeld atEntry act "x^" == some zero
#guard rootHeld live act "x" == some (.ref cell)
-- A plain binding is read at itself.
#guard rootHeld live act "y" == some five
-- A referent root has no content where its binding holds no reference or is
-- not bound.
#guard rootHeld live act "y^" == none
#guard rootHeld live act "z^" == none
#guard rootHeld noReference act "x^" == none

/-! ## A reference bound again -/

/-- `live` after the body binds the parameter `x` to `y`, and with the binding
`b@[0]` an atomic statement declares, which points to `cell`. -/
def boundAgain : Store :=
  { roots := [(Root.binding act "x", Held.ref (Place.binding act "y")), (cell.root, five),
      (Root.binding act "y", zero), (Root.binding act (binderName "b" [0]), Held.ref cell)] }

-- A parameter's referent stays the place the call passed; what it holds is
-- read in the store at the point [REF-1, STATE-6].
#guard placesAt atEntry boundAgain act referentBinding "x^" == some cell
#guard rootHeldBy referentBinding atEntry boundAgain act "x^" == some five
-- One store alone gives the place the binding points to there.
#guard rootHeld boundAgain act "x^" == some zero
-- The binding of an atomic statement has no value at entry and is read at the
-- point.
#guard placesAt atEntry boundAgain act referentBinding (referentName (binderName "b" [0])) == some cell

-- The entry version of a value parameter is its binding's value at entry, the
-- entry version of a reference parameter's referent the referent's.
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName "n") == some (.int 64 false 5)
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName (referentName "x")) == some (.int 64 false 0)
-- The reference parameter's own version has no value, and the referent's has
-- none where the entry store's reference points nowhere.
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName "x") == none
#guard entryBaseOf noReference act ["n"] ["x"] (entryVerName (referentName "x")) == none
#guard entryBaseOf atEntry act ["n"] [] (entryVerName (referentName "x")) == none

/-! ## A reference to a run -/

/-- The run of the elements `y` and `cell`, in that order, taken of `cell`. -/
def pieces : Held := .range cell.run [Place.binding act "y", cell] []

/-- `live` where `x` holds the run, and `y` holds 0. -/
def ofRun : Store :=
  { roots := [(Root.binding act "x", pieces), (cell.root, five), (Root.binding act "y", zero)] }

/-- The run's elements in order, as a value. -/
def contents : Owned := .agg false 0 (Parts.ofList [some (.int 64 false 0), some (.int 64 false 5)])

-- The referent root holds the elements, not what the run is taken of.
#guard rootHeld ofRun act "x^" == some (.owned contents)
#guard entryBaseOf ofRun act [] ["x"] (entryVerName (referentName "x")) == some contents
-- The parameter's value at entry is the run it held, under the name the entry
-- state gives it; a reference to one place has none.
#guard entryRunOf ofRun act ["x"] "&x" == some pieces
#guard entryRunOf ofRun act ["x"] "x" == none
#guard entryRunOf live act ["x"] "&x" == none

end RootPlacesFixture
