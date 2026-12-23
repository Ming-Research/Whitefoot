import Whitefoot.RootPlaces

/-!
# What a root holds in a store, with a reference's referent

`rootHeld` reads a root of an activation at the place `placesAt` gives it and
`entryBaseOf` reads a parameter's version at the function's entry. These
guards give them stores where the binding `x` of an activation holds a
reference to a place `cell`: the root `x^` that stands for the referent is
read at `cell`, a plain binding at itself, and a referent root whose binding
holds no reference, or no binding, has no content; and the entry version of a
reference parameter's referent is the content of the place the entry store's
reference pointed to, where a value parameter's version is its binding's.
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

-- The entry version of a value parameter is its binding's value at entry, the
-- entry version of a reference parameter's referent the referent's.
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName "n") == some (.int 64 false 5)
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName (referentName "x")) == some (.int 64 false 0)
-- The reference parameter's own version has no value, and the referent's has
-- none where the entry store's reference points nowhere.
#guard entryBaseOf atEntry act ["n"] ["x"] (entryVerName "x") == none
#guard entryBaseOf noReference act ["n"] ["x"] (entryVerName (referentName "x")) == none
#guard entryBaseOf atEntry act ["n"] [] (entryVerName (referentName "x")) == none

end RootPlacesFixture
