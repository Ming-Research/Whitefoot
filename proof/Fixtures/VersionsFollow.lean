import Fixtures.StateCounterexamples
import Whitefoot.DescribeStatements

/-!
# Where the version of a parameter's referent may differ from the store

`p` refers to a `Pair` and `q` to its first field, and the function writes
through `q`. A write through `q` changes the store and leaves the version of
`p`'s referent as it was, so the two may differ at that field and nowhere
else (`versionsFollow`). Where the function's row writes nothing through `q`
they may not differ there either.
-/

namespace VersionsFollowProbe

open Kernel RelProbe StateProbe StateCounter

/-- The entry state of a function with the two parameters; the row of
`setSecond` writes through `q` and that of `f` writes nothing. -/
def entry (fn : String) : Cx :=
  stateAtEntry cx { sigOf [("p", T.ref T.pair, true), ("q", T.ref u64, true)] with fn }

/-- An arrival whose store holds `pair` at the object. -/
def arrival (pair : Owned) : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "obj")), ("q", .ref { pl "obj" with path := [0] }), ("obj", .owned pair)] with
    place := fun r => some (if r == "p^" then pl "obj" else if r == "q^" then { pl "obj" with path := [0] } else pl r) }

/-- Whether the versions follow the store, where `p`'s holds `1, 2, 0`, the
store holds `pair` and `q`'s holds the field `lo`. -/
def follows (fn : String) (lo : Int) (pair : Owned) : Bool :=
  let a := arrival pair
  versionsFollow cx (entry fn) (val a [("entry p^", pairV 1 2 0), ("entry q^", u lo)]) a

#guard ((entry "setSecond").formal? "q^").any (!·.writes.isEmpty)
#guard ((entry "f").formal? "q^").any (·.writes.isEmpty)
#guard follows "f" 1 (pairV 1 2 0)
#guard follows "setSecond" 5 (pairV 5 2 0)
#guard !follows "setSecond" 1 (pairV 1 7 0)
#guard !follows "f" 5 (pairV 5 2 0)

end VersionsFollowProbe
