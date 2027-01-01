import Fixtures.CallPremises
import Fixtures.StateCounterexamples
import Whitefoot.DescribeStatements.Common

/-!
# Where the version of a parameter's referent may differ from the store

`p` refers to a `Pair` and `q` to its first field, and the function writes
through `q`. A write through `q` changes the store and leaves the version of
`p`'s referent as it was, so the two may differ at that field and nowhere
else (`versionsFollow`). Where the function's row writes nothing through `q`
they may not differ there either.

The last part takes the acts of an exchange of two elements one at a time: an
expression writes more than once, and the versions follow the store after each
act, as `FollowsAfter` (`Whitefoot/RowActsStatements.lean`) says.
-/

namespace VersionsFollowProbe

open Kernel RelProbe StateProbe StateCounter

/-- The entry state of a function with the two parameters; the row of
`setSecond` writes through `q` and that of `f` writes nothing. -/
def entry (fn : String) : Cx :=
  stateAtEntry cx { sigOf [("p", T.ref T.pair, true), ("q", T.ref u64, true)] with fn }

/-- An arrival whose store holds `pair` at the object, `q` referring to the part
at `part`. -/
def arrival (pair : Owned) (part : Path := [0]) : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "obj")), ("q", .ref { pl "obj" with path := part }), ("obj", .owned pair)] with
    place := fun r => some (if r == "p^" then pl "obj" else if r == "q^" then { pl "obj" with path := part } else pl r) }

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

/-! ## An entry of a map

`p` refers to a structure whose first field is a map and `q` to the value of the
map's entry 3. A function with the row `reads(p.count), writes(q)` is given both, so
the entry can change under the version of `p`'s referent. Every other entry is
compared still, one the map does not hold among them. -/

/-- A structure of a map with these cells and a count. -/
def table (cells : Sparse) : Owned := .agg false 0 (.full (.keyed cells) (.full (.int 64 false 2) .nil))

/-- The cells of a map that holds `x` at entry 3. -/
def holding (x : Int) (rest : Sparse := .nil false) : Sparse := .cell 3 (.full (.int 64 false x) .nil) rest

/-- Whether the versions follow the store, where the version of `p`'s referent has
the cells `version`, that of `q`'s the value `x` and the store the cells `now`. -/
def entryFollows (fn : String) (x : Int) (version now : Sparse) : Bool :=
  let a := arrival (table now) [0, 3, 0]
  versionsFollow cx (entry fn) (val a [("entry p^", table version), ("entry q^", .int 64 false x)]) a

#guard entryFollows "setSecond" 5 (holding 1) (holding 5)
#guard entryFollows "f" 1 (holding 1) (holding 1)
#guard !entryFollows "f" 5 (holding 1) (holding 5)
#guard !entryFollows "setSecond" 1 (holding 1) (holding 1 (.cell 0 (.full (.int 64 false 9) .nil) (.nil false)))
-- An entry whose value was taken out is not one the map lacks.
#guard !entryFollows "setSecond" 1 (holding 1) (holding 1 (.cell 0 .nil (.nil false)))
-- As wholes the two maps differ.
#guard Owned.keyed (holding 1) != .keyed (holding 5)

/-! ## A call through the parameter holding the payload

Compare a field and a field below a map cell. The same nested call writes
the whole target of q. The map lies above the symbolic root q^, so the
version path is empty in both cases. This tests the state and the store
conditions, without assuming a source program passed acceptance. -/
namespace Payload
open StateCounter.OverlappingActuals (before nested capture versionOf)

def target (map : Bool) : Place :=
  (pl "obj").below (if map then [0, 3, 0] else [0])

def start (map : Bool) : ArrivalAt stSetting :=
  let obj := if map then table (holding 7) else pairV 7 2 0
  { arrive [("xs", .owned (versionOf false [3, 7])), ("p", capture false),
      ("q", .ref (target map)), ("obj", .owned obj)] with
    place := fun r => if r == "q^" then some (target map) else if r == "p^" then some (pl "xs") else some (pl r)
    history := [rootOf "p", rootOf "q"] }

def check (map : Bool) : Bool :=
  let a := start map
  let v := witness a [("entry p^", versionOf false [3, 7]), ("entry q^", u 7)] [("&p", capture false)]
  let st := before false
  let q := target map
  let ws := callPlaces stSetting st nested v a.store
  nested.formedIn st && covered st a v && sameHeld (a.store.get? q) (some (o 7)) &&
    ws == [("q^", q)] && (a.store.put q (some (o 9))).any fun t =>
      sameHeld (t.get? q) (some (o 9)) &&
      ancestorsKept ws a.store a.store ("q^", q) &&
      ancestorsKept ws a.store t ("q^", q) &&
      sameHeld (t.get? ((pl "obj").below [1])) (some (o 2))

#guard check false
#guard check true

def changed (obj : Owned) : Store :=
  (start true).store.setRoot (rootOf "obj") (some (.owned obj))

def cellParent (v : Owned) : Store :=
  changed (.agg false 0 (.full v (.full (u 2) .nil)))

-- Keep the payload but change the default, or replace the sparse parent
-- by an aggregate with the same value at index 3.
def differentDefault := changed (table (holding 7 (.nil true)))
def dense := cellParent (.agg false 0 (Parts.ofList [none, none, none, some (.agg false 1 (.full (u 7) .nil))]))

#guard
  let s := (start true).store
  let w := ("q^", target true)
  let parent := (pl "obj").below [0]
  sameHeld (differentDefault.get? w.2) (some (o 7)) &&
    sameHeld (dense.get? w.2) (some (o 7)) &&
    !ancestorsKept [w] s differentDefault w &&
    !ancestorsKept [w] s dense w && !ancestorsKept [w] dense s w &&
    ancestorsKept [w, ("q^", parent)] s differentDefault w &&
    !ancestorsKept [w, ("other", parent)] s differentDefault w

#guard
  let w := ("q^", target false)
  let s := (start false).store
  let t := s.setRoot (rootOf "obj") (some (.owned (.agg false 1 (Parts.ofList [some (u 7), some (u 2), some (u 0)]))))
  !ancestorsKept [w] s t w

end Payload

/-! ## The acts of an exchange, one at a time -/

open CallPremises (exchange exchanging taken)

/-- For each act of the exchange of the elements at `i` and `j`: whether it
writes; whether the versions follow the store after it; and whether they
would in the state before it. -/
def eachAct (i j : Int) : Option (List (Bool × Bool × Bool)) := do
  let (_, seen) ← (exchange true).foldlM (init := (exchanging i j, [])) fun (x, seen) act => do
    let y ← taken x act
    let writes := match act with | .through .. => true | _ => false
    return (y, seen ++ [(writes, versionsFollow _ y.1 y.2.2 y.2.1, versionsFollow _ x.1 y.2.2 y.2.1)])
  return seen

#guard (let (st, a, v) := exchanging 0 2; versionsFollow _ st v a)
#guard (eachAct 0 2).any fun acts => acts.all (·.2.1) && acts.countP (·.1) == 2
-- Without the write the state's version is not what the store holds.
#guard (eachAct 0 2).any fun acts => acts.all fun (writes, _, before) => before == !writes

end VersionsFollowProbe
