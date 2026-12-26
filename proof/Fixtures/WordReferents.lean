import Fixtures.StateCounterexamples
import Fixtures.StatementInstances

/-!
# A parameter that refers to a descriptor word

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says that a valid
reference selects one target, which resolves to the place it holds. The target's
steps are looked up again by the words of the layouts they pass, so the statement
needs that no write changes such a word while the reference is valid. The acts of
an activation do not give that alone.

Here `f(p: &u64, r: &Array)`, whose row writes `p` and does not name `r`, is
entered with `p` at the word that holds the length of what `r` refers to. An
entry as `EntryArrival` has it may be so: its comparison of the arguments accepts
it, since nothing is read through `r`. In `f`, `let q = &r^[0]; set p^ = 0;` is
taken, the state after it covers the arrival, `q` is valid, and `q` selects no
target, since the length admits no element.

No program makes that entry, since no reference a program passes for writing is
to such a word [TYPE-2]. A proof of `ReferencesSelect` therefore needs, of each
activation, that the places its parameters refer to are parts of typed values of
the callers, and none a word of a layout.
-/

namespace WordReferents

open Kernel RelProbe StateProbe StateCounter StatementInstances

def σ : StateSetting := { cx with rowWrites := fun _ => [("p", { path := [] })] }

instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq T)

def sig : EntrySig σ :=
  { fn := "f", params := ([("p", T.ref u64, true), ("r", T.ref (T.arr u64), true)] : List (String × T × Bool)),
    ctx := { params := ([("p", T.ref u64), ("r", T.ref (T.arr u64))] : List (String × T)) },
    contract := { params := ["p", "r"], result := "result", requires := [], ensures := [] } }

/-- The word of the length of `obj`. -/
def len : Place := (pl "obj").below [Layout.len]

def entered : ArrivalAt σ :=
  let s := storeOf [("p", .ref len), ("r", .ref (pl "obj")), ("obj", .owned (arrV [1, 2]))]
  { store := s, entry := s, history := ([rootOf "p", rootOf "r", rootOf "q"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "p^" then len else if x == "r^" then pl "obj" else pl x) }

def values : SValuation :=
  { base := fun x => ([("entry p^", u 2), ("entry r^", arrV [1, 2])] : List (String × Owned)).lookup x,
    own := fun _ => none, took := entered.took, place := entered.place }

def start : State σ := stateAtEntry σ sig

def apart : Bool := comparedApart σ sig entered.entry (entryFrame σ sig entered).roots

/-- `let q = &r^[0];` -/
def formed : List (Act σ) :=
  [.lit "i" (u 0) u64, .form "b" "r^" [.index "i"] (T.ref u64) none, .declare "q" "q" "b" "q1"]

/-- And `set p^ = z;`. -/
def acts (z : Int) : List (Act σ) := formed ++ [.lit "z" (u z) u64, .write "p^" [] (.value "z") "p1"]

def covered (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (checkCovers σ st a v fun _ => "").problems.isEmpty

/-- Whether `q`'s version selects one target, which resolves to the place it
holds, where the statement speaks of it. -/
def selects (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Option Bool := do
  let memo := evalAll σ v st
  let ver ← st.rootVer "q"
  let h ← contentIn memo ver
  let ty ← (st.tyOf ver).bind σ.referent
  guard (st.readsTarget ver && st.placesKnown ver)
  return match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
    | [t] => targetAt σ st v a.store t h ty
    | _ => false

/-- After acts: whether the state covers the arrival, whether `q`'s binding is
valid, and whether `q` selects its target; none where an act is not taken. -/
def after (done : List (Act σ)) (z : Int) : Option (Bool × Bool × Option Bool) :=
  (takeActs { base := fun x => ([("z", u z), ("i", u 0)] : List (String × Owned)).lookup x, own := fun _ => none,
              took := entered.took, place := entered.place }
    start done entered values).map fun (b, w) =>
      (covered (start.applyAll done) b w, σ.refValid b.history (rootOf "q"), selects (start.applyAll done) b w)

-- The entry: formed, the arguments' comparison accepts them, and it is covered.
#guard sig.formed && start.WellFormed && start.actsFormed (acts 0)
#guard apart && covered start entered values
-- `q` selects the first element once it is bound.
#guard after formed 0 == some (true, true, some true)
-- With no element left by the length, `q` is valid and selects none.
#guard after (acts 0) 0 == some (true, true, some false)
-- The control: a length that admits the element.
#guard after (acts 1) 1 == some (true, true, some true)

end WordReferents
