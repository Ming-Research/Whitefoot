import Fixtures.TemporaryWays

/-!
# What a write asks of the value it writes and of the place it finds

A reference a binding holds refers to a value of its type (`ReferentsTyped`), and a write
keeps it so. Two conditions of `ActTaken` say what the state does not.

A write through a reference that no binding holds asks that its place has a value
(`TemporaryResolves`). Here `op` is an array of two elements and `r` a reference to the
second that a loop's header saved, so its target is somewhere below `op`. Once `op` is
written with an array whose second element is missing, the slot is empty. The reference selects its target
still, and steps of the type lead to the slot, which is one of the array's whatever it
holds. Where the array written has both elements, the write is taken.

What a write leaves is a value of the type of its place (`LeavesTyped`). Here `f(p: &Pair)`
writes `p^` with a value of the type `Pair` that the state says nothing else of. Where its
content is a reference, the state observes no part of `p^` after the write and finds no
fault (`storeTyped`), but `p` would refer to no pair. Where it is a pair, the write is taken.

The acts are written by hand: a program's array has no empty element [WIN-3], and its values
are of their types.
-/

namespace WrittenValues

open Kernel RelProbe StateProbe StateCounter StatementInstances TemporaryWays

/-! ## A slot left empty -/

/-- An array of two slots with the elements given. -/
def slots (parts : List (Option Owned)) : Owned :=
  .agg false 0 (Parts.ofList [some (u 2), some (u 2), some (u 0), some (.agg false 0 (Parts.ofList parts))])

/-- The place of the array's second element. -/
def element : Place := (pl "op").below [Layout.slots, 1]

def saved : Cx :=
  let loc : HeaderLoc := { root := "op", steps := [], cover := true }
  let target : RefTarget := { cond := [], root := "op", ver := "op0", path := [], capture := .saved loc, choice := some "pick" }
  let st := ({} : Cx).applyAll [.lit "b" (slots [some (u 1), some (u 2)]) (T.arr u64), .declare "op" "op" "b" "op0",
      .lit "both" (slots [some (u 3), some (u 4)]) (T.arr u64), .lit "one" (slots [some (u 3), none]) (T.arr u64),
      .lit "w" (u 9) u64]
  let st := st.addNode "pick" (.val .own) (T.ref u64)
  (st.addNode "h" (.val (.summary [target])) (T.ref u64)).perform (.declare "r" "r" "h" "r0")

def enteredArray : ArrivalAt cx :=
  let s := storeOf [("op", .owned (slots [some (u 1), some (u 2)])), ("r", .ref element)]
  { store := s, entry := s, history := ([rootOf "op", rootOf "r"] : List Root), took := fun _ => none, place := fun x => some (pl x) }

def arrayValues : SValuation := val enteredArray [] [("pick", .ref element), ("h", .ref element)]

/-- After a reference is formed from the one `r` holds and `op` is written: whether it
selects its target, whether steps lead to its place, whether a value is there, and whether
the write through it is taken. -/
def array (written : String) : Option (Bool × Bool × Bool × Bool) :=
  (takeActsWith recorded arrayValues saved (before (some written)) enteredArray arrayValues).map fun (a, v) =>
    let st := saved.applyAll (before (some written))
    (selectsB st v a.store "tmp", (rootSpots cx st v a { cond := [], root := "op", ver := "op0", path := [] }).any fun u => ledB cx a.store u.1 u.2 element u64,
      (ownedAt a.store element).isSome,
      (takeActsWith recorded arrayValues saved (before (some written) ++ [.through "tmp" [] (.value "w") "op2"])
        enteredArray arrayValues).isSome)

#guard saved.WellFormed && covers saved enteredArray arrayValues
#guard array "both" == some (true, true, true, true)
#guard array "one" == some (true, true, false, false)

/-! ## A reference left where a pair is due -/

/-- The probes' setting, `f`'s row writing `p` and reading nothing. -/
def writing : StateSetting :=
  { cx with rowPaths := fun _ _ => [], rowWrites := fun _ => [("p", { path := [] })] }

instance : DecidableEq writing.Ty := inferInstanceAs (DecidableEq T)

def sig : EntrySig writing :=
  { fn := "f", params := ([("p", T.ref T.pair, true)] : List (String × T × Bool)),
    ctx := { params := ([("p", T.ref T.pair)] : List (String × T)) },
    contract := { params := ["p"], result := "result", requires := [], ensures := [] } }

def entered : ArrivalAt writing :=
  let s := storeOf [("p", .ref (pl "obj")), ("obj", .owned (pairV 1 2 0)), ("z", .owned (u 7))]
  { store := s, entry := s, history := ([rootOf "p"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "p^" then pl "obj" else pl x) }

/-- The valuation that gives the value written the content `g`. -/
def values (g : Held) : SValuation :=
  { base := fun x => ([("entry p^", pairV 1 2 0)] : List (String × Owned)).lookup x,
    own := fun x => if x == "w" then some g else none, took := entered.took, place := entered.place }

def start : State writing := (stateAtEntry writing sig).addNode "w" (.val .own) T.pair

/-- `set p^ = w;` -/
def write : Act writing := .write "p^" [] (.value "w") "p1"

/-- Where the value written has the content `g`: whether the state after the write finds
what it observes typed, whether the write leaves a pair, and whether it is taken. -/
def left (g : Held) : Option (Bool × Bool × Bool) :=
  (entered.store.put (pl "obj") (some g)).map fun s =>
    (storeTyped writing (start.perform write) { entered with store := s },
      leavesB (start.versionType "p^" []) (some g),
      (takeActs (values g) start [write] entered (values g)).isSome)

#guard sig.formed && start.WellFormed && start.actsFormed [write]
#guard (checkCovers writing start entered (values (.ref (pl "z"))) fun _ => "").problems.isEmpty
#guard left (.owned (pairV 4 5 6)) == some (true, true, true)
#guard left (.ref (pl "z")) == some (true, false, false)

end WrittenValues
