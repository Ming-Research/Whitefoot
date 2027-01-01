import Fixtures.StateCounterexamples
import Fixtures.StatementInstances

/-!
# A reference that ends before a binding holds it

An act of an edge can make a reference that a later act of the same edge uses, before a
binding holds it. Of such a one `referenceValid` asks only that it has a content, which
a write between the two acts leaves, so without a condition of their own the acts could
use a reference that the write ended.

Here `f(x: &Array)` is entered with an array of two elements, and the acts make a
reference into it or to it, replace the array (`set x^ = z;`) and use the reference.
`State.temporariesKept`, which acceptance has (`SymCode.formedAt`), refuses to bind it
and to take a part or a run of it. Of a write through it `ActTaken` asks that it
resolves still (`TemporaryResolves`), which fails where `z` has no such element. Each
use without that write, or before it, is accepted. What else that condition asks is shown in
`TemporaryWays.lean`.

Two more checks of acceptance are shown on the same function. Once `x` is given another
reference, no act writes or refers below `x^` (`State.passedKept`). No act puts a
reference in an element or in what another refers to (`State.bindsWhole`).

The last sections show the other checks on an edge's acts: which acts an edge has
(`State.edgeAct`), what a run asks of the run it is taken of (`Act.formedIn`), and what
a loop asks of the versions it is entered with (`State.wholeValues`). Each has a case it
refuses beside one it accepts.
-/

namespace EndedTemporaries

open Kernel RelProbe StateProbe StateCounter StatementInstances

/-- Whether a write through a reference is refused for the reference alone: no binding
holds it, it has a content and refers to a type, and it does not resolve. -/
def refusesB {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Bool :=
  (st.holdersOf ref).isEmpty && (contentIn (evalAll σ v st) (st.canon ref)).isSome &&
    ((st.tyOf (st.canon ref)).bind σ.referent).isSome && !selectsB st v a.store ref

theorem refusesB_sound {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String}
    (refused : refusesB st v a ref = true) : ¬ TemporaryResolves σ st v a ref := by
  intro holds
  simp only [refusesB, Bool.and_eq_true, Bool.not_eq_true'] at refused
  obtain ⟨⟨⟨none_, content⟩, type⟩, no⟩ := refused
  obtain ⟨h, content⟩ := Option.isSome_iff_exists.1 content
  obtain ⟨ty, type⟩ := Option.isSome_iff_exists.1 type
  obtain ⟨t, type, referent⟩ := Option.bind_eq_some_iff.1 type
  obtain ⟨target, one, leads, _⟩ := holds (List.isEmpty_iff.1 none_) h t ty content type referent
  have yes : selectsB st v a.store ref = true := by
    unfold selectsB
    rw [content, type, Option.bind_some, referent, one]
    exact leads
  rw [yes] at no
  cases no

def σ : StateSetting := { cx with rowWrites := fun _ => [("x", { path := [] })] }

instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq T)

def arrTy : T := T.ref (T.arr u64)

def sig : EntrySig σ :=
  { fn := "f", params := ([("x", arrTy, true)] : List (String × T × Bool)),
    ctx := { params := ([("x", arrTy)] : List (String × T)) },
    contract := { params := ["x"], result := "result", requires := [], ensures := [] } }

/-- The place of `b` has the reference that the acts make under that name, as chapter 7
places a temporary. No act writes `b`, and `referenceValid` does not need it (`stale`). -/
def entered : ArrivalAt σ :=
  let s := storeOf [("x", .ref (pl "obj")), ("obj", .owned (arrV [1, 2])),
    ("b", .ref ((pl "obj").below (σ.toRelSetting.slotPath (T.arr u64) 0)))]
  { store := s, entry := s, history := ([rootOf "x", rootOf "b"] : List Root), took := fun _ => none,
    place := fun y => some (if y == "x^" then pl "obj" else pl y) }

def values (zs : List Int) : SValuation :=
  { base := fun y => ([("entry x^", arrV [1, 2]), ("z", arrV zs), ("i", u 0), ("j", u 1), ("w", u 9)] :
      List (String × Owned)).lookup y,
    own := fun _ => none, took := entered.took, place := entered.place }

def start : State σ := stateAtEntry σ sig

def literals (zs : List Int) : List (Act σ) :=
  [.lit "z" (arrV zs) (T.arr u64), .lit "i" (u 0) u64, .lit "j" (u 1) u64, .lit "w" (u 9) u64]

/-- `set x^ = z;` -/
def replaced : Act σ := .write "x^" [] (.value "z") "x1"

/-- `&x^[0]`, `&x^` and a run of the first element of `x^`. -/
def element : Act σ := .form "b" "x^" [.index "i"] (T.ref u64) none
def whole : Act σ := .form "a" "x^" [] arrTy none
def run : Act σ := .formRange "run" "size" "x^" [] arrTy (.interval .contiguous "i" "j" none) (lit 1)

def bound : Act σ := .declare "q" "q" "b" "q1"
/-- A second binding `q` of the reference that `r` holds, by the name it was made under or
read out of `r` again. -/
def kept : Act σ := .declare "r" "r" "b" "r1"
def copied : List (Act σ) := [.read "c" "r" [], .declare "q" "q" "c" "q1"]
def part : Act σ := .refPart "p" "a" [.index "i"] (T.ref u64)
def ofRun : Act σ := .slice "s" "count" "run" .contiguous "i" "j" arrTy (lit 1)
def nested : Act σ :=
  .formRange "s" "count" "x^" [] arrTy (.interval .contiguous "i" "j" (some "run")) (lit 1)

/-- Whether the acts are formed, and whether they use no reference one of them could have ended. -/
def judged (acts : List (Act σ)) : Bool × Bool :=
  (start.actsFormed (literals [5, 6] ++ acts), start.temporariesKept [] (literals [5, 6] ++ acts))

-- With the write between, each use is refused for the reference alone: the acts are formed.
#guard judged [element, replaced, bound] == (true, false)
#guard judged [whole, replaced, part] == (true, false)
#guard judged [run, replaced, ofRun] == (true, false)
#guard judged [run, replaced, nested] == (true, false)
-- So is a second binding of one that another binding holds: `r` has ended with it.
#guard judged [element, kept, replaced, bound] == (true, false)
#guard judged [element, kept, bound] == (true, true)
-- Reading it out of `r` again is left to `ActTaken`, which asks that `r` is valid (`holderValid`).
#guard judged ([element, kept, replaced] ++ copied) == (true, true)
-- Without it, and with it after the use, each is accepted.
#guard judged [element, bound] == (true, true) && judged [element, bound, replaced] == (true, true)
#guard judged [whole, part] == (true, true) && judged [whole, part, replaced] == (true, true)
#guard judged [run, ofRun] == (true, true) && judged [run, ofRun, replaced] == (true, true)
#guard judged [run, nested] == (true, true) && judged [run, nested, replaced] == (true, true)

/-- `set x = a;`, with `a` a reference of the same type. -/
def reassigned : Act σ := .write "x" [] (.value "a") "x2"

/-- Whether each act that names a place below `x^` is formed after these. -/
def belowReferent (acts : List (Act σ)) : List Bool :=
  [replaced, element, run].map fun act => start.actsFormed (literals [5, 6] ++ acts ++ [act])

-- After `x` has another reference none is, and all else the acts ask is as before: the
-- parameters are roots still, and the root, its path and the names are there.
#guard belowReferent [whole] == [true, true, true]
#guard belowReferent [whole, reassigned] == [false, false, false]
#guard judged [whole, reassigned] == (true, true)
#guard
  let st := start.applyAll (literals [5, 6] ++ [whole, reassigned])
  st.formalsRooted && st.fresh "b" && st.fresh "x1" && st.referencePath "x^" [.index "i"] (T.ref u64) &&
    st.referenceRange "x^" [] arrTy && st.capturePath "x^" [] && !st.passedKept "x^"

-- A reference just made is put in an element of the array, or in what `b` refers to. The
-- acts are formed, and the reference is one that is there: only where it goes is refused.
#guard judged [element, .write "x^" [.index "i"] (.value "b") "x2"] == (true, false)
#guard judged [element, .write "x^" [.index "i"] (.value "w") "x2"] == (true, true)
#guard judged [whole, element, .through "b" [] (.value "a") "x2"] == (true, false)
#guard judged [whole, element, .through "b" [] (.value "w") "x2"] == (true, true)

/-- `&x^[0]`, with the array replaced after it or not, up to the write through it. -/
def before (again : Bool) (zs : List Int) : List (Act σ) :=
  literals zs ++ element :: if again then [replaced] else []

/-- Of the reference after those acts: whether `referenceValid` passes it, whether it
resolves, and whether a write through it is refused for it alone (`refusesB_sound`).
None where an act is not taken. -/
def resolved (again : Bool) (zs : List Int) : Option (Bool × Bool × Bool) :=
  (takeActs (values zs) start (before again zs) entered (values zs)).map fun (a, v) =>
    let st := start.applyAll (before again zs)
    (referenceValid st a v "b", selectsB st v a.store "b", refusesB st v a "b")

/-- `set b^ = w;` after them. -/
def through (again : Bool) (zs : List Int) : Bool :=
  (takeActs (values zs) start (before again zs ++ [.through "b" [] (.value "w") "x2"]) entered (values zs)).isSome

-- An empty array has no element for it: `referenceValid` passes it, and the write through
-- it is refused.
#guard resolved true [] == some (true, false, true)
#guard !through true []
-- The target is there: nothing was written, or the new array has the element.
#guard resolved false [] == some (true, true, false)
#guard resolved true [5] == some (true, true, false)
#guard through false []

/-! ## A binding of the same name

No program names a binding as the acts name what they make, but no statement here says
so of the store, and none needs it. A temporary counts as valid by its content alone,
which its act gave (`temporary_valid`). -/

/-- The arrival where the store still has a reference under the name `b`, to the whole
array, of a binding that has ended. -/
def stale : ArrivalAt σ :=
  let s := storeOf [("x", .ref (pl "obj")), ("obj", .owned (arrV [1, 2])), ("b", .ref (pl "obj"))]
  { entered with store := s, entry := s, history := ([rootOf "x"] : List Root) }

/-- `resolved` from that arrival. -/
def besideStale (again : Bool) (zs : List Int) : Option (Bool × Bool × Bool) :=
  (takeActs (values zs) start (before again zs) stale (values zs)).map fun (a, v) =>
    let st := start.applyAll (before again zs)
    (referenceValid st a v "b", selectsB st v a.store "b", refusesB st v a "b")

-- The temporary refers to the element its act took, whatever the store has under its name.
#guard besideStale false [] == some (true, true, false)
-- Once the write has ended it, it still has its content, and the write through it is
-- refused because it does not resolve. A binding of it is refused by `judged` above,
-- which reads no store.
#guard besideStale true [] == some (true, false, true)

/-- Change only the physical binding bearing the projection's name.
The projected element must still resolve in the array, not at that binding. -/
def projectedCopy (again : Bool) : Option (List Bool) := do
  let acts := literals [] ++ [whole, part] ++ if again then [replaced] else []
  let (a, v) ← takeActs (values []) start acts stale (values [])
  let st := start.applyAll acts
  let name := "p"
  let some place := a.place name | none
  guard (place == pl name)
  let inserted := Held.owned (u 9)
  let copy := { a with store := a.store.setRoot place.root (some inserted) }
  let check := fun b : ArrivalAt σ =>
    !heldReferenceValid st b v name && referenceValid st b v name
  return [((a.place name).bind a.store.get?).isNone,
    sameHeld ((copy.place name).bind copy.store.get?) (some inserted),
    (st.holdersOf name).isEmpty, st.temporaryReference (st.canon name),
    (contentIn (evalAll σ v st) (st.canon name)).isSome, check a, check copy,
    selectsB st v a.store name, selectsB st v copy.store name,
    resolvesB st v a name, resolvesB st v copy name]

#guard projectedCopy false == some [true, true, true, true, true, true, true, true, true, true, true]
#guard projectedCopy true == some [true, true, true, true, true, true, true, false, false, false, false]

/-- After a binding `r` has it: whether it counts as valid where the bindings of
`history` have not ended, and whether it is a temporary still. -/
def onceHeld (history : List Root) : Option (Bool × Bool) :=
  (takeActs (values [5]) start (before false [5]) stale (values [5])).map fun (a, v) =>
    let st := (start.applyAll (before false [5])).perform kept
    let element := Held.ref ((pl "obj").below (σ.toRelSetting.slotPath (T.arr u64) 0))
    let a := { a with store := a.store.setRoot (rootOf "r") (some element), history }
    (referenceValid st a v "b", st.temporaryReference (st.canon "b"))

-- A reference that a binding holds ends with it. It is no temporary, so its content does
-- not count.
#guard onceHeld [rootOf "x", rootOf "r"] == some (true, false)
#guard onceHeld [rootOf "x"] == some (false, false)
#guard onceHeld [rootOf "x", rootOf "b"] == some (false, false)

/-! ## Which acts an edge has -/

/-- `let k = w;` -/
def local_ : Act σ := .declare "k" "k" "w" "k1"

-- A binding of the function's own is consumed whole, no part of it, no referent of a
-- parameter, and nothing through a reference [OWN-1].
#guard start.edgeAct (.write "x" [] .consumed "x2") && judged [local_, .write "k" [] .consumed "k2"] == (true, true)
#guard !start.edgeAct (.write "k" [.index "i"] .consumed "k2")
#guard !start.edgeAct (.write "x^" [] .consumed "x2")
#guard !start.edgeAct (.through "b" [] .consumed "x2") && start.edgeAct (.through "b" [] (.value "w") "x2")
-- What a call leaves is the call's own [EFF-1].
#guard !start.edgeAct (.write "x^" [] .effect "x2") && start.edgeAct (.write "x^" [] (.value "z") "x2")
#guard !start.edgeAct (.through "b" [] .effect "x2")
-- No edge gives a constant a root.
#guard !start.edgeAct (.constant "c" "LIMIT") && start.edgeAct (.lit "c" (u 0) u64)
-- A parameter's referent has no scope that ends, and no binding has its name.
#guard !start.edgeAct (.leave "x^") && start.edgeAct (.leave "k")
#guard !start.edgeAct (.declare "q" "q^" "w" "q1") && start.edgeAct (.declare "q" "q" "w" "q1")
-- An edge asks this of each of its acts.
#guard judged [.leave "x^"] == (true, false)
#guard !(judged [local_, .declare "q" "q^" "w" "q1"]).2 && judged [local_, .declare "q" "q" "w" "q1"] == (true, true)

/-! ## What a run is taken of -/

/-- Whether a run is formed of a reference `p` that reads a version of the type `ty`: by
the root's path (`.formRange`), and by the value of `p` (`.slice`). -/
def ofVersion (ty : T) (version : Ver) : Bool × Bool :=
  let st := start.applyAll (literals [5, 6] ++ [run])
  let st := (st.addNode "J" (.ver version) ty).addNode "p" (.val (.read "J" [])) ty
  (st.actsFormed [.formRange "s" "count" "x^" [] arrTy (.interval .contiguous "i" "j" (some "p")) (lit 1)],
    st.actsFormed [.slice "s" "count" "p" .contiguous "i" "j" arrTy (lit 1)])

#guard ofVersion arrTy (.value "run") == (true, true)
-- A run of a reference that a join chose is taken by its value only.
#guard ofVersion arrTy (.joined "J" ["run"]) == (false, true)
-- One of the inputs has no known place, or the run it is taken of has another type.
#guard ofVersion arrTy (.joined "J" ["run", "w"]) == (false, false)
#guard ofVersion (T.ref u64) (.value "run") == (false, false)

/-! ## What a loop is entered with -/

-- A value written to a whole root is the root's version itself. After a write through a
-- reference the root's version is the one that chooses what was written.
#guard (start.applyAll (literals [5, 6] ++ [replaced])).wholeValues
#guard (start.applyAll (literals [5, 6] ++ [whole, .through "a" [] (.value "z") "x2"])).wholeValues
-- A version that writes one to a whole older version is refused.
#guard
  let st := start.applyAll (literals [5, 6])
  !((st.addNode "x1" (.ver (.write "entry x^" [] (.value "z"))) (T.arr u64)).setRoot "x^" "x1").wholeValues

end EndedTemporaries
