import Fixtures.DescriptorPrograms

/-!
# Where a run starts, and that none is taken of a map [REF-4, PRE-1]

The base of a run is the place its range step applies to, also where the step selects no
element. So the target of an interval, a page, a segment or `all` fits a run with that base and
no other, though an empty run has no element that tells the two apart. The base is given here
as the place of the storage in the value, not read from what the model makes.

A map's entries are reached by a key. Its reference origin is not `range`, so no interval of
one is formed, also where the reference's type has the element type of the map's entries.
-/

namespace Kernel.RunStartsTesting

open ReadProgram DescriptorPrograms
open DescriptorTests (binding store segs)
open ChapterSettingCases (σ ownTy byte)

local instance : DecidableEq Ty := Ty.decEq

/-- Names for the endpoints 0 to 3, and the owner of a value of the type. -/
def state (base : Ty) : State σ :=
  { roots := [("owner", "v")],
    nodes := ⟨"v", .ver .base, .owned base⟩ ::
      (List.range 4).map fun k => ⟨s!"n{k}", .val .own, .owned Ty.u64⟩ }

def run64 : MT := .ref (.run false Ty.u64)

/-- Whether the one target the formation gives fits the run `h`, where the owner has `w`. None
where the formation is refused. -/
def fits (base : Ty) (w : Owned) (path : SPath) (ty : MT) (selector : Capture) (h : Held) : Option Bool := do
  let st := state base
  let act : Act σ := .formRange "r" "size" "owner" path ty selector (.lit 64 false 0)
  guard (σ.typed w (.owned base) && st.WellFormed && act.formedIn st)
  let after := st.perform act
  let v : SValuation :=
    { base := fun _ => some w, took := fun _ => none
      place := fun x => if x == "owner" then some (binding "owner") else none
      own := fun x => ((List.range 4).map fun k => (s!"n{k}", Held.owned (u64V k))).lookup x }
  let [t] := after.targetsOf after.nodes.length "r" | none
  return t.fits σ v (evalAll σ v after) after.tyOf h

/-- A run of these slots of the storage at `at_`, with the base `b`. -/
def runOf (at_ b : Place) (slots : List Nat) : Held :=
  .range (b.run.advance (slots.headD 0)) (slots.map fun j => at_.below (Layout.slotPath j)) []

def owner : Place := binding "owner"

/-- Other places a base could be: another root, a slot of the storage, a place beside it. -/
def elsewhere (at_ : Place) : List Place := [binding "other", at_.below (Layout.slotPath 0), at_.below [7]]

/-- Fits at the storage, and nowhere else. -/
def exact (base : Ty) (w : Owned) (path : SPath) (ty : MT) (selector : Capture) (at_ : Place) (slots : List Nat) : Bool :=
  fits base w path ty selector (runOf at_ at_ slots) == some true &&
    (elsewhere at_).all fun b => fits base w path ty selector (runOf at_ b slots) == some false

def interval (lo hi : Nat) : Capture := .interval .contiguous s!"n{lo}" s!"n{hi}" none

def arr := Ty.prelude "Array" [Ty.u64] [.lit 3]
def three := Owned.fullArray [u64V 1, u64V 2, u64V 3]
/-- Three segments with no element. -/
def noneIn := L3.segmentsMake [0, 0, 0] (u64V 5)
/-- `head` is the first field, of two bytes. -/
def pair := Owned.agg false 0 (.ofList [some (.fullArray [byte 1, byte 2]), some (.int 16 false 3)])
def run8 : MT := .ref (.run false Ty.u8)

-- No element: an interval at the start, inside and at the end, a page, a segment and all of them.
#guard [0, 1, 3].all fun k => exact arr three [] run64 (interval k k) owner []
#guard exact (ownTy "Pair") pair [.field "head"] run8 (interval 1 1) (owner.below [0]) []
#guard exact pg (.fullArray []) [] run64 (.page "n0") owner []
#guard exact seg segs [] run64 (.segment "n1") owner []
#guard exact seg noneIn [] run64 .all owner []
-- With elements, which are the right ones in each case.
#guard exact arr three [] run64 (interval 1 3) owner [1, 2]
#guard exact (ownTy "Pair") pair [.field "head"] run8 (interval 0 2) (owner.below [0]) [0, 1]
#guard exact pg pageValue [] run64 (.page "n0") owner [0, 1]
#guard exact seg segs [] run64 (.segment "n2") owner [2, 3, 4]
#guard exact seg segs [] run64 .all owner [0, 1, 2, 3, 4]
-- A selection by keys is no run of storage.
#guard fits arr three [] run64 (interval 1 1) (.range owner.keyedBase [] []) == some false
-- The elements are still compared.
#guard fits arr three [] run64 (interval 1 3) (runOf owner owner [0, 1]) == some false

/-! ## A map -/

def table := Ty.prelude "ConcurrentHashMap" [Ty.u8]

/-- Whether an interval of the whole owner is formed, for a reference to a run of the
storage's own elements. None where the storage has no elements. -/
def intervalFormed (base : Ty) : Option Bool := do
  let tc ← σ.rangeCells
  let .owned el ← tc.elem (.owned base) | none
  return (Act.formRange (σ := σ) "r" "size" "owner" [] (.ref (.run false el)) (interval 0 1) (.lit 64 false 1)).formedIn
    (state base)

#guard (state table).WellFormed
#guard intervalFormed table == some false
#guard [arr, Ty.prelude "Slots" [Ty.u64] [.lit 4]].all fun t => intervalFormed t == some true

end Kernel.RunStartsTesting
