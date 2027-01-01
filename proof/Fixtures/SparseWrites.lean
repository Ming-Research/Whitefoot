import Fixtures.ChapterInput
import Whitefoot.StateProof.Header.NamedEntries
import Whitefoot.StateProof.Header.KeyReach
import Whitefoot.StateProof.Header.SparseOverlay

namespace SelectionLoop

open Kernel

/-! ## A payload write under a wildcard entry [STATE-3, STATE-5]

As in eff1-pos-entries-indexed-payload-row-one-object, the selected
entry holds Some(7), then Some(41). At the slot sequence the changed
path has two steps, any key followed by the payload. It cannot name
the slot sequence itself or the tag of the entry. -/

section
open StateProof

/-- Both keys are absent. Their order in the capture differs from
their order by slot number. The map itself has no integer index. -/
private def table : Place := .binding ([], 0) "table"

private def selectedAddress (keys : Prelude.KeySet) (i : Int) : Option (Place × Path) :=
  let src : RangeSource := ⟨"table", "picked", none, []⟩
  let view : MT := .ref (.one (Ty.prelude "Entries" [Ty.u8]))
  src.address ChapterSettingCases.input.chapterSetting (fun _ => some i) (some table) none
    (some ((Sel.entries table keys).capture [])) (some view) (some (.emptyMap 0)) [.index "i"]

/-- A successful lookup in the captured keys suffices even when the
table has never had a stored entry. -/
example (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey) (hit : keys.keys[i]? = some key) :
    selectedAddress keys (Int.ofNat i) = some (table.entry key, [Layout.slots, Sparse.index key]) := by
  unfold selectedAddress
  exact NamedPlaces.captured_address (σ := ChapterSettingCases.input.chapterSetting) (q := [])
    (p := table) (el := MT.owned (Ty.option Ty.u8))
    (fun _ _ _ h => by cases h) rfl rfl hit rfl rfl

private def ordered : Prelude.KeySet := ⟨2, 17, [[97], []]⟩

example : selectedAddress ordered 0 = some (table.entry [97], [Layout.slots, Sparse.index [97]]) := by rfl
example : selectedAddress ordered 1 = some (table.entry [], [Layout.slots, Sparse.index []]) := by rfl
example : selectedAddress ordered 2 = none := by rfl
example : selectedAddress ordered (-1) = none := by rfl
example : selectedAddress {} 0 = none := by rfl

private def selectedWithin (h : Held) (t : Ty := Ty.u8) : Bool :=
  let loc : HeaderLoc := { root := "table", steps := [.run .entries], mode := some .run }
  let src : RangeSource := ⟨"table", "picked", none, [loc]⟩
  let view : MT := .ref (.one (Ty.prelude "Entries" [t]))
  src.within ChapterSettingCases.input.chapterSetting (some table) none (some h) (some view)
    (some (.owned (Ty.prelude "ConcurrentHashMap" [Ty.u8]))) (some (.emptyMap 0))

example : selectedWithin ((Sel.entries table ordered).capture []) = true := by rfl
example : selectedWithin ((Sel.entries table {}).capture []) = true := by rfl
example : selectedWithin ((Sel.entries table ordered).capture []) Ty.u64 = false := by rfl
example : selectedWithin (.range table.keyedBase [table.entry [], table] []) = false := by rfl
example : selectedWithin ((Sel.entries (.binding ([], 0) "other") ordered).capture []) = false := by rfl

/-- Isolate the second address check from the formation of a reference.
The same capture is used for the machine selector and the version. -/
private def addressChecks (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey) : List Bool :=
  let σ := ChapterSettingCases.input.chapterSetting
  let view := Ty.prelude "Entries" [Ty.u8]
  let map := Ty.prelude "ConcurrentHashMap" [Ty.u8]
  let st : State σ := { roots := [("table", "m")], nodes := [
    ⟨"i", .val (.lit (.int 64 false i)), .owned Ty.u64⟩,
    ⟨"picked", .val .own, .ref (.one view)⟩, ⟨"m", .ver .base, .owned map⟩] }
  let cap := (Sel.entries table keys).capture []
  let v : SValuation := {
    base := fun _ => some (.emptyMap 0)
    own := fun _ => some cap
    place := fun _ => some table
    took := fun _ => none }
  let src := st.rangeSource "table" "picked"
  let memo := evalAll σ v st
  let path := [SStep.index "i"]
  let expected := table.entry key
  let target : RefTarget := {
    root := "table", ver := "m", path := [], cond := []
    capture := .entries "m" "keys" }
  let store : Store := { roots := [(table.root, .owned (.emptyMap 0))] }
  [selectedPlace σ store (contentIndex memo) (.owned view) cap path == some expected,
   selectedAddress keys i == some (expected, expected.path),
   selectedWithin cap,
   rangeAddress σ st v src path == some (expected, expected.path),
   throughPlace σ st v store "picked" target path == some expected]

private def checkAddress (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey)
    (expected : List Bool) : IO Unit := do
  let actual := addressChecks keys i key
  unless actual == expected do
    throw (IO.userError s!"index {i}, key {repr key}: {actual}, expected {expected}")

#eval checkAddress ordered 0 [97] [true, true, true, true, true]
#eval checkAddress ordered 1 [] [true, true, true, true, true]
#eval checkAddress ordered 0 [] [false, false, true, false, false]
#eval checkAddress ordered 2 [] [false, false, true, false, false]
#eval checkAddress {} 0 [] [false, false, true, false, false]

private def at97 (v : Int) : Sparse :=
  .cell (Sparse.index [97]) (.full (.int 8 false v) .nil) (.nil false)

private def cellsAt97 (v : Int) : Owned := .keyed (at97 v)

/-- A final wildcard names the table before any key has been stored.
The same map still has no ordinary integer element. -/
example (σ : StateSetting) (laws : StateLaws σ) (ty el : σ.Ty) (entry : σ.entry ty = some el) :
    σ.element ty = none ∧
    ({ path := [.index "*"] } : ChangedPlace).partsFrom σ false (.emptyMap 0) ty = [[Layout.slots]] := by
  have ordinary := (laws.entry_alone ty el entry).1
  have wild : σ.wildElement ty = some el := by
    rw [StateSetting.wildElement, ordinary]
    exact entry
  exact ⟨ordinary, by simp [ChangedPlace.partsFrom, wildParts, slotsBelow, wild, laws.entry_slots ty el entry]⟩

/-- The first insertion succeeds where a finite walk of old cells
cannot list the key, even for the empty byte string. -/
example (i : Nat) :
    ReachesWithKeys (.emptyMap 0) [Layout.slots, i] ∧
      ¬ HeaderPlaces.ListedIn (some (.emptyMap 0)) [Layout.slots, i] := by
  obtain ⟨_, set⟩ := Option.isSome_iff_exists.mp (show ((Owned.emptyMap 0).setAt [Layout.slots, i]
    (some (.agg false 1 (.full (.int 8 false 7) .nil)))).isSome = true by rfl)
  have reach := setAt_reaches set
  refine ⟨reach, fun listed => ?_⟩
  have mem := reach.listed.mp listed [Layout.slots] i (List.prefix_refl _) (.nil false) rfl
  exact List.not_mem_nil mem

/-- The same version operation that inserts a previously unstored key
can remove it, leave a hole, or refuse an ill-typed slot representation. -/
example :
    let m := Owned.emptyMap 0
    let q := [Layout.slots, Sparse.index []]
    let byte := Owned.int 8 false 7
    let val := Owned.agg false 1 (.full byte .nil)
    let put := m.writeAt q (some val)
    (put.bind fun w => w.at? q) = some val ∧
    (put.bind fun w => w.writeAt q (some (.agg false 0 .nil))) = some m ∧
    (put.bind fun w => (w.writeAt q none).map fun h => h.at? q) = some none ∧
    m.writeAt q (some byte) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- A wildcard payload update preserves the variant even when the other
table contains a new entry, a removal or a consumed slot. -/
example : (at97 7).overlay (at97 41) (Sparse.payloadFrom []) = some (at97 41) := by rfl

private def emptySlots : Sparse := .nil false
private def consumed : Sparse := .cell (Sparse.index [97]) .nil emptySlots

example : emptySlots.overlay (at97 41) (Sparse.payloadFrom []) = some emptySlots := by rfl
example : (at97 7).overlay emptySlots (Sparse.payloadFrom []) = some (at97 7) := by rfl
example : consumed.overlay (at97 41) (Sparse.payloadFrom []) = some consumed := by rfl
example : (at97 7).overlay consumed (Sparse.payloadFrom []) = some (at97 7) := by rfl

private def beside97 (v : Int) : Sparse :=
  .cell (Sparse.index [97]) (.full (.int 8 false v) .nil)
    (.cell 0 (.full (.int 8 false 9) .nil) emptySlots)

example : (beside97 7).overlay (at97 41) (Sparse.payloadFrom []) = some (beside97 41) := by rfl

/- Whole entries can be added and removed. A raw integer cannot occupy
an Option slot. -/
example : emptySlots.overlay (at97 41) (fun _ b => b) = some (at97 41) := by rfl
example : (at97 7).overlay emptySlots (fun _ b => b) = some emptySlots := by rfl
example : (at97 7).overlay emptySlots (fun _ _ => some (.int 8 false 41)) = none := by rfl

/- A suffix below the payload replaces only the selected field. -/
private def pairAtZero (x y : Int) : Sparse :=
  .cell 0 (.full (.agg false 0 (.full (.int 8 false x) (.full (.int 8 false y) .nil))) .nil) emptySlots

example : (pairAtZero 7 9).overlay (pairAtZero 41 42) (Sparse.payloadFrom [0]) =
    some (pairAtZero 41 9) := by rfl

example : (cellsAt97 7).setAt [Sparse.index [97], 0] (some (.int 8 false 41)) =
    some (cellsAt97 41) := by rfl

example : (cellsAt97 7).at? [Sparse.index [97]] ≠ (cellsAt97 41).at? [Sparse.index [97]] ∧
    ((cellsAt97 7).at? [Sparse.index [97]]).bind Owned.tag? =
    ((cellsAt97 41).at? [Sparse.index [97]]).bind Owned.tag? := by
  constructor
  · change some (Owned.agg false 1 (.full (.int 8 false 7) .nil)) ≠
      some (Owned.agg false 1 (.full (.int 8 false 41) .nil))
    intro eq
    cases eq
  · rfl

/-- The old aggregate comparison at a keyed node allowed only equality
or a change to the entire node. Neither holds for the payload write. -/
example (N : PlaceSet) (above : ¬ N []) :
    ¬ (N [] ∨ cellsAt97 7 = cellsAt97 41) := by
  rintro (here | eq)
  · exact above here
  · unfold cellsAt97 at eq
    cases eq

/-- Restricting the old comparison to aggregate reach missed this change. -/
example (N : PlaceSet) (above : ¬ N []) :
    ∀ p, N (tagsTo (some (cellsAt97 7)) p) → Reaches (cellsAt97 7) p → HasAbove (cellsAt97 41) p →
      (cellsAt97 7).at? p = (cellsAt97 41).at? p := by
  intro p listed reaches _
  cases p with
  | nil => exact (above listed).elim
  | cons i rest =>
    obtain ⟨_, _, _, at_, _⟩ := reaches [] i ⟨rest, rfl⟩
    change some (cellsAt97 7) = _ at at_
    unfold cellsAt97 at at_
    cases at_

/-- Only the payload of Some and its descendants are listed. -/
private def payloads : PlaceSet := fun path => ∃ i, [(none, i), (some 1, 0)] <+: path

example : DiffersAt payloads (fun _ => False) (cellsAt97 7) (cellsAt97 41) := by
  refine Sparse.payload_differs (a := at97 7) (b := at97 41) (s := at97 41) [] rfl rfl rfl ?_
  intro i x _ tag
  exact ⟨i, by rw [tagsTo_cons, Option.bind_some, tag]; exact List.prefix_refl _⟩

/-- Taking the listed places cannot leave the old payload in the table. -/
example : ¬ TakesAt payloads (cellsAt97 7) (cellsAt97 41) := by
  intro takes
  have reaches : ReachesWithKeys (cellsAt97 7) [Sparse.index [97], 0] :=
    setAt_reaches (w := cellsAt97 41) (y := some (.int 8 false 41)) rfl
  have eq := takes [Sparse.index [97], 0] ⟨Sparse.index [97], List.prefix_refl _⟩ reaches (by rfl)
  change some (Owned.int 8 false 7) = some (Owned.int 8 false 41) at eq
  cases eq

example : takeFrom (cellsAt97 41) (cellsAt97 7) [Sparse.index [97], 0] = cellsAt97 7 := by
  rfl

end

end SelectionLoop
