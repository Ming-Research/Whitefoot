import Whitefoot.DescribeProof.Returns.SelectionBase
import Whitefoot.DescribeProof.Returns.SelectedMoves
import Whitefoot.DescribeProof.SavedPlaces.EntriesRead
import Whitefoot.ChapterSettingProof.SelectionLayout
import Whitefoot.DescribeProof.HeldReferences.EntryParts
import Whitefoot.DescribeProof.SavedPlaces.Projected
import Whitefoot.DescribeProof.SavedPlaces.LocatedTransfers
import Whitefoot.DescribeProof.Returns.PassedLocations
import Whitefoot.DescribeProof.SavedPlaces.FirstSelection
import Fixtures.SelectedAddresses
import Whitefoot.StateProof.Header.SelectionOverlay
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

open Addresses

#print axioms DescribeProof.Returns.selection_move_store
#print axioms DescribeProof.Returns.SelectedOperand.move
#print axioms DescribeProof.Returns.selected_move
#print axioms DescribeProof.Returns.OrdinarySelection.after_arguments
#print axioms DescribeProof.Returns.SelectedOperand.after_quiet
#print axioms DescribeProof.Returns.SelectedOperand.within
#print axioms SavedInput.NamesHeld.selected_of_bases
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.argument
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.ordinary_within
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.of_referent
#print axioms DescribeProof.SavedPlaces.ObservedAlong.present
#print axioms ReferentVersions.BelowCut.along
#print axioms ReferentVersions.ComparedAt.present
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.formal_from_row
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.formal_of_values
#print axioms DescribeProof.SavedPlaces.selection_entering
#print axioms SavedInput.NamesSelection.saved
#print axioms SavedInput.NamesSelection.atSummary
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.first_saved
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.next_saved
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.summaryVersion
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.first_at
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.next_at
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.atVisit
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.chosenAtVisit
#print axioms DescribeProof.SavedPlaces.SelectedNames.locatedAtVisit
#print axioms DescribeProof.SavedPlaces.LocatedSelection.argument
#print axioms DescribeProof.SavedPlaces.LocatedSelection.quiet
#print axioms DescribeProof.SavedPlaces.LocatedSelection.copied
#print axioms DescribeProof.SavedPlaces.LocatedSelection.atJoin
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.summaryAt
#print axioms DescribeProof.SavedPlaces.SelectionAt.carried
#print axioms DescribeProof.SavedPlaces.SelectionAt.argument
#print axioms DescribeProof.SavedPlaces.entering_selection
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.next_selection
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.first_placed
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.next_placed
#print axioms SavedInput.NamesSelection.backedge_placed
#print axioms DescribeProof.SavedPlaces.SelectionOrigin.carried
#print axioms DescribeProof.SavedPlaces.SelectedNames.atJoin
#print axioms DescribeProof.SavedPlaces.SelectedNames.quiet
#print axioms DescribeProof.SavedPlaces.SelectedNames.copied
#print axioms DescribeProof.SavedPlaces.SelectedNames.argument
#print axioms DescribeProof.SavedPlaces.NamedCase.argument
#print axioms DescribeProof.Returns.ArgumentLocation.heldWithin
#print axioms DescribeProof.Returns.passedWithin_of_locations
#print axioms DescribeProof.Returns.ArgumentLocation.of_selection
#print axioms DescribeProof.HeldReferences.entries_parts
#print axioms DescribeProof.SavedPlaces.entries_origin
#print axioms DescribeProof.SavedPlaces.entries_located
#print axioms DescribeProof.SavedPlaces.located_argument

/-- A successful lookup in the captured keys suffices even when the
table has never had a stored entry. -/
example (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey) (hit : keys.keys[i]? = some key) :
    selectedAddress keys (Int.ofNat i) = some (table.entry key, [Layout.slots, Sparse.index key]) := by
  unfold selectedAddress
  exact NamedPlaces.captured_address (σ := ChapterSettingCases.input.chapterSetting) (q := [])
    (p := table) (el := MT.owned (Ty.option Ty.u8))
    (fun _ _ _ h => by cases h) rfl rfl hit rfl rfl

/-- A sparse table at the right offset alone does not identify a map
parent. The same table can be under an aggregate with the wrong tag. -/
private def wrongParent : Owned :=
  .agg true 1 (.full .unit (.full (.int 64 false 0) (.full .unit
    (.full (.keyed (.nil false)) (.full (.keyed (.nil true)) .nil)))))

example : (Owned.emptyMap 0).at? [Layout.slots] = wrongParent.at? [Layout.slots] ∧
    NamedPlaces.MapParent (.emptyMap 0) [] ∧ ¬ NamedPlaces.MapParent wrongParent [] := by
  refine ⟨rfl, ⟨true, .full .unit (.full (.int 64 false 0) (.full .unit
    (.full (.keyed (.nil false)) (.full (.keyed (.nil true)) .nil)))), rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, eq, _⟩
  cases eq

/-- The stored slots alone cannot distinguish these two roots.
The fit of the map rules out the other tag before choosing any key. -/
example {I : ChapterInput} {ty el : MT} (entry : entryTy I.chapterSetting ty = some el) :
    I.chapterSetting.typed wrongParent ty ≠ true := by
  intro typed
  have tag := (ChapterInput.typed_entry_layout (I := I) entry typed).1
  cases tag

private def byteMap := MT.owned (Ty.prelude "ConcurrentHashMap" [Ty.u8])

#guard ChapterSettingCases.input.chapterSetting.typed (.emptyMap 0) byteMap
#guard !ChapterSettingCases.input.chapterSetting.typed wrongParent byteMap

example (w : Owned) (q : Path) (found : w.at? q = some (.emptyMap 0)) :
    (w.at? q).bind Owned.tag? = some 0 ∧
      ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s) := by
  exact ChapterInput.typed_entry_at (I := ChapterSettingCases.input) (ty := byteMap)
    (el := MT.owned (Ty.option Ty.u8)) rfl ⟨_, found, rfl⟩

/-- The first projected element is the map itself. The sparse table
is below that element, even with no stored entries. -/
private def projectedMap : Owned := .agg false 0 (.full (.emptyMap 0) .nil)

example (laws : StateLaws ChapterSettingCases.input.chapterSetting) {view : MT}
    (elem : ChapterSettingCases.input.chapterSetting.element view = some byteMap)
    (based : ReadBase ChapterSettingCases.input.chapterSetting view (some projectedMap) true) :
    (projectedMap.at? [0]).bind Owned.tag? = some 0 ∧
      ∃ s, projectedMap.at? [0, Layout.slots] = some (.keyed s) := by
  let l : HeaderLoc := { root := "grid", steps := [.place (.index "*")] }
  have n : NamedPlaces.Named ChapterSettingCases.input.chapterSetting l true projectedMap view [] byteMap [0] := by
    have named := DescribeProof.SavedPlaces.projected_element
      (σ := ChapterSettingCases.input.chapterSetting) (w := projectedMap) (k := 0) (i := "*")
      (by decide) elem
    exact ⟨named.1, named.2⟩
  have typed := n.typed_at laws based (fun _ => List.cons_ne_nil _ _)
    (m := .emptyMap 0) rfl
  exact ChapterInput.typed_entry_at (I := ChapterSettingCases.input) (w := projectedMap) (ty := byteMap)
    (el := MT.owned (Ty.option Ty.u8)) (q := [0]) rfl ⟨_, rfl, typed⟩

/- An ordinary projection may stop at the map. Continuing through
its sparse table needs the keyed location proof for any index. -/
example (k : Nat) (tail : Path) :
    ¬ NamedPlaces.Stands (some projectedMap) ([0, Layout.slots] ++ k :: tail) := by
  intro stands
  obtain ⟨_, _, _, parent, _⟩ := stands [0, Layout.slots] k tail rfl
  have keyed : ∃ s, projectedMap.at? [0, Layout.slots] = some (.keyed s) := ⟨_, rfl⟩
  obtain ⟨s, atSlots⟩ := keyed
  rw [Option.bind_some, atSlots] at parent
  cases parent

/- Even with no keys, the same selectors cannot disguise a change
of the map's physical place. -/
example (p q : Place) (different : p ≠ q) (selectors : List Place) :
    (Sel.entries p {}).capture selectors ≠ (Sel.entries q {}).capture selectors := by
  intro eq
  exact different (congrArg RunBase.toPlace (Held.range.inj eq).1)

/-- The empty selection has a capture. A missing argument has neither
kind of location, even if there would be no entries to enumerate. -/
example {σ : StateSetting} (st : State σ) (v : SValuation) (r ver : String) (t : RefTarget)
    (missing : contentIn (evalAll σ v st) (st.canon r) = none) :
    ¬ DescribeProof.Returns.ArgumentLocation st v r t ver := by
  intro location
  cases location with
  | ordinary _ read _ => rw [missing] at read; cases read
  | entries read _ _ _ _ _ _ _ => rw [missing] at read; cases read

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

/-- The former aggregate-only comparison fails at the parent itself. -/
example : (shapeAt (some (cellsAt97 7)) []).join.isSome = false ∧
    (writeShapeAt (some (cellsAt97 7)) []).join.isSome = true := by
  exact ⟨rfl, rfl⟩

/-- A call updates the payload through the same sparse key. A table
with a different default cannot supply the entry. -/
example :
    let before := cellsAt97 7
    let after := cellsAt97 41
    let path := [Sparse.index [97], 0]
    writesAlike before after path = true ∧
    after.takePart path before = some after ∧
    takeShared after before path = after ∧
    writesAlike before (.keyed (.nil true)) [Sparse.index [97]] = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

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

example : takeFrom (cellsAt97 41) (cellsAt97 7) [Sparse.index [97], 0] = cellsAt97 41 := by
  rfl

/- Take only the payload at the existing key. The other key is None
on entry and Some in the store, so copying the slots would change it. -/
#eval show IO Unit from do
  let σ := ChapterSettingCases.input.chapterSetting
  let ty := MT.owned (Ty.prelude "ConcurrentHashMap" [Ty.u8])
  let change : ChangedPlace := { path := [.index "*", .payload "Some" "value"] }
  let key := [Layout.slots, Sparse.index [97]]
  let other := [Layout.slots, Sparse.index []]
  let val := fun (n : Int) => Owned.agg false 1 (.full (.int 8 false n) .nil)
  let some before := (Owned.emptyMap 0).setAt key (some (val 7))
    | throw (IO.userError "cannot initialize selected entry")
  let some after := (before.setAt key (some (val 41))).bind (·.setAt other (some (val 9)))
    | throw (IO.userError "cannot initialize store")
  let result := headerOverlay σ false before after ty [change]
  let checks := [change.partsIn σ false before ty == [key ++ [0]],
    result.at? key == some (val 41), result.at? other == before.at? other,
    result.at? other != after.at? other]
  unless checks == [true, true, true, true] do
    throw (IO.userError s!"header payload, selected and unrelated entries: {checks}")

example : takeFrom (.keyed (pairAtZero 41 42)) (.keyed (pairAtZero 7 9)) [0, 0, 0] =
    .keyed (pairAtZero 41 9) := by rfl

/-- Equal room leaves both old elements in place. -/
example : roomFrom (.keyed (pairAtZero 41 42)) (.keyed (pairAtZero 7 9)) [0, 0] =
    .keyed (pairAtZero 7 9) := by rfl

private def underKey (ps : Parts) : Owned :=
  .keyed (.cell 0 (.full (.agg false 0 ps) .nil) emptySlots)

example : roomFrom (underKey (.full (.int 8 false 41) .nil)) (underKey .nil) [0, 0] =
    underKey (.vacant .nil) := by rfl

/- A member copy can have an implicit Some(7). A write can materialize
Some(41) without changing the tag. This is a local content comparison,
not a typed Map or an execution of an accepted program. -/
private def implicitSeven : Owned := .keyed (.nil (.filled (.int 8 false 7)))
private def explicitFortyOne : Owned :=
  .keyed (.cell 0 (.full (.int 8 false 41) .nil) (.nil (.filled (.int 8 false 7))))

private def changePayload : ChangedPlace := { path := [.index "*", .payload "Some" "value"] }

open HeaderPlaces in
example (σ : StateSetting) (ty el byte : σ.Ty) (slot : σ.wildElement ty = some el)
    (variants : σ.variants el = some ["None", "Some"])
    (field : σ.payloadField el "Some" "value" = some (0, byte)) :
    DiffersAt (namedAt σ [changePayload] true ty) (roomsAt σ [changePayload] true ty)
        implicitSeven explicitFortyOne ∧
    headerOverlay σ true implicitSeven explicitFortyOne ty [changePayload] = explicitFortyOne ∧
    ¬ TakesAt (namedAt σ [changePayload] true ty)
      ((changePayload.partsIn σ true implicitSeven ty).foldl (takeFrom explicitFortyOne) implicitSeven)
      explicitFortyOne := by
  have put : implicitSeven.setAt [0, 0] (some (.int 8 false 41)) = some explicitFortyOne := by rfl
  have named : namedAt σ [changePayload] true ty (tagsTo (some implicitSeven) [0, 0]) := by
    refine ⟨changePayload, List.mem_cons_self, [(none, 0), (some 1, 0)], [], rfl, ?_⟩
    change TagNames σ changePayload true ty [(none, 0), (some 1, 0)]
    refine .part (t := byte) rfl (by intro x; simp [changePayload]) ?_
    exact .index (b := []) (e := (none, 0)) slot rfl
      (.payload variants field rfl (.here false byte))
  constructor
  · exact (DiffersAt.same implicitSeven).write named put
  have withKeys : changePayload.partsIn σ true implicitSeven ty
      (explicitFortyOne.storedKeys (explicitFortyOne.size + 1)) = [[0, 0]] := by
    change changePayload.partsIn σ true implicitSeven ty [0] = _
    change (wildParts σ true (some implicitSeven) ty [.index "*", .payload "Some" "value"] [0]).map Prod.fst = _
    rw [wildParts, slot]
    simp only [implicitSeven, slotsBelow, ↓reduceIte, Option.bind_some, Owned.at?, Owned.wildNumbers,
      Sparse.keys, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [wildParts, variants, field]
    rfl
  constructor
  · change (changePayload.partsIn σ true implicitSeven ty
      (explicitFortyOne.storedKeys (explicitFortyOne.size + 1))).foldl (takeFrom explicitFortyOne)
        implicitSeven = explicitFortyOne
    rw [withKeys]; rfl
  have old : changePayload.partsIn σ true implicitSeven ty = [] := by
    simp [ChangedPlace.partsIn, ChangedPlace.fromEach, ChangedPlace.partsFrom, changePayload, wildParts,
      slot, slotsBelow, implicitSeven, Owned.at?, Owned.wildNumbers, Owned.partNumbers, Sparse.keys]
  have skipped : (changePayload.partsIn σ true implicitSeven ty).foldl (takeFrom explicitFortyOne)
      implicitSeven = implicitSeven := by rw [old]; rfl
  rw [skipped]
  intro takes
  have eq := takes [0, 0] named (setAt_reaches put) (by rfl)
  change some (Owned.int 8 false 7) = some (Owned.int 8 false 41) at eq
  cases eq

end

end SelectionLoop
