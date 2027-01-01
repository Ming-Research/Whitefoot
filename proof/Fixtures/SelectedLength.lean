import Whitefoot.DescribeProof.HeldReferences.Proved
import Whitefoot.DescribeProof.SavedPlaces.Whole
import Whitefoot.HeaderPaths
import Fixtures.MapMeasures
import Fixtures.ChapterSetting
import Fixtures.NumberChecks
import Whitefoot.DescribeProof.HeldReferences.NumberFlow
import Whitefoot.DescribeProof.HeldReferences.NumberHeader
import Whitefoot.DescribeProof.HeldReferences.NumberWrites
import Whitefoot.DescribeProof.HeldReferences.NumberActs
import Whitefoot.DescribeProof.HeldReferences.NumberArrival

/-! Selection and borrowing in the opening of the entries length loop [PRE-1, MSR-1]. -/

namespace SelectedLength

open Kernel

/-- info: 'Kernel.selectsSources_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.selectsSources_of

/-- info: 'Kernel.selectsReferences_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.selectsReferences_of

/-- info: 'Kernel.typesReferents_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.typesReferents_of

/-- info: 'Kernel.waysKept_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.waysKept_of

/-- info: 'Kernel.DescribeProof.SavedPlaces.savedPlaces_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kernel.DescribeProof.SavedPlaces.savedPlaces_of

/-- info: 'Kernel.DescribeProof.HeldReferences.WithNumbers.ordinary_paths_on_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kernel.DescribeProof.HeldReferences.WithNumbers.ordinary_paths_on_edge

#print axioms Kernel.WaysKept.target_moves_with_tables

#print axioms Kernel.DescribeProof.HeldReferences.projected_borrow
#print axioms Kernel.DescribeProof.HeldReferences.projected_alias
#print axioms Kernel.DescribeProof.HeldReferences.summary_length
#print axioms Kernel.DescribeProof.HeldReferences.SelectsLength.wait
#print axioms Kernel.DescribeProof.HeldReferences.returned_length
#print axioms Kernel.DescribeProof.HeldReferences.SelectsLength.put
#print axioms Kernel.DescribeProof.HeldReferences.headerPlaced_with_numbers
#print axioms Kernel.DescribeProof.HeldReferences.taken_projected
#print axioms Kernel.DescribeProof.HeldReferences.projected_arrival
#print axioms Kernel.DescribeProof.HeldReferences.projected_input

#print axioms Kernel.DescribeProof.HeldReferences.numbers_borrow
#print axioms Kernel.DescribeProof.HeldReferences.numberEntry_holds
#print axioms Kernel.DescribeProof.HeldReferences.aliveNumbers_join
#print axioms Kernel.DescribeProof.HeldReferences.numberPoint_wait
#print axioms Kernel.DescribeProof.HeldReferences.aliveNumbers_put
#print axioms Kernel.DescribeProof.HeldReferences.opening_numbers

namespace Numbers

local instance : DecidableEq Ty := Ty.decEq

private def m := Place.binding ([], 0) "m"
private def first := Place.binding ([], 0) "first"
private def other := Place.binding ([], 0) "other"
private def table := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def view := Ty.prelude "Entries" [Ty.u8]
private def cells := ChapterSettingCases.input.cells
private def setting := ChapterSettingCases.input.chapterSetting
private def store : Store := { acts := [([], 0)], roots := [(m.root, .owned (.emptyMap 0))] }

/-- The count at the selection's own word (EntriesCounted, supplied by #2259). -/
private def countAgrees (a : Store) (base : Place) (n : Nat) : Bool :=
  a.get? (base.below [Layout.lengths, n]) == some (.owned (.int 64 false n))

/-- L4 locates the length even for an empty selection. A second key set
of equal size gives the same number place with different dependencies. -/
private def wordAgrees (ks : Prelude.KeySet) : Bool :=
  let n := ks.keys.length
  let q := m.below [Layout.lengths, n]
  let sel := Sel.entries m ks
  let root := fun r => if r == m.root then some table else none
  let word := selStep cells (fun _ => 0) store sel (.measure Layout.len)
  cells.entryView view == some (Ty.option Ty.u8) &&
    RowEdit.selectionTyped cells store root view sel &&
    RowEdit.lengthPlace cells store root q &&
    word.map (·.capture [first]) == some (.ref q [first]) &&
    word.map (·.capture [other]) == some (.ref q [other]) &&
    countAgrees store m n

private def sets : List Prelude.KeySet := [{}, MapMeasures.oneKey, MapMeasures.twoKeys]
#guard sets.all wordAgrees

/-- A value that is no map, with another number where a map keeps the number of no entries.
The premise about that number (`EntriesCounted`) is false of it. -/
private def miscounted : Store :=
  let zero := some (u64V 0)
  { acts := [([], 0)], roots := [(m.root,
    .owned (.agg false 0 (.ofList [zero, zero, zero, zero, some (.agg false 0 (.ofList [some (u64V 7)]))])))] }

#guard store.get? (m.below [Layout.lengths, 0]) == some (.owned (u64V 0))
#guard miscounted.get? (m.below [Layout.lengths, 0]) == some (.owned (u64V 7))

#guard countAgrees store m 0
#guard !countAgrees miscounted m 0

/-- The state must find the same place using the declared type. A run of
ordinary elements has no such place. -/
private def lengthAt (ks : Prelude.KeySet) : Bool :=
  let sel := Sel.entries m ks
  let locate := selectedReadPlace setting store (fun _ => none)
  (selectedPlace setting store (fun _ => none) (.owned view) (sel.capture [first]) [.field "len"]).isNone &&
    locate (.owned view) (sel.capture [first]) [.field "len"] ==
    some (m.below [Layout.lengths, ks.keys.length]) &&
    (locate (.owned (.run false (Ty.option Ty.u8))) (.range m.run sel.places []) [.field "len"]).isNone

#guard sets.all lengthAt

private def wrongViews (ks : Prelude.KeySet) : Bool :=
  let sel := Sel.entries m ks
  let locate := selectedReadPlace setting store (fun _ => none)
  let h := sel.capture [first]
  (locate (.owned view) (.range m.run sel.places [first]) [.field "len"]).isNone &&
    (locate (.owned view) (.range other.keyedBase sel.places [first]) [.field "len"]).isNone &&
    (locate (.owned table) h [.field "len"]).isNone &&
    (locate (.owned view) h [.field "cap"]).isNone &&
    (locate (.owned view) h [.field "len", .field "len"]).isNone

#guard sets.all wrongViews

/-- The old scalar remains at its number even after the selecting
binding changes. An update cannot use the same address. -/
private def fromMap (ks : Prelude.KeySet) : Bool :=
  let value := Owned.emptyMap 0
  let n := ks.keys.length
  let word := Held.ref (m.below [Layout.lengths, n]) [first]
  let before := (Sel.entries m ks).capture [first]
  let later := (Sel.entries m MapMeasures.oneKey).capture [other]
  let types := fun x => if x == "map" then some (MT.owned table)
    else if x == "saved" then some (.ref (.one Ty.u64)) else some (.ref (.one view))
  let v : SValuation := { place := fun _ => some m, own := fun _ => none,
                          base := fun _ => none, took := fun _ => none }
  let initial := [("map", some (.owned value : Held)), ("before", some before)]
  let changed := [("saved", some word), ("before", some later)] ++ initial
  let t : RefTarget := { cond := [], root := "m", ver := "map", path := [],
                         capture := .element "before" [.field "len"], entriesLength := true }
  let src : RangeSource := ⟨"m", "saved", none, []⟩
  t.given setting v initial types "made" == some word &&
    t.given setting v changed types "next" == some (.ref (m.below [Layout.lengths, 1]) [other]) &&
    src.read setting v changed types "map" [] == some (.owned (.int 64 false n)) &&
    (src.address setting (fun _ => none) (some m) none (some word) (types "saved") (some value) []).all
      (fun a => !value.partAt a.2) &&
    !value.partAt [Layout.lengths, n] &&
    (src.number setting (some m) none (some before) (types "before") (some (.owned view))
      (some value) [.field "len"]).isNone

#guard sets.all fromMap

/-- `struct State` owns two maps of the same type. -/
private def twoMaps : StateSetting :=
  let decl : Decl := { fields := [{ name := "users", ty := table }, { name := "other", ty := table }] }
  ({ ChapterSettingCases.input with inv := Inventory.of [("State", decl)] } : ChapterInput).chapterSetting

private def stateValue := Owned.agg false 0 (Parts.ofList [some (.emptyMap 0), some (.emptyMap 0)])

private def savedAt (path : SPath) : HeaderLoc :=
  { root := "s", steps := path.shape ++ [.run .entries, .place (.field "len")] }

/-! ## The two descriptions of a saved projection at a loop header -/

private abbrev Paired := HeaderPaths.Steps setting cells MT.ownedTy?

open ChapterSettingCases (arrayT pagedT segmentsT)

private abbrev slice := Ty.run false Ty.u8
private abbrev selected := Ty.option Ty.u8

example : Paired (.owned arrayT) [.run .range, .place (.index "*")]
    [.range arrayT 0 1, .index slice 2] :=
  .run (σ := setting) (u := MT.owned slice) rfl rfl rfl
    ⟨slice, .owned Ty.u8, Ty.u8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (.index rfl rfl rfl rfl .nil)

private abbrev pageElement := Ty.prelude "Array" [Ty.u64] [.lit 128]
private abbrev page := Ty.run false pageElement

example : Paired (.owned pagedT) [.run .page, .place (.index "*")]
    [.page pagedT 0, .index page 1] :=
  .run (σ := setting) (u := MT.owned page) rfl rfl rfl
    ⟨page, .owned pageElement, pageElement, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩
    (.index rfl rfl rfl rfl .nil)

example : Paired (.owned segmentsT) [.run .segment, .place (.index "*")]
    [.segment segmentsT 0, .index slice 1] :=
  .run (σ := setting) (u := MT.owned slice) rfl rfl rfl
    ⟨slice, .owned Ty.u8, Ty.u8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (.index rfl rfl rfl rfl .nil)

example : Paired (.owned segmentsT) [.run .segAll, .place (.index "*")]
    [.segAll segmentsT, .index slice 1] :=
  .run (σ := setting) (u := MT.owned slice) rfl rfl rfl
    ⟨slice, .owned Ty.u8, Ty.u8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (.index rfl rfl rfl rfl .nil)

private theorem entries : HeaderPaths.ResultType setting cells MT.ownedTy? table .entries (.owned view) :=
  ⟨view, .owned selected, selected, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : Paired (.owned table) [.run .entries, .place (.index "*")] [.keys 0, .index view 1] :=
  .run rfl rfl trivial entries (.index rfl rfl rfl rfl .nil)

example : Paired (.owned table) (savedAt []).steps [.keys 0, .measure Layout.len] :=
  .entriesLength rfl entries rfl

-- The selector keeps the header's key identity even for a scalar result.
example : HeaderPaths.Steps twoMaps cells MT.ownedTy? (.owned (ChapterSettingCases.ownTy "State"))
    (savedAt [.field "users"]).steps
    [.field 0, .keys (.header 2 "length" (.binding "s") [.field 0, .keys] 0), .measure Layout.len] :=
  .field rfl (.entriesLength (σ := twoMaps) (u := MT.owned view) rfl
    ⟨view, .owned selected, selected, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

example {σ : StateSetting} {T : Type} (tc : TypeCells T) (own : σ.Ty → Option T) (ty : σ.Ty) :
    ¬ HeaderPaths.Steps σ tc own ty [.place (.field "len")] [.measure Layout.len] := by
  intro h
  cases h

example {σ : StateSetting} {T : Type} (tc : TypeCells T) (own : σ.Ty → Option T) (ty : σ.Ty) :
    ¬ HeaderPaths.Steps σ tc own ty [.run .entries, .place (.field "len")] [.keys 0, .measure Layout.cap] := by
  intro h
  cases h with
  | run _ _ _ _ tail => cases tail

/-- Only the first map of the state is selected. -/
private def nested (ks : Prelude.KeySet) : Bool :=
  let σ := twoMaps
  let root := MT.owned (ChapterSettingCases.ownTy "State")
  let userMap := m.below [0]
  let q := userMap.below [Layout.lengths, ks.keys.length]
  let cap := (Sel.entries userMap ks).capture [first]
  let v : SValuation := { place := fun _ => some m, own := fun _ => none,
                          base := fun _ => none, took := fun _ => none }
  let memo := [("state", some (.owned stateValue : Held)), ("before", some cap)]
  let types := fun x => if x == "state" then some root else some (MT.ref (.one view))
  let t : RefTarget := { cond := [], root := "s", ver := "state", path := [.field "users"],
                         capture := .element "before" [.field "len"], entriesLength := true }
  let loc := savedAt t.path
  let saved := { t with capture := Capture.saved loc, choice := some "length" }
  let rival := (m.below [1]).below [Layout.lengths, ks.keys.length]
  let fits := fun p => saved.fits σ v memo (fun x => if x == "length" then some (MT.ref (.one Ty.u64)) else types x)
    (.ref p [first])
  let placed := saved.placed σ loc (some m) none (some root) (some stateValue) (some (.owned Ty.u64))
  t.given σ v memo types "made" == some (.ref q [first]) &&
    ({ t with path := [.field "other"] } : RefTarget).given σ v memo types "made" == none &&
    -- The path of the saved target tells the two maps apart, and the place alone that it is a number's.
    fits q && !fits rival && placed q && !placed (userMap.below [Layout.slots, ks.keys.length]) &&
      !placed (other.below [Layout.lengths, ks.keys.length])

#guard sets.all nested

/-- Change an entry outside all three key sets, keeping the table in place. -/
private def changedStore (value : Owned) (map : Place) : Option Store := do
  let p := map.entry [42]
  let changed ← value.setAt p.path (some (.agg false 1 (.full (.int 8 false 7) .nil)))
  guard (changed.at? p.path != value.at? p.path)
  return { acts := [([], 0)], roots := [(m.root, .owned changed)] }

-- A call that updates the unrelated entry keeps the whole table,
-- including when the projected run has no slots.
example (ks : Prelude.KeySet) (after : Store) (edit : changedStore (.emptyMap 0) m = some after) :
    WaysKept.TablesKept store after (EntriesWord.mk m ks.keys.length [first]).held := by
  intro w eq _ _ _
  obtain rfl := WaysKept.MapPaths.held_inj eq
  have same : after = (changedStore (.emptyMap 0) m).getD store := by rw [edit]; rfl
  rw [same]
  rfl

/-- At the level of the path search, a sparse sequence lists stored keys,
even past its aggregate part count. -/
private def sparsePaths (s : Sparse) : List Path :=
  (wildParts setting true (some (.keyed s)) (.owned (Ty.prelude "Array" [Ty.u8] [.lit 3]))
    [.index "*"]).map Prod.fst

#guard sparsePaths (.cell 2 (.full .unit .nil) (.nil false)) == [[2]]
#guard sparsePaths (.nil false) == []

/-- The uses of a length whose map is `path` below the owned root, at the
place `map`: a length borrowed from the supplied selection, and one a header
saved. Each has to pass the target check, find the word in the store and read
the number of entries. `rival` is another map of the root. With `cover` the
path is only a known prefix of the map's, as a header saves a holder of several
shapes. A borrow of a length, or of a reference that may name one, is what
`Reader.NoLengthReferences` leaves out. The names of the checks that fail are given. -/
private def ownedUses (σ : StateSetting) (root : σ.Ty) (ref one : σ.Ty) (num : σ.Ty) (value : Owned)
    (path : SPath) (map : Place) (rival : Option (SPath × Place)) (cover : Bool) (ks : Prelude.KeySet) : List String :=
  let q := map.below [Layout.lengths, ks.keys.length]
  let word := Held.ref q [first]
  let s : Store := { acts := [([], 0)], roots := [(m.root, .owned value)] }
  let v : SValuation :=
    { place := fun _ => some m, took := fun _ => none
      base := fun x => if x == "state" then some value else none
      own := fun x => if x == "before" then some ((Sel.entries map ks).capture [first])
        else if x == "holder" || x == "kept" then some word else none }
  let run : RefTarget := { cond := [], root := "s", ver := "state", path, capture := .formal .run }
  let loc : HeaderLoc := if cover then { root := "s", steps := path.shape, cover := true, lengths := true }
    else savedAt path
  let saved := { run with capture := .saved loc, choice := some "holder", entriesLength := !cover,
                          lengths := cover }
  let st : State σ := ((({} : State σ).addNode "state" (.ver .base) root).setRoot "s" "state").addNode
    "before" (.val (.ref [run])) ref
  let borrow : Act σ := .refPart "length" "before" [.field "len"] one
  let formed := borrow.formedIn st
  let refused := !st.formsNoLength [borrow]
  let st := ((st.perform borrow).addNode "holder" (.val .own) one).addNode "kept" (.val (.ref [saved])) one
  let check := fun (ok : Bool) (what : String) => if ok then [] else [what]
  check formed "formation" ++ check refused "premise" ++
  check (!borrow.selectsEntries) "length borrow selects entries" ++
  check (!st.formsNoLength [.refPart "again" "kept" [] one]) "premise of a part" ++ ["length", "kept"].flatMap fun x =>
    match st.targetsOf st.nodes.length x with
    | [t] =>
      let read : Act σ := .readThrough "count" x []
      let after := st.perform read
      let length := { t with entriesLength := true }
      check (contentIn (evalAll σ v st) x == some word) (x ++ " content") ++
      check (targetAt σ st v s t word num) (x ++ " target") ++
      check (targetAt σ st v s length word num && (changedStore value map).any fun next =>
        targetAt σ st v next length word num) (x ++ " changed entry") ++
      check ((value.setAt (map.below [Layout.lengths]).path
        (some (.keyed (.cell 3 .nil (.nil true))))).any fun broken =>
          broken.at? q.path == some (.int 64 false ks.keys.length) &&
          !targetAt σ st v { s with roots := [(m.root, .owned broken)] } length word num) (x ++ " damaged table") ++
      check (throughReadPlace σ st v s x t [] == some q) (x ++ " address") ++
      check (throughPlace σ st v s x t []).isNone (x ++ " write") ++
      check (read.formedIn st && contentIn (evalAll σ v after) (after.canon "count") ==
        some (.owned (.int 64 false ks.keys.length))) (x ++ " read") ++
      check (rival.all fun (path, map) =>
        !targetAt σ st v s { t with path } word num &&
          !targetAt σ st v s t (.ref (map.below [Layout.lengths, ks.keys.length]) [first]) num) (x ++ " rival")
    | _ => [x ++ " targets"]

#eval OwnFixture.expectEq "length of an owned map"
  (sets.map (ownedUses setting (.owned table) (.ref (.one view)) (.ref (.one Ty.u64)) (.owned Ty.u64)
    (.emptyMap 0) [] m none false)) [[], [], []]
#eval OwnFixture.expectEq "length of a map in a field"
  (sets.map (ownedUses twoMaps (.owned (ChapterSettingCases.ownTy "State")) (.ref (.one view))
    (.ref (.one Ty.u64)) (.owned Ty.u64) stateValue [.field "users"] (m.below [0])
    (some ([.field "other"], m.below [1])) false)) [[], [], []]
#eval OwnFixture.expectEq "length below a known prefix"
  (sets.map (ownedUses twoMaps (.owned (ChapterSettingCases.ownTy "State")) (.ref (.one view))
    (.ref (.one Ty.u64)) (.owned Ty.u64) stateValue [] (m.below [1]) none true)) [[], [], []]

/-- The length of the entries of a map that is the element `i` of a run parameter. The
map is borrowed out of the parameter's run, so its subscript is a step of the capture,
and the target keeps the parameter's root with no path. The target check has to find
the map below the element and not take the number for the parameter's own. The names of
the checks that fail are given. -/
private def elementUses (i : Nat) (ks : Prelude.KeySet) : List String :=
  let map := m.below [i]
  let q := map.below [Layout.lengths, ks.keys.length]
  let word := Held.ref q [first, other]
  let run := Held.range m.run [m.below [0], m.below [1]] [first]
  let s : Store := { acts := [([], 0)], roots := [(m.root, .owned stateValue)] }
  let sig : EntrySig setting :=
    { fn := "walk", params := [("ms", .ref (.one (.run false table)), true)], ranges := [("ms", .run)],
      contract := { params := ["ms"], result := "result", requires := [], ensures := [] }, ctx := {} }
  let v : SValuation :=
    { place := fun _ => some m, took := fun _ => none
      base := fun x => if x == entryVerName "ms^" then captureContents s run else none
      own := fun x => if x == "&ms" then some run
        else if x == "set" then some (.ref other [])
        else if x == "view" then some ((Sel.entries map ks).capture [first, other]) else none }
  let st := (stateAtEntry setting sig).applyAll
    [.lit "i" (u64V i) (.owned Ty.u64), .read "run" "ms" [], .refPart "map" "run" [.index "i"] (.ref (.one table))]
  let selected := (st.targetsOf st.nodes.length "map").filterMap (st.entriesTarget "map" "set")
  let st := ((st.addNode "set" (.val .own) (.ref (.one Ty.u64))).addNode
    "view" (.val (.ref selected)) (.ref (.one view))).perform
    (.refPart "length" "view" [.field "len"] (.ref (.one Ty.u64)))
  let check := fun (ok : Bool) (what : String) => if ok then [] else [what]
  match st.targetsOf st.nodes.length "length" with
  | [t] =>
    check ((st.projectionOf t.root).isSome && t.path.isEmpty && t.entriesLength) "shape" ++
    check (contentIn (evalAll setting v st) "length" == some word) "content" ++
    check (targetAt setting st v s t word (.owned Ty.u64)) "target" ++
    check ((changedStore stateValue map).any fun next =>
      targetAt setting st v next t word (.owned Ty.u64)) "changed entry" ++
    check ((stateValue.setAt (map.below [Layout.lengths]).path
      (some (.keyed (.cell 3 .nil (.nil true))))).any fun broken =>
        !targetAt setting st v { s with roots := [(m.root, .owned broken)] } t word (.owned Ty.u64)) "damaged table" ++
    check (!targetAt setting st v s t
      (.ref ((m.below [1 - i]).below [Layout.lengths, ks.keys.length]) [first, other]) (.owned Ty.u64)) "other element"
  | _ => ["targets"]

#eval OwnFixture.expectEq "length of a map in an element of a run parameter"
  ([0, 1].map fun i => sets.map (elementUses i)) [[[], [], []], [[], [], []]]

/-- The only observation of the referent is its length. -/
private def ctx (observes : Bool) : StateSetting :=
  { setting with rowPaths := fun _ _ =>
      if observes then [{ path := [], selection := .measure "len" }] else [] }

private def signature (observes : Bool) : EntrySig (ctx observes) :=
  { fn := "walk", params := [("es", .ref (.one view), true)], ranges := [("es", .run)],
    contract := { params := ["es"], result := "result", requires := [], ensures := [] }, ctx := {} }

private def project (observes : Bool) (name : String) : List (Act (ctx observes)) :=
  [.read (name ++ " base") "es" [], .refPart name (name ++ " base") [.field "len"] (.ref (.one Ty.u64))]

-- Reading the entries parameter and then borrowing its length are separate
-- acts. Neither selects entries anew from a map.
private def scope (acts : List (Act (ctx true))) : Bool × Bool :=
  ((stateAtEntry (ctx true) (signature true)).formsNoLength acts, !(acts.any Act.selectsEntries))

#guard scope (project true "initial").dropLast == (true, true)
#guard scope (project true "initial") == (false, true)

open Kernel.DescribeProof.HeldReferences in
example : ActsKeptWith (fun _ _ _ => True) (stateAtEntry (ctx true) (signature true)) []
    (project true "initial") := by
  apply actsKept_of
  · decide +kernel
  · rfl

private def headPt : SPt := { fn := "walk", pos := [1] }

private def loopCode (observes : Bool) : FnCode (ctx observes) :=
  let start : SPt := { fn := "walk", pos := [0] }
  let info : HeaderInfo := { name := "each", writes := [] }
  let enter := project observes "initial" ++ [.declare "r" "r" "initial" "start r"]
  let back := project observes "later" ++ [.write "r" [] (.value "later") "next r"]
  { table := [(start, .entry (signature observes)), (headPt, .header start enter info)],
    nexts := [(headPt, [(headPt, back)])],
    headers := [(headPt, {
      info, holders := ["r"], scope := ["es", "r"],
      written := [.known "r" { path := [] }], anywhere := [] })] }

private def valuation (ks : Prelude.KeySet) : SValuation :=
  let sel := Sel.entries m ks
  { base := fun x => if x == entryVerName "es^" then some (projectRange store sel.places) else none
    own := fun x => if x == "&es" then some (sel.capture [first])
      else none
    place := fun x => if x == "es^" then some m else some (.binding ([], 0) x)
    took := fun _ => none }

/-- A call to a function returning zero with no arguments, between
binding the length of the incoming range and reading it again. -/
private def pause : CallInfo (ctx true) :=
  { callee := "pause", refs := [], values := [], result := "answer", resultTy := .owned Ty.u64,
    site := "pause", ctx := {},
    contract := { params := [], result := "result", requires := [], ensures := [] } }

private def beforePause : State (ctx true) :=
  (stateAtEntry (ctx true) (signature true)).applyAll
    (project true "initial" ++ [.declare "r" "r" "initial" "start r"])

private def zero : EntriesWord := ⟨m, 0, [first]⟩

private def atPause : ArrivalAt (ctx true) :=
  let run := (Sel.entries m {}).capture [first]
  let entry := { store with roots := (.binding ([], 1) "es", run) :: store.roots, acts := [([], 1), ([], 0)] }
  let holder := Place.binding ([], 1) "r"
  { store := { entry with roots := (holder.root, zero.held) :: entry.roots }, entry,
    history := [⟨holder.root, [zero.place], zero.held.support, true⟩,
      ⟨.binding ([], 1) "es", [], run.support, true⟩],
    place := fun x => if x == "es^" then some m else some (.binding ([], 1) x), took := fun _ => none }

private def pauseValues := { valuation {} with place := atPause.place }

private def answer : RootEntry (ctx true).toRelSetting :=
  ⟨"result", .binding ([], 2) "result", .owned (u64V 0), .owned Ty.u64⟩

#guard pause.formedIn beforePause
#guard (ctx true).refValid atPause.history (.binding ([], 1) "r")
#guard (beforePause.rootVer "r").any fun ver =>
  let memo := evalAll (ctx true) pauseValues beforePause
  contentIn memo ver == some zero.held &&
    match (beforePause.targetsOf beforePause.nodes.length ver).filter (RefTarget.selected pauseValues memo) with
    | [t] => t.entriesLength && targetAt (ctx true) beforePause pauseValues atPause.store t zero.held (.owned Ty.u64)
    | _ => false

private def afterPause := callContinuation (ctx true) beforePause pause
private def savedName := (afterPause.rootVer "r").getD ""
private def savedTargets := (afterPause.targetsOf afterPause.nodes.length savedName).filter
    (RefTarget.selected pauseValues (evalAll (ctx true) pauseValues afterPause))

open Kernel.DescribeProof.HeldReferences in
example : SelectsLength afterPause pauseValues atPause.store savedName zero.place zero.keys (.owned Ty.u64) := by
  exact ⟨savedTargets[0]'(by decide +kernel), rfl, rfl, (by decide +kernel), rfl⟩

open Kernel.DescribeProof.HeldReferences in
example : ¬ SelectsLength afterPause pauseValues miscounted savedName zero.place zero.keys (.owned Ty.u64) := by
  rintro ⟨t, one, _, _, hit⟩
  have eq : savedTargets = [savedTargets[0]'(by decide +kernel)] := rfl
  obtain rfl := List.singleton_inj.mp (one.symm.trans eq)
  cases hit

example : CallReturned (ctx true) beforePause pause pauseValues atPause atPause [] answer ∧
    WaysKept.TablesKept atPause.store atPause.store zero.held := by
  constructor
  · refine ⟨⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, rfl, fun _ _ => rfl, ?_, rfl, rfl, ?_,
      ?_, fun _ _ _ _ => rfl, rfl, rfl⟩
    · intro w h
      exact nomatch (show w ∈ ([] : List (String × RowRegion)) from h)
    · intro s tag h
      exact nomatch (show (s, tag) ∈ [] from h)
    · change storeTyped _ _ _ = true
      rfl
  · intro w eq _ _ _
    obtain rfl := WaysKept.MapPaths.held_inj eq
    rfl

private def loopCheck (observes : Bool) (ks : Prelude.KeySet) : Option String := do
  let code := loopCode observes
  let hs ← code.settle 6
  let h ← hs.lookup headPt
  let states := code.statesWith hs
  let [enter, back] := code.headerInputs states headPt | none
  let [loc] ← h.summaries.lookup "r" | none
  if loc.plain || loc.mode.isSome || !loc.path.isEmpty then return "shape"
  for input in [enter, back] do
    let v ← input.rootVer "r"
    if FnCode.locations hs input v != [loc] then return "input"
  if !h.formedIn enter [back] then return "header"
  let st ← states.lookup headPt
  let root ← st.rootVer "r"
  let ts := st.targetsOf st.nodes.length root
  let [t] := ts | none
  let word := Held.ref (m.below [Layout.lengths, ks.keys.length]) [first]
  let holder := Place.binding ([], 0) "r"
  let binding : LastBinding := ⟨holder.root, word.targets.getD [], word.support, true⟩
  if !ValidityDigest.ends (.write first) binding || !ValidityDigest.ends (.write m) binding ||
      ValidityDigest.ends (.write other) binding || ValidityDigest.ends (.write (m.entry [])) binding then
    return "validity"
  let initial := valuation ks
  let es := Place.binding ([], 0) "es"
  let run := (Sel.entries m ks).capture [first]
  let entry := { store with roots := (es.root, run) :: store.roots }
  let a : ArrivalAt (ctx observes) :=
    { store := { entry with roots := (holder.root, word) :: entry.roots }
      entry, history := [binding, ⟨es.root, heldPlaces run, run.support, true⟩]
      place := initial.place, took := initial.took }
  let mut incoming := initial
  for input in [enter, back] do
    let some ver := input.rootVer "r" | return "missing holder"
    if contentIn (evalAll (ctx observes) incoming input) ver != some word then return "input value"
    let v := h.atArrival enter input a incoming (h.indexValues input incoming)
    incoming := v
    let memo := evalAll (ctx observes) v st
    let S := headerSummaries enter h
    let saved := h.target (headerBases enter h) "r" loc
    let values := evalAll (ctx observes) v S
    if !saved.selected v values then return "inactive"
    if !saved.placed (ctx observes) loc (v.place saved.root) (saved.projection.bind (contentIn values))
        (S.tyOf saved.ver) (contentValue values saved.ver) ((saved.choice.bind S.tyOf).bind (ctx observes).referent)
        (m.below [Layout.lengths, ks.keys.length]) then return "placement"
    if !activeChoice v memo ts || activeChoice v memo [t, t] then return "choice"
    if contentIn memo root != some word then return "saved reference"
    if !targetAt (ctx observes) st v store t word (.owned Ty.u64) then return "target"
    -- An empty projection covers no elements. A store comparison at the
    -- covered places cannot by itself protect the number table during a wait.
    if ks.keys.isEmpty then
      let broken := { a with store := { a.store with roots := (holder.root, word) :: (es.root, run) :: miscounted.roots } }
      let some d := st.formal? t.root | return "formal"
      let some ver := st.rootVer t.root | return "formal root"
      if !formalAgreement st d memo a.entry a.store t.root ver m ||
          !formalAgreement st d memo a.entry broken.store t.root ver m then return "changed projection"
      if !summaryAgreement (ctx observes) enter h v a then return "initial agreement"
      if !untouchedB (ctx observes) st v a broken then return "covered table"
      if targetAt (ctx observes) st v broken.store t word (.owned Ty.u64) then return "broken target"
      -- A raw write to a different index spares this reference and its
      -- value. It still destroys the table invariant. This is a store
      -- operation, with no claim that a typed write can reach the index.
      let sibling := m.below [Layout.lengths, 3]
      if word.endedBy (.write sibling) then return "sibling ends"
      let some damaged := a.store.put sibling none | return "sibling absent"
      if !countAgrees damaged m 0 || targetAt (ctx observes) st v damaged t word (.owned Ty.u64) then
        return "sibling table"
      let src := st.rangeSource t.root ""
      if (src.versionPath (some m) (some ((Sel.entries m ks).capture [first]))
          (m.below [Layout.lengths, 0])).isSome then return "ordinary path"
      -- A cover can describe the exact input but forgets the scalar flag.
      -- Test only the location calculation, without assuming that a source
      -- program actually reaches this mixture of shapes.
      -- The join keeps the number beside the cover.
      let [number, wide] := joinLoc [loc] { root := loc.root, steps := [] } | return "merge"
      if number != loc || !loc.numbered || wide.numbered then return "number kept"
      let combined := h.target (headerBases enter h) "r" wide
      if !wide.describes t || !combined.lengths || combined.entriesLength then return "cover flags"
      if combined.placed (ctx observes) wide (v.place combined.root)
          (combined.projection.bind (contentIn values)) (S.tyOf combined.ver) (contentValue values combined.ver)
          ((combined.choice.bind S.tyOf).bind (ctx observes).referent) (m.below [Layout.lengths, 0]) then
        return "cover placement"
      if targetAt (ctx observes) st v store combined word (.owned Ty.u64) then return "cover target"
    let next ← changedStore (.emptyMap 0) m
    if !targetAt (ctx observes) st v next t word (.owned Ty.u64) then return "changed entry"
    for wrong in [Held.ref (other.below [Layout.lengths, ks.keys.length]) [first],
                  .ref (m.below [Layout.slots, ks.keys.length]) [first],
                  .ref (m.below [Layout.lengths, ks.keys.length + 1]) [first],
                  .ref (m.below [Layout.lengths, ks.keys.length]) [other]] do
      if targetAt (ctx observes) st v store t wrong (.owned Ty.u64) ||
          t.fits (ctx observes) v memo st.tyOf wrong then return "wrong target"
    if st.versionRead "es^" [] then return "whole"
    let read := st.perform (.read "held" "r" [])
    let act : Act (ctx observes) := .readThrough "count" "held" []
    let borrow : Act (ctx observes) := .refPart "alias" "held" [] (.ref (.one Ty.u64))
    if !borrow.formedIn read then return "alias formation"
    let aliased := read.perform borrow
    let [u] := aliased.targetsOf aliased.nodes.length "alias" | return "alias targets"
    if !u.entriesLength || u.choice != t.choice then return "alias origin"
    if !targetAt (ctx observes) aliased v store u word (.owned Ty.u64) then return "alias target"
    if contentIn (evalAll (ctx observes) v aliased) "alias" != some word then return "alias keys"
    let again : Act (ctx observes) := .readThrough "again" "alias" []
    if again.formedIn aliased != observes then return "alias observation"
    if observes then
      let after := aliased.perform again
      if contentIn (evalAll (ctx observes) v after) (after.canon "again") !=
          some (.owned (.int 64 false ks.keys.length)) then return "alias value"
    if act.formedIn read != observes then return "observation"
    if (throughPlace (ctx observes) read v store "held" t []).isSome then return "write"
    if observes then
      if throughReadPlace (ctx observes) read v store "held" t [] !=
          some (m.below [Layout.lengths, ks.keys.length]) then return "read address"
      -- The facts of `NumberFound`, which a read through the saved reference takes (#2229).
      let n := ks.keys.length
      if !NumberChecks.found read a v "held" [] ⟨m, n, [first]⟩ then return "found"
      if NumberChecks.found read a v "held" [] ⟨m, n + 1, [first]⟩ ||
          NumberChecks.found read a v "held" [] ⟨m, n, [other]⟩ ||
          NumberChecks.found read a v "held" [] ⟨other, n, [first]⟩ ||
          NumberChecks.found read { a with history := [] } v "held" [] ⟨m, n, [first]⟩ then return "found elsewhere"
      let after := read.perform act
      if contentIn (evalAll (ctx observes) v after) (after.canon "count") !=
          some (.owned (.int 64 false ks.keys.length)) then return "value"
  return "ok"

/-- One location receives the length on entry and a payload of the
same type on a back edge. The header keeps the number beside the cover of the
other locations, and the first arrival reads it there. Without it the cover
alone does not describe that arrival. -/
private def mixedHeader : Option String := do
  let σ := ctx true
  let sig : EntrySig σ := { signature true with
    params := [("es", .ref (.one (.prelude "Entries" [Ty.u64])), true)] }
  let start : SPt := { fn := "walk", pos := [0] }
  let info : HeaderInfo := { name := "each", writes := [] }
  let enter := project true "initial" ++ [.declare "r" "r" "initial" "start r"]
  let back : List (Act σ) :=
    [.read "run" "es" [], .lit "zero" (u64V 0) (.owned Ty.u64),
     .refPart "item" "run" [.index "zero", .payload "Some" "value"] (.ref (.one Ty.u64)),
     .write "r" [] (.value "item") "next r"]
  let code : FnCode σ := { loopCode true with
    table := [(start, .entry sig), (headPt, .header start enter info)]
    nexts := [(headPt, [(headPt, back)])] }
  let hs ← code.settle 8
  let h ← hs.lookup headPt
  let states := code.statesWith hs
  let [input, later] := code.headerInputs states headPt | none
  let st ← states.lookup headPt
  if !sig.formed || !(stateAtEntry σ sig).actsFormed enter then return "entry"
  if !st.actsFormed back then return "back"
  if !h.formedIn input [later] then return "formation"
  let [l, wide] ← h.summaries.lookup "r" | none
  if !l.numbered || !wide.cover || !wide.lengths || wide.numbered then return "shape"
  if !h.describesInput input then return "first description"
  if !h.describesInput later then return "next description"
  if { h with summaries := [("r", [wide])] }.describesInput input then return "cover alone"
  if { h with summaries := [("r", [l])] }.describesInput later then return "number alone"
  let v := valuation {}
  let q := m.below [Layout.lengths, 0]
  let word := Held.ref q [first]
  let r := Place.binding ([], 0) "r"
  let es := Place.binding ([], 0) "es"
  let run := (Sel.entries m {}).capture [first]
  let entry := { store with roots := (es.root, run) :: store.roots }
  let a : ArrivalAt σ :=
    { store := { entry with roots := (r.root, word) :: entry.roots }
      entry, history := [⟨r.root, [q], word.support, true⟩, ⟨es.root, [], run.support, true⟩]
      place := v.place, took := v.took }
  let before ← input.rootVer "r"
  let [old] := incomingTargets input v "r" | none
  if contentIn (evalAll σ v input) before != some word ||
      !targetAt σ input v a.store old word (.owned Ty.u64) then return "input"
  let w := h.atArrival input input a v (h.indexValues input v)
  let S := headerSummaries input h
  let x ← S.rootVer "r"
  let t := h.target (headerBases input h) "r" l
  let memo := evalAll σ w S
  let other := h.target (headerBases input h) "r" wide
  if !t.selected w memo || other.selected w memo || t.choice == other.choice || l.plain ||
      (a.place "r").bind a.store.get? != some word then return "choice"
  if t.writable || other.writable then return "writable"
  if !t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver)
      (contentValue memo t.ver) ((t.choice.bind S.tyOf).bind σ.referent) q then return "placed"
  if contentIn memo x != some word then return "content"
  if !targetAt σ S w a.store t word (.owned Ty.u64) then return "target"
  if targetAt σ S w a.store t (.ref (m.below [Layout.lengths, 1]) [first]) (.owned Ty.u64) then return "other length"
  if !summaryAgreement σ input h w a then return "agreement"
  return "ok"

#eval OwnFixture.expectEq "mixed projected header" mixedHeader (some "ok")

#guard (signature true).formed
#guard (stateAtEntry (ctx true) (signature true)).actsFormed (project true "initial")
#eval OwnFixture.expectEq "length at a settled header"
  (sets.map fun ks => (loopCheck true ks).getD "missing") ["ok", "ok", "ok"]
#guard loopCheck false {} == some "ok"

end Numbers
end SelectedLength
