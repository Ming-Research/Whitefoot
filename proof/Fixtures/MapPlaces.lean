import Whitefoot.Interface.Relations
import Whitefoot.TypeProof.Storage
import Whitefoot.Interpreter
import Whitefoot.Prelude.MapRows
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.Safety
import Whitefoot.EventReads
import Whitefoot.DescribeProof.Expressions.RunForms
import Whitefoot.DescribeProof.Expressions.Operands
import Fixtures.ChapterSetting

/-! # PRE-1 entry places and the lifetime of a captured selection -/

namespace MapPlacesProbe
open Kernel

private def act : ActId := ([], 0)
private def object : ObjId := ([], 0)
private def base : Place := ⟨.state object, []⟩
private def atKey (bs : List (Fin 256)) := base.below [Layout.slots, Sparse.index bs]
private def entry := atKey [97]
private def missing : Owned := .agg false 0 .nil

/-- T7 share-pos-map-entries-start-none-one-object, before the first write.
The initial capacity is zero. The guard and the row must each do just one read. -/
private def initial : Store :=
  let empty := Owned.emptyMap 0
  { roots := [(base.root, .owned empty)], acts := [act] }

private def readMissing : Bool :=
  let r : Row Unit := .read entry fun v =>
    if v == .owned missing then .finish (.goto ()) else .outside "expected None"
  match execRow { holding := [object] } r initial [] with
  | .ok s [.access a none] (.goto ()) =>
    a.kind == .read && a.place == entry && s.roots == initial.roots
  | _ => false

#guard readMissing
#guard match evalTest [object] (.read entry fun v => .result (v == .owned missing)) initial [] with
  | .ok (true, [a]) => a.kind == .read && a.place == entry
  | _ => false

private def present (v : Owned) := Owned.agg false 1 (.full v .nil)

private def checkGrowth : Bool := Id.run do
  let other := atKey [97, 0, 255]
  let some7 := present (.int 8 false 7)
  let some9 := present (.int 8 false 9)
  let run : Row Unit := .read other fun before =>
    .write entry (.owned some7) (.read other fun after =>
      if before == .owned missing && after == before then
        .write other (.owned some9) (.finish (.goto ()))
      else .outside "the second key changed")
  let .ok s _ _ := execRow { holding := [object] } run initial [] | return false
  let some t := s.put entry none | return false
  let some u := t.put entry (some (.owned missing)) | return false
  return s.get? entry == some (.owned some7) && s.get? other == some (.owned some9) &&
    t.placeExists entry && !t.holds entry && u.get? entry == some (.owned missing) &&
    u.get? other == some (.owned some9) && u.get? (atKey []) == some (.owned missing) &&
    u.get? (atKey [0]) == some (.owned missing)

#guard checkGrowth

/-- Same place or two different places, with both values still available.
The row may read and write each target but may consume neither. -/
private def checkSwap (same : Bool) : Bool := Id.run do
  let other := atKey [98]
  let a := Held.owned (present (.handle ([], 1)))
  let b := Held.owned (present (.handle ([], 2)))
  let some s := initial.put entry (some a) | return false
  let some t := s.put other (some b) | return false
  let q := if same then entry else other
  let swap : Row Unit := .exchange entry q (.finish (.goto ()))
  let .ok u es _ := execRow { holding := [object] } swap t [] | return false
  let .stuck _ := execRow { holding := [object], readOnly := true } swap t [] | return false
  let .stuck _ := execRow {} swap t [] | return false
  let as := RowEvent.accesses es
  return as.map (·.kind) == [.read, .read, .write, .write] && as.map (·.place) == [entry, q, entry, q] &&
    u.get? entry == some (if same then a else b) && u.get? other == some (if same then b else a)

#guard checkSwap true
#guard checkSwap false

private def tc := L3.actualCells (Inventory.of []) (fun _ => none)
private def mapOf (v : Ty) := Ty.prelude "ConcurrentHashMap" [v]

private def nested : Bool := Id.run do
  let handle := Ty.prelude "Shared" [Ty.unit]
  let inner := mapOf handle
  let outer := mapOf inner
  let some v := (Owned.emptyMap 1).setAt [Layout.slots, 500] (some (present (.handle ([], 1)))) | return false
  let some w := v.setAt [Layout.slots, 16] (some (present (.handle ([], 2)))) | return false
  let some z := (Owned.emptyMap 0).setAt [Layout.slots, 98] (some (present w)) | return false
  let path := [Layout.slots, 98, 0, Layout.slots, 500, 0]
  let some changed := z.setAt path (some (.handle ([], 3))) | return false
  return fitsTy tc outer z && typeAtPath tc outer z path == some handle &&
    z.at? path == some (.handle ([], 1)) && changed.at? path == some (.handle ([], 3)) &&
    z.allocations == 2 && z.handles == [([], 2), ([], 1)] &&
    releaseWalk tc outer z == z.handles && releaseWalk tc outer changed == [([], 2), ([], 3)]

#guard nested

/-- Three entries of handles under different keys, whose release order a
release takes from the execution's inputs and not from their keys. -/
private def releaseOrders : Bool := Id.run do
  let ty := mapOf (Ty.prelude "Shared" [Ty.unit])
  let some a := (Owned.emptyMap 0).setAt [Layout.slots, 500] (some (present (.handle ([], 1)))) | return false
  let some b := a.setAt [Layout.slots, 16] (some (present (.handle ([], 2)))) | return false
  let some v := b.setAt [Layout.slots, 98] (some (present (.handle ([], 3)))) | return false
  let reversed := { tc with entryOrder := { arrange := List.reverse, perm := fun l => l.reverse_perm } }
  return releaseWalk tc ty v == [([], 2), ([], 3), ([], 1)] &&
    releaseWalk reversed ty v == [([], 1), ([], 3), ([], 2)]

#guard releaseOrders

-- An empty key and the byte sequence [0,255]. The number of keys, retained
-- bytes and original capacity are all different. The words are private.
private def keySetSample : Owned := .agg true 0 (Parts.ofList [
  some (.int 64 false 2), some (.int 64 false 37), some (.int 64 false 5),
  some (.int 64 false 0), some (.int 64 false 2), some (.int 8 false 0), some (.int 8 false 255)])

#guard fitsTy tc keySetTy keySetSample
#guard (Prelude.KeySet.mk 5 37 [[], [0, 255]]).owned == keySetSample
#guard Prelude.KeySet.ofOwned keySetSample == some ⟨5, 37, [[], [0, 255]]⟩
#guard !(fitsTy tc keySetTy (Prelude.KeySet.mk 3 20 [[2], [2]]).owned)
#guard !(fitsTy tc keySetTy (Prelude.KeySet.mk 0 (2^64) []).owned)
#guard !(fitsTy tc keySetTy (.agg true 0 .nil))
#guard measureRead (fun _ => none) keySetTy keySetSample "len" == some (.int 64 false 2)
#guard measureRead (fun _ => none) keySetTy keySetSample "bytes" == some (.int 64 false 37)
#guard (measureRead (fun _ => none) keySetTy keySetSample "cap").isNone
#guard (typeAtPath tc keySetTy keySetSample [0]).isNone
#guard releaseWalk tc keySetTy keySetSample == [] && keySetSample.allocations == 1
#guard match keySetSample.setAt [0] (some (.int 64 false 1)) with
  | some bad => !fitsTy tc keySetTy bad
  | none => false

private def first := Place.binding act "keys"
private def second := Place.binding act "other"
private def captured (selector : Place) : Held := .range base.keyedBase [entry] [selector]
private def emptyView (selector : Place) : Held := .range base.keyedBase [] [selector]
private def element (selector : Place) : Held := .ref entry [selector]

/-- The trace comes from the actual bindings. A write of the same key set
still ends the view selected through it, including a view with no elements. -/
private def stillValid (v : Held) (w : Place) : Bool :=
  let p := Place.binding act "selection"
  let row : Row Unit := .write p v (.write w (.owned keySetSample) (.finish (.goto ())))
  let st := initial.setRoot w.root (some (.owned keySetSample))
  match execRow {} row st [] with
  | .ok _ es _ => refValid ((es.map fun e => Event.mk [] e.toEvKind [] false).toArray) p.root
  | _ => false

#guard !(stillValid (captured first) first)
#guard stillValid (captured second) first
#guard stillValid (.ref entry) first
#guard !(stillValid (captured second) second)
#guard stillValid (captured first) second
#guard !(stillValid (emptyView first) first)
#guard stillValid (emptyView second) first
#guard !(stillValid (element first) first)

private def afterCall (v : Held) (after : List EvKind) : Bool :=
  let kinds := bindEvents act [("argument", v)] ++ after
  refValid ((kinds.map fun e => Event.mk [] e [] false).toArray) (.binding act "argument")

#guard !(afterCall (element first) [.scopeEnd [first.root]])
#guard !(afterCall (captured first) [.access { kind := .consume, place := first }])
#guard afterCall (captured first) [.access { kind := .write, place := entry }]
#guard !(afterCall (emptyView first) [.access { kind := .write, place := base }])
-- A sibling's allocation cannot establish that the selecting set is live.
private def nestedSelector (v : Owned) :=
  let s := initial.setRoot first.root (some (.owned (.agg false 0 (.full v (.full keySetSample .nil)))))
  selectorRootsLive s (emptyView (first.below [0]))

#guard nestedSelector keySetSample
#guard !nestedSelector .unit
#guard afterCall (captured first)
  (bindEvents act [("argument", captured second)] ++ [.access { kind := .write, place := first }])

local instance : DecidableEq Ty := Ty.decEq

-- Only the selector varies. The two sets have identical bytes, the same
-- map and the same selected entry. The incoming parameter and its entry
-- binding must keep the original selection when an alias is formed.
private def item := Ty.option Ty.u8
private def body : Body Ty :=
  { params := [("argument", item, .ref)], locals := [("alias", item, .ref)] }
private def ctx : Ctx Ty := { tc, pr := fun _ _ => false, body, node := 0 }
private def viaArg : RPlace Ty := ⟨.binding "argument", [.deref]⟩
private def incoming : Store :=
  let s := (initial.setRoot first.root (some (.owned keySetSample))).setRoot second.root
    (some (.owned keySetSample))
  let arg := element first
  (s.setRoot (.binding act "argument") (some arg)).setRoot (.binding act (entryName "argument")) (some arg)

private def aliasMatches (v : Held) : Bool :=
  let row : Row Unit := .read (Place.binding act "argument") fun _ =>
    .write (Place.binding act "alias") v (.finish (.goto ()))
  let evs := [Ev.formRef "alias" viaArg]
  let input := entryState body
  let val : Valuation := fun _ => 0
  let caps := nodeCaptures ctx val act (fun _ => some incoming) input evs
  match execRow {} row incoming [] with
  | .ok s es _ =>
    refBindsMatch ctx val incoming s act input evs es caps &&
      boundRefsHeld tc val incoming act s caps
  | _ => false

#guard aliasMatches (element first)
#guard !(aliasMatches (element second))
#guard !(aliasMatches (.ref entry))
#guard argsMatch ctx (fun _ => 0) incoming act (entryState body) [item] [.ref viaArg] [element first]
#guard !(argsMatch ctx (fun _ => 0) incoming act (entryState body) [item] [.ref viaArg] [element second])
#guard !entryArgsMatch body [("argument", element first), (entryName "argument", element second)]

-- A self-tail call's reference passes the key set its argument was reached
-- through. The incoming parameter's entry binding is the independent witness
-- for inheritance.
private def passingSelector (q : Place) : Bool :=
  let s := incoming.setRoot (.binding act "argument") (some (element q))
  callArgsMatch ctx [body] (fun _ => 0) s act (entryState body) [.call 0 [.ref viaArg] [] [] true, .scopeExit []] []
    (.tail (0, 0) [("argument", element q), (entryName "argument", element q)] [] : Control (Nat × Nat))

#guard passingSelector first
#guard !passingSelector second

-- A selection is indexed in the order of the captured keys. Neither an
-- empty view nor one with adjacent offsets becomes ordinary run storage.
private def viewTy := Ty.prelude "Entries" [Ty.u8]

-- The map and both equal sets exist before any reference is formed.
-- Resolve the selector through an alias in the same node. The node must
-- account for the set read and the recorded binding, in that order.
private def localMap := Place.binding act "table"
private def selectionBody : Body Ty :=
  { params := [("table", mapOf Ty.u8, .own), ("keys", keySetTy, .own), ("other", keySetTy, .own)]
    locals := [("alias", keySetTy, .ref), ("picked", viewTy, .ref), ("one", item, .ref)] }
private def selectionCtx : Ctx Ty := { ctx with body := selectionBody }
private def tablePath : RPlace Ty := wholeOf "table"
private def selector : RPlace Ty := ⟨.binding "alias", [.deref]⟩
private def selectionEvents : List (Ev Ty) :=
  [.formRef "alias" (wholeOf "keys"), .formEntries "picked" tablePath selector 0]

private def selectionRoots := stackRootTy [selectionBody] { node := fun (_ : Unit) => some (0, 0) }
  [{ point := (), act, origin := [] }]

private def selectionMatches (keys : Prelude.KeySet) (recorded : Place) (reverse : Bool)
    (code : Option Nat := none) : Bool := Id.run do
  let alias := Place.binding act "alias"
  let dest := Place.binding act "picked"
  let s : Store :=
    { acts := [act], roots := [(localMap.root, .owned (.emptyMap 0)),
        (first.root, .owned keys.owned), (second.root, .owned keys.owned)] }
  let row : Row Unit := .write alias (.ref first) (.read alias fun h =>
    .mapEntries (.ref localMap) h fun v =>
      match v with
      | .range b es _ =>
        .write dest (.range b (if reverse then es.reverse else es) [recorded]) (.finish (.goto ()))
      | _ => .outside "expected a selection")
  let .ok after es _ := execRow {} row s [] | return false
  let input := entryState selectionBody
  let val : Valuation := fun _ => code.getD keys.capture
  let before := fun i => some (if i == 0 then s else s.setRoot alias.root (some (.ref first)))
  let caps := nodeCaptures selectionCtx val act before input selectionEvents
  let accesses := nodeAccesses (keyWidths val) selectionCtx input selectionEvents
  return accessesMatch tc val s before act [] (RowEvent.accesses es) accesses &&
    accessesHeld selectionCtx val s before selectionRoots act es accesses &&
    rowSources selectionCtx [selectionBody] val s selectionRoots act before ⟨input, 0, 0, []⟩ selectionEvents &&
    refBindsMatch selectionCtx val s after act input selectionEvents es caps &&
    boundRefsHeld tc val s act after caps

-- [OWN-7, PRE-1] Offsets proved distinct separate the entries of one
-- selection, and neither those of two selections nor an entry under a key.
private def entryAt (selection offset : Sym) : RPlace Ty :=
  tablePath.extend [.keys selection, .index viewTy offset]
private def separated (p q : RPlace Ty) : Bool :=
  judge tc (fun | .ne _ _ | .lt _ _ => true | _ => false) p q == .disjoint
#guard separated (entryAt 0 1) (entryAt 0 2)
#guard !separated (entryAt 0 1) (entryAt 3 2)
#guard !separated (entryAt 0 1) (tablePath.extend [.key 2])
-- A map's descriptor word lies apart from the entries, but the length of a
-- selection lies in the map's table of numbers (`StepR.clearOf`).
#guard separated (entryAt 0 1) (tablePath.extend [.measure Layout.cap])
#guard !separated (entryAt 0 1) (tablePath.extend [.measure Layout.lengths])

private def two : Prelude.KeySet := { keys := [[], [0,255]] }
#guard selectionMatches two first false
#guard selectionMatches {} first false
#guard !selectionMatches two second false
#guard !selectionMatches {} second false
#guard !selectionMatches two first true
#guard !selectionMatches two first false (some 0)
#guard evTyped tc [] 0 selectionBody (.formEntries "picked" tablePath selector 0)
#guard !evTyped tc [] 0 selectionBody (.formEntries "one" tablePath selector 0)
#guard !evTyped tc [] 0 selectionBody (.formEntries "picked" tablePath tablePath 0)

/-- An entries reference formed through a reference parameter the row does
not reach names no entry target [REF-1, EFF-1], as a formation through any
other place does (`slotRootTyped`). -/
private def unreachedBody : Body Ty :=
  { selectionBody with
    params := [("table", mapOf Ty.u8, .ref), ("keys", keySetTy, .own), ("other", keySetTy, .own)] }
#guard !evTyped tc [] 0 unreachedBody (.formEntries "picked" ⟨.refParam "table", []⟩ selector 0)
#guard stepsTyped tc selectionBody (tablePath.extend [.key 0])
#guard !stepsTyped tc selectionBody (tablePath.extend [.index (mapOf Ty.u8) 0])

-- A run of Option<u8> has the same element type as the map. Even an
-- empty selection must agree with the physical base and the selector.
private def sourcesAt (table keys : Ty) (event : Ev Ty) : Bool :=
  let s := (initial.setRoot localMap.root (some (.owned (.emptyMap 0)))).setRoot first.root
    (some (.owned (Prelude.KeySet.mk 0 0 []).owned))
  let rt := fun (_ : Store) (r : Root) =>
    if r == localMap.root then some table else if r == first.root then some keys else none
  rowSources selectionCtx [selectionBody] (fun _ => 0) s rt act (fun _ => some s)
    ⟨entryState selectionBody, 0, 0, []⟩ [event]

private def pick := Ev.formEntries "picked" tablePath (wholeOf "keys") 0
private def direct := Ev.formRef "one" (tablePath.extend [.key 0])
#guard sourcesAt (mapOf Ty.u8) keySetTy pick
#guard sourcesAt (mapOf Ty.u8) keySetTy direct
#guard !sourcesAt (.run false item) keySetTy pick
#guard !sourcesAt (.run false item) keySetTy direct
#guard !sourcesAt (mapOf Ty.u8) Ty.unit pick
#guard !RowEdit.selectionTyped tc initial (fun _ => some (mapOf Ty.u8)) (.run false item) (.elems base.keyedBase [])
#guard !RowEdit.selectionTyped tc initial (fun _ => some (.run false item)) viewTy (.elems base.keyedBase [])

private def invalidAfter (written : RPlace Ty) : Bool := Id.run do
  let s := selectionEvents.foldl (fun st e => (evStep selectionCtx st e).1) (entryState selectionBody)
  let p : RPlace Ty := ⟨.binding "picked", [.deref, .index viewTy 1]⟩
  let (a, []) := evStep selectionCtx s (.formRef "one" p) | return false
  let changed := (callStep selectionCtx a [.ref written] [written] []).1
  let useRef := fun r => accessRejection selectionCtx changed ⟨.binding r, [.deref]⟩
  return ["picked", "one"].all fun r => (useRef r).map (·.rule) == some "REF-2"

#guard invalidAfter selector
#guard invalidAfter (wholeOf "keys")
#guard !invalidAfter (wholeOf "other")

/-! ### A key set's measures and the length of selected entries

`keys.len` and `keys.bytes`, borrowed or read by value, are descriptor words
(`wordPath`), and every premise on the program holds of their uses. A key set's
third word is its allocation and no measure.

`&entries^.len` selects the place of the map that holds the number of the
selected entries (`Layout.lengths`). An ordinary range's length has no place
of its own, and a range step forms none among selected entries. -/

/-- The conjuncts of `RealizesProgram` on the program alone that `prog`
misses, by name. -/
private def missedBy (prog : OwnProgram Ty) : List String :=
  let pr := fun (_ _ : Nat) (_ : Query Ty) => false
  ([("accepted", accepted tc pr prog), ("programFormed", programFormed tc pr prog),
    ("programArgsApart", programArgsApart tc pr prog), ("callsTyped", callsTyped tc prog),
    ("tailArgsFromParams", tailArgsFromParams tc pr prog), ("rowsCover", rowsCover tc pr prog),
    ("writesFromRows", writesFromRows prog), ("refArgsApart", refArgsApart tc pr prog),
    ("namesFormed", namesFormed prog)] : List (String × Bool)).filterMap
      fun (n, ok) => if ok then none else some n

/-- A function of a value `keys` of type `t` that runs `evs`. -/
private def measureUse (t : Ty) (evs : List (Ev Ty)) : OwnProgram Ty :=
  [{ params := [("keys", t, .own)], locals := [("n", Ty.u64, .ref)],
     nodes := [{ evs, succ := [1] }, { evs := [.scopeExit [["n"], ["keys"]]], succ := [2] },
       { evs := [.ret [] none], succ := [] }] }]

private def measureOf (i : Nat) : RPlace Ty := ⟨.binding "keys", [.measure i]⟩
private def borrowed (i : Nat) : List (Ev Ty) := [.formRef "n" (measureOf i), .read ⟨.binding "n", [.deref]⟩]

private def usesOf (i : Nat) : List (List (Ev Ty)) := [borrowed i, [.read (measureOf i)]]

-- Word 0 is `len` and word 1 is `bytes`.
#guard (usesOf 0 ++ usesOf 1).all fun evs => missedBy (measureUse keySetTy evs) == []
#guard (usesOf 2).all fun evs => missedBy (measureUse keySetTy evs) == ["callsTyped"]
-- A storage has a third word, `head`, and no fourth.
#guard (usesOf 0 ++ usesOf 1 ++ usesOf 2).all fun evs =>
  missedBy (measureUse (Ty.prelude "Ring" [Ty.u8]) evs) == []
#guard (usesOf 3).all fun evs => missedBy (measureUse (Ty.prelude "Ring" [Ty.u8]) evs) == ["callsTyped"]

/-! A map's row gives it no measure [TYPE-12], though its value holds its
capacity as a word: the premise refuses each use, where a check that asked only
for a type with elements took it. -/
#guard [borrowed Layout.cap, [.read (measureOf Layout.cap)]].all fun evs =>
  missedBy (measureUse (mapOf Ty.u8) evs) == ["callsTyped"]
#guard (tc.elem (mapOf Ty.u8)).isSome && !measureStepTyped tc (mapOf Ty.u8) Layout.cap true

/-- `&picked^.len`, which is typed and selects the place that holds 2 once the
machine holds the selection of two keys. -/
private def entriesLength : RPlace Ty := ⟨.binding "picked", [.deref, .measure Layout.len]⟩
private def entriesBody : Body Ty :=
  { selectionBody with locals := selectionBody.locals ++ [("n", Ty.u64, .ref)] }
#guard evTyped tc [] 0 entriesBody (.formRef "n" entriesLength)
#guard layoutTyped tc entriesBody entriesLength
private def heldSelection : Store :=
  { acts := [act], roots := [(localMap.root, .owned (.emptyMap 0)),
      ((Place.binding act "picked").root, .range localMap.keyedBase [localMap.entry [], localMap.entry [0, 255]] [first])] }
#guard match resolveFormation { ctx with body := entriesBody } (fun _ => 0) heldSelection act [] entriesLength with
  | some (.one q) => q == localMap.below [Layout.lengths, 2] &&
      heldSelection.get? q == some (.owned (.int 64 false 2))
  | _ => false
-- An ordinary range of the same places has a length no place holds.
#guard (selStep tc (fun _ => 0) heldSelection (.elems localMap.run [localMap.entry []]) (.measure Layout.len)).isNone
#guard (selStep tc (fun _ => 0) heldSelection (.elems localMap.keyedBase [localMap.entry []]) (.range viewTy 0 0)).isNone
-- The control: an entry of the same selection is selected.
#guard (resolveFormation { ctx with body := entriesBody } (fun _ => 0) heldSelection act []
  ⟨.binding "picked", [.deref, .index viewTy 0]⟩).isSome

-- A captured byte key has a place even when capacity and support are zero.
#guard match resolveFormation selectionCtx (fun _ => Sparse.index [97])
    { acts := [act], roots := [(localMap.root, .owned (.emptyMap 0))] } act []
    (tablePath.extend [.key 0]) with
  | some (.one q) => q == localMap.entry [97]
  | _ => false

private def selected : Held := .range base.keyedBase [atKey [], atKey [0, 255]] [first]
private def viewBody : Body Ty := { params := [("view", viewTy, .ref)] }
private def sparseArg (es : List Place) := Held.range localMap.keyedBase es []
private def sparseStart (es : List Place) : EntryStart :=
  { args := [("view", sparseArg es), (entryName "view", sparseArg es)]
    caller := [("table", .emptyMap 0)] }
private def callerStore (es : List Place) : Store :=
  { acts := (sparseStart es).acts, roots := (sparseStart es).roots }
private def callerRoots (es : List Place) : Root → Option Ty := stackRootTy [viewBody]
  { node := fun (_ : Unit) => none, caller := fun x => if x == "table" then some (mapOf Ty.u8) else none }
  [] (callerStore es)

-- Sparse defaults make arbitrarily many distinct slots readable. These
-- local checks alone give no bound on the size of a caller's selection.
private theorem sparseSlots (n : Nat) :
    ∃ es : List Place, es.length = n ∧
      rangeHeldOk (localMap.root, .range localMap.keyedBase es []) = true ∧
      placesApart es = true ∧
      ∀ p ∈ es, (callerStore es).placeExists p = true ∧ (callerStore es).get? p = some (.owned missing) := by
  refine ⟨(List.range n).map (fun i => localMap.below [Layout.slots, i]), by simp, ?_,
    DescribeProof.slots_list_apart localMap List.nodup_range, ?_⟩
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro p mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      apply beq_iff_eq.mpr
      rfl
    · apply RowPrefixReferencesProof.distinct_of_nodup
      refine ov_nodup_map_on _ _ ?_ List.nodup_range
      intro i _ j _ eq
      exact congrArg (fun p : Place => p.path.getLastD 0) eq
  · intro p mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl⟩

private theorem sparseBinding {es : List Place} {a : String × Held}
    (mem : a ∈ (sparseStart es).args) : a.2 = sparseArg es := by
  rcases List.mem_cons.mp mem with direct | copy
  · exact congrArg Prod.snd direct
  · exact congrArg Prod.snd (List.mem_singleton.mp copy)

private theorem sparseFormed {es : List Place}
    (ok : rangeHeldOk (localMap.root, .range localMap.keyedBase es []) = true) :
    (sparseStart es).Formed where
  args := by
    change ["view", entryName "view"].Nodup
    decide
  caller := by simp [sparseStart]
  refs a mem p hit := by
    rw [sparseBinding mem] at hit
    have root : p.root = localMap.root := by
      rcases hit with slot | support
      · obtain ⟨j, rfl⟩ := (ov_range_ok ok).1 p slot
        rfl
      · have eq : p = localMap := List.mem_singleton.mp support
        rw [eq]
    rw [root]
    exact ⟨rfl, List.mem_cons_self⟩
  known o mem := by
    change o ∈ ([] : List ObjId) at mem
    cases mem
  counted i x hit := by simp [sparseStart] at hit

private theorem sparseTyped {es : List Place}
    (ok : rangeHeldOk (localMap.root, .range localMap.keyedBase es []) = true) :
    StartTyped tc (some viewBody) [] (sparseStart es) (fun _ => mapOf Ty.u8) (fun _ => Ty.unit) where
  objects i x hit := by simp [sparseStart] at hit
  caller x v mem := by
    obtain ⟨rfl, rfl⟩ : x = "table" ∧ v = Owned.emptyMap 0 := by simpa [sparseStart] using mem
    refine ⟨rfl, Bool.eq_false_iff.mpr ?_, by decide +kernel⟩
    unfold Ne
    rw [machineName, Bool.or_eq_true_iff, String.startsWith_string_iff, String.startsWith_string_iff]
    decide +kernel
  args b eq := by cases eq; simp [viewBody]
  refs b eq x t param h mem := by
    cases eq
    obtain ⟨rfl, rfl⟩ : x = "view" ∧ t = viewTy := by simpa [viewBody] using param
    have same : h = sparseArg es := sparseBinding mem
    rw [same]
    unfold startSelects
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inl ok), rfl⟩

private theorem sparseStartFormed {es : List Place}
    (ok : rangeHeldOk (localMap.root, .range localMap.keyedBase es []) = true) :
    StartFormed tc (some viewBody) (sparseStart es) where
  formed := sparseFormed ok
  typed := ⟨_, _, sparseTyped ok, trivial⟩
  kept b _ := by
    intro x t h _ mem p hit o frozen
    have admitted := (sparseFormed ok).refs (x, h) mem p hit
    rw [frozen] at admitted
    obtain ⟨i, z, _, found, _⟩ := admitted
    simp [sparseStart] at found

private def sparseSetting := ({ ChapterSettingCases.input with inv := Inventory.of [] } : ChapterInput).chapterSetting

private def sparseSig : EntrySig sparseSetting :=
  let ty := MT.ref (.one viewTy)
  { fn := "main", params := [("view", ty, true)], ranges := [("view", .run)]
    ctx := { params := [("view", ty)] }
    contract := { params := ["view"], result := "result", requires := [], ensures := [] } }

private def sparseArrival (es : List Place) : ArrivalAt sparseSetting :=
  let point : SourcePt := { fn := "main", pos := [] }
  arrivalRead sparseSetting ValidityDigest.ofTrace referentBinding none []
    { point, act := (sparseStart es).act, origin := [] } (Machine.startAt point [] (sparseStart es))

private theorem sparseMeets {es : List Place}
    (capture : captureTyped sparseSetting (MT.owned viewTy) (some .run)
      (callerStore es) localMap (sparseArg es) = true) :
    EntryMeets sparseSetting sparseSig (sparseArrival es) ∧
      WritesNoFrozen sparseSetting sparseSig (sparseArrival es) := by
  have parts : comparisonParts sparseSetting sparseSig (sparseArrival es).entry
      (entryFrame sparseSetting sparseSig (sparseArrival es)).roots = some [] := by rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x ty isRef param
    change (x, ty, isRef) ∈ [("view", MT.ref (.one viewTy), true)] at param
    obtain ⟨rfl, tail⟩ := Prod.mk.inj (List.mem_singleton.mp param)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
    refine ⟨Place.binding (sparseStart es).act "view", sparseArg es, rfl, rfl, rfl, ?_, ?_⟩
    · intro bad
      cases bad
    · intro _
      exact ⟨rfl, localMap, MT.owned viewTy, rfl, rfl, capture⟩
  · unfold comparedApart
    rw [parts]
    rfl
  · intro s mem
    cases mem
  · intro x c mem
    change (x, c, PlaceKind.requirement) ∈ [] at mem
    cases mem
  · intro ps eq
    have empty := Option.some.inj (eq.symm.trans parts)
    subst ps
    intro p mem
    cases mem

-- The typed start and both argument bindings pass their checks,
-- even though the selection length cannot be represented in a word.
private theorem sparseStartUncounted : ∃ es : List Place,
    sparseSig.formed = true ∧
    StartFormed tc (some viewBody) (sparseStart es)
      (StatesMeet (σ := sparseSetting) MT.ownedTy? (sparseArrival es).history
        (sparseArrival es).store (sparseStart es)) ∧
    Receives sparseSig.params (sparseStart es).args ∧
    referencesFormed [viewBody] (fun _ _ => some true) (sparseStart es).args = true ∧
    EntryMeets sparseSetting sparseSig (sparseArrival es) ∧
    WritesNoFrozen sparseSetting sparseSig (sparseArrival es) ∧
    EntryArguments tc (callerStore es) (callerRoots es) viewBody
      (sparseStart es).act (sparseStart es).args ∧
    ¬ (sparseArg es).counted ∧ ¬ DescribeProof.StoreCounts (sparseArrival es).store := by
  obtain ⟨es, size, ok, apart, reads⟩ := sparseSlots (2 ^ 64)
  have capture : captureTyped sparseSetting (MT.owned viewTy) (some .run)
      (callerStore es) localMap (sparseArg es) = true := by
    change (placesApart es && true &&
      es.all (fun q => localMap.covers q && (ownedAt (callerStore es) q).any
        (fun w => typedHeld sparseSetting (.owned w) (MT.owned item)))) = true
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨apart, rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro q mem
    obtain ⟨i, rfl⟩ := (ov_range_ok ok).1 q mem
    exact Bool.and_eq_true_iff.mpr ⟨ov_covers_below localMap [Layout.slots, i], rfl⟩
  have ref : ReferenceAt tc (callerStore es) (callerRoots es) viewTy (sparseArg es) := by
    refine ⟨ok, item, by decide, ?_⟩
    intro p mem
    obtain ⟨presentAt, value⟩ := reads p mem
    refine ⟨presentAt, ?_, ?_⟩
    · unfold holdsFitExcept
      rw [value]
      change fitsTyExcept tc item missing [] = true
      decide
    · obtain ⟨j, rfl⟩ := (ov_range_ok ok).1 p mem
      rfl
  have arg : ∀ x t, (x, t, BindMode.ref) ∈ viewBody.params →
      ∀ v, (x, v) ∈ (sparseStart es).args → t = viewTy ∧ v = sparseArg es := by
    intro x t param v mem
    obtain ⟨rfl, rfl⟩ : x = "view" ∧ t = viewTy := by simpa [viewBody] using param
    exact ⟨rfl, sparseBinding mem⟩
  obtain ⟨met, writes⟩ := sparseMeets capture
  have uncounted : ¬ (sparseArg es).counted := Nat.not_lt.mpr (Nat.le_of_eq size.symm)
  have start := sparseStartFormed ok
  obtain ⟨caller, objects, typed, _⟩ := start.typed
  refine ⟨es, by decide +kernel, ⟨start.formed, start.kept, caller, objects, typed, ?_⟩,
    ⟨rfl, rfl⟩, rfl, met, writes,
    ⟨rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩,
    uncounted, fun counts => uncounted (counts (Place.binding (sparseStart es).act "view") (sparseArg es) rfl)⟩
  · intro i x hit
    simp [sparseStart] at hit
  · simp [entriesPaired, viewBody, sparseStart, Held.sameRef, sparseArg, Held.targets]
  · intro x t param v mem
    obtain ⟨rfl, rfl⟩ := arg x t param v mem
    exact ⟨.elems localMap.keyedBase es, rfl, Bool.or_eq_true_iff.mpr (.inl ok)⟩
  · simp [viewBody]
  · intro x t param v mem
    obtain ⟨rfl, rfl⟩ := arg x t param v mem
    exact ⟨ref, rfl⟩
  · intro x t param v mem
    obtain ⟨rfl, rfl⟩ := arg x t param v mem
    rfl
  · intro x t _ writes
    cases writes
  · rintro q ⟨x, param, h, get, mem⟩
    obtain rfl := List.mem_singleton.mp param
    have eq : some (sparseArg es) = some h := get
    cases Option.some.inj eq
    cases mem
  · intro q mem
    cases mem
  · intro q mem
    cases mem

#print axioms sparseStartUncounted

private def viewCtx : Ctx Ty := { ctx with body := viewBody }
private def viewStore : Store :=
  (incoming.setRoot (.binding act "view") (some selected)).setRoot
    (.binding act (entryName "view")) (some selected)
private def viewPath (step : StepR Ty) : RPlace Ty := ⟨.binding "view", [.deref, step]⟩

#guard tc.entryView viewTy == some item && (tc.rangeKind viewTy).isNone
#guard tc.rangeElem? viewTy == some item
#guard (tc.rangeElem? (mapOf Ty.u8)).isNone
#guard selFitsExcept tc viewStore [] viewTy selected.sel?
#guard selFitsExcept tc viewStore [] viewTy (emptyView first).sel?
#guard !selFitsExcept tc viewStore [] (mapOf Ty.u8) selected.sel?
#guard viewBody.placeTy tc (viewPath (.index viewTy 0)) == some item
#guard stepsTyped tc viewBody (viewPath (.index viewTy 0))
#guard !stepsTyped tc viewBody (viewPath (.range viewTy 0 1))
#guard match resolveFormation viewCtx (fun _ => 1) viewStore act [] (viewPath (.index viewTy 0)) with
  | some (.one q) => q == atKey [0, 255]
  | _ => false
#guard (resolveFormation viewCtx (fun _ => 2) viewStore act [] (viewPath (.index viewTy 0))).isNone
#guard argsMatch viewCtx (fun _ => 1) viewStore act (entryState viewBody) [viewTy]
  [.ref ⟨.binding "view", [.deref]⟩] [selected]
#guard argsMatch viewCtx (fun _ => 1) viewStore act (entryState viewBody) [item]
  [.ref (viewPath (.index viewTy 0))] [.ref (atKey [0, 255]) [first]]
#guard !argsMatch viewCtx (fun _ => 1) viewStore act (entryState viewBody) [item]
  [.ref (viewPath (.index viewTy 0))] [.ref (atKey [0, 255])]

/-! The entry accesses and returned codes of the three T7 one-object
cases. The shared object's state is held during each row. -/

private def names : Place := ⟨.constant "names", []⟩
private def slot (i : Nat) := names.below (Layout.slotPath i)
private def sliceAt (i : Nat) := Held.range names.run [slot i]
private def namesStore (b : Int) : Store :=
  let array := Owned.fullArray [.int 8 false 97, .int 8 false b]
  initial.setRoot names.root (some (.owned array))

private def readEntry (p : Place) (k : Int → Row Unit) : Row Unit :=
  .read p fun h =>
    match h with
    | .owned (.agg false 0 .nil) => k 0
    | .owned (.agg false 1 (.full (.int 8 false n) .nil)) => k n
    | _ => .outside "expected an Option of u8"

private def code (n : Int) : Row Unit := .finish (.ret [.int 8 false n])

private def resultOf (s : Store) (r : Row Unit) : Option Int :=
  match execRow { holding := [object] } r s [] with
  | .ok _ _ (.ret [.int 8 false n]) => some n
  | _ => none

private def twoKeys (k : Place → Place → Row Unit) : Row Unit :=
  .mapEntry (.ref base) (sliceAt 0) fun x =>
    .mapEntry (.ref base) (sliceAt 1) fun y =>
      match x, y with
      | .ref a [], .ref b [] => k a b
      | _, _ => .outside "a direct capture has no selecting set"

-- share-pos-map-entries-start-none-one-object
#guard resultOf (namesStore 98) (twoKeys fun a b =>
    readEntry a fun before =>
      .write a (.owned (present (.int 8 false 7))) <|
      .write b (.owned missing) <|
      .mapCount (.ref base) fun n => code (10 + before + if n == 1 then 3 else 0)) == some 13

-- share-pos-map-two-keys-one-entry-one-object
#guard resultOf (namesStore 97) (twoKeys fun a b =>
    .write a (.owned (present (.int 8 false 3))) <|
    .write b (.owned (present (.int 8 false 9))) <|
    readEntry a fun seen =>
      .mapCount (.ref base) fun n => code (if n == 1 then seen else 1)) == some 9

private def fillEntries : List Place → Row Unit
  | [] => .mapCount (.ref base) fun n => code (if n == 2 then 5 else 1)
  | p :: ps => .write p (.owned (present (.int 8 false 7))) (fillEntries ps)

-- share-pos-map-entries-through-a-set-reference-one-object
private def fillFromArgument : Bool := Id.run do
  let set := (Prelude.KeySet.mk 2 37 [[97], [98]]).owned
  let arg := Place.binding act "arg"
  let dst := Place.binding act "entries"
  let st := ((namesStore 98).setRoot first.root (some (.owned set))).setRoot arg.root (some (.ref first))
  let row : Row Unit := twoKeys fun a b =>
    .read arg fun keys => .mapEntries (.ref base) keys fun selection =>
      if selection == .range base.keyedBase [a, b] [first] then
        .write dst selection (fillEntries (selection.targets.getD []))
      else .outside "selection disagrees with the two byte keys"
  let .ok s es (.ret [.int 8 false status]) := execRow { holding := [object] } row st [] | return false
  let reads := ((RowEvent.accesses es).filter (·.kind == .read)).map (·.place)
  return status == 5 && reads == [slot 0, slot 1, arg, first, base] &&
    s.get? entry == some (.owned (present (.int 8 false 7))) &&
    s.get? (atKey [98]) == some (.owned (present (.int 8 false 7)))

#guard fillFromArgument

-- The case `share-neg-map-key-set-written-one-object` and
-- `share-neg-map-selected-key-set-write-invalidates-one-object` insert an
-- existing key into the selecting set.
-- A second set with the same content is a control for place identity.
private def reinsert (keys : List Prelude.MapKey) (target : Place) : Option Bool := do
  let set := (Prelude.KeySet.mk keys.length 37 keys).owned
  let st := ((namesStore 98).setRoot first.root (some (.owned set))).setRoot second.root (some (.owned set))
  let dst := Place.binding act "entries"
  let row : Row Unit := .mapEntries (.ref base) (.ref first) fun view =>
    .write dst view <|
    .keySetInsert {} (.ref target) (sliceAt 0) fun i => code i
  let .ok s es (.ret [.int 8 false 0]) := execRow { holding := [object] } row st [] | none
  guard (s.get? target == some (.owned set))
  guard (((RowEvent.accesses es).filter (·.writes)).map (·.place) == [dst, target])
  return refValid ((es.map fun e => Event.mk [] e.toEvKind [] false).toArray) dst.root

#guard reinsert [[97]] first == some false
#guard reinsert [[97], [98], [99]] first == some false
#guard reinsert [[97], [98], [99]] second == some true

end MapPlacesProbe
