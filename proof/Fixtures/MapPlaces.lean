import Whitefoot.Interface.Relations
import Whitefoot.TypeProof.Storage
import Whitefoot.Interpreter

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
private def captured (selector : Place) : Held := .range base [entry] [selector]
private def emptyView (selector : Place) : Held := .range base [] [selector]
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

-- A selection is indexed in the order of the captured keys. Neither an
-- empty view nor one with adjacent offsets becomes ordinary run storage.
private def viewTy := Ty.prelude "Entries" [Ty.u8]
private def selected : Held := .range base [atKey [], atKey [0, 255]] [first]
private def viewBody : Body Ty := { params := [("view", viewTy, .ref)] }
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

end MapPlacesProbe
