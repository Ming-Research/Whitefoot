import Whitefoot.TypeProof.Storage

/-! # REF-2 and PRE-1 at a selected entry

The two T7 cases share-neg-map-key-set-written-one-object and
share-neg-map-selected-key-set-write-invalidates-one-object reinsert a
key already present. A call writes the key set even in that case.
-/

namespace MapReferences
open Kernel

local instance : DecidableEq Ty := Ty.decEq

private def table := L3.actualCells (Inventory.of []) (fun _ => none)
private def mapTy := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def item := Ty.option Ty.u8
private def body : Body Ty :=
  { params := [("map", mapTy, .own), ("keys", keySetTy, .own), ("other", keySetTy, .own)]
    locals := [("element", item, .ref), ("copy", item, .ref), ("payload", Ty.u8, .ref),
               ("setRef", keySetTy, .ref)] }
private def ctx : Ctx Ty := { tc := table, pr := fun _ _ => false, body, node := 0 }
private def via (r : String) : RPlace Ty := ⟨.binding r, [.deref]⟩
private def target : RPlace Ty := ⟨.binding "map", [.index mapTy 0]⟩
private def seed := (formRef ctx (entryState body) "setRef" (wholeOf "keys")).1

-- Start just after projecting one element of an entries selection. The
-- target alone is identical in the direct and the two selected captures.
private def capture (s : AState Ty) (_keys : RPlace Ty) :=
  s.bindRef "element" (resolve s target)

private def insertAgain (s : AState Ty) (p : RPlace Ty) :=
  (callStep ctx s [.ref p] [p] none).1

private def rejected (s : AState Ty) (r : String := "element") :=
  ((accessRejection ctx s (via r)).map (·.rule)) == some "REF-2"
private def keys : RPlace Ty := wholeOf "keys"
private def other : RPlace Ty := wholeOf "other"
private def left := capture seed keys
private def right := capture seed other
private def direct := (formRef ctx seed "element" target).1
private def alias := (formRef ctx left "copy" (via "element")).1
private def projected := selectRef alias (via "copy") 1 [("payload", 0)]

#guard rejected (insertAgain left keys)
#guard rejected (insertAgain left (via "setRef"))
#guard rejected (insertAgain (capture seed (via "setRef")) keys)
#guard !rejected (insertAgain right keys)
#guard !rejected (insertAgain direct keys)
#guard !rejected (writeEffect ctx left target)
#guard rejected (writeEffect ctx left (wholeOf "map"))
#guard rejected (insertAgain projected keys) "payload"
#guard rejected (consumeEffect ctx alias keys) "copy"
#guard rejected (alias.invalidate ctx (.scopeEnd ["keys"]) "scope") "copy"

private def rebound := capture alias other
#guard !rejected (insertAgain rebound keys)
#guard rejected (insertAgain rebound keys) "copy"
#guard !rejected (capture (insertAgain left keys) keys)

private def joined := { seed with holders := joinHolders left.holders right.holders }
#guard rejected (insertAgain joined keys)
#guard rejected (insertAgain joined other)

private def header : AState Ty :=
  let enter := left.atHeader 3 ["element"]
  let back := right.atHeader 3 ["element"]
  let summary := headerHolders [] enter.holders 3 [back]
  { seed with holders := enterHolders 3 enter.holders summary }
#guard rejected (insertAgain header keys)
#guard rejected (insertAgain header other)
#guard !rejected (writeEffect ctx header target)

end MapReferences
