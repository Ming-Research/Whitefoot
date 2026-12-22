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
private def viewTy := Ty.prelude "Entries" [Ty.u8]
private def item := Ty.option Ty.u8
private def body : Body Ty :=
  { params := [("map", mapTy, .own), ("keys", keySetTy, .own), ("other", keySetTy, .own)]
    locals := [("view", viewTy, .ref), ("element", item, .ref), ("copy", item, .ref), ("payload", Ty.u8, .ref),
               ("setRef", keySetTy, .ref)] }
-- The derivation grants each subscript bound, so a formation after the row's
-- call is judged on the key sets it depends on and not on OP-4's bound.
private def ctx : Ctx Ty :=
  { tc := table, pr := fun _ q => match q with | .ltLen .. => true | _ => false, body, node := 0 }
private def via (r : String) : RPlace Ty := ⟨.binding r, [.deref]⟩
private def target : RPlace Ty := ⟨.binding "map", [.key 0]⟩
private def seed := (formRef ctx (entryState body) "setRef" (wholeOf "keys")).1

-- Capture the set and then project one entry. Writes to the entry and
-- writes to the set have different consequences for this reference.
private def capture (s : AState Ty) (keys : RPlace Ty) :=
  let formed := (evStep ctx s (.formEntries "view" (wholeOf "map") keys 1)).1
  (formRef ctx formed "element" ⟨.binding "view", [.deref, .index viewTy 0]⟩).1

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
  { seed with holders := enterHolders 3 enter.live enter.holders summary }
#guard rejected (insertAgain header keys)
#guard rejected (insertAgain header other)
#guard !rejected (writeEffect ctx header target)

-- Both calls pass only map locations below an incoming parameter. Only
-- the second selection through the alias depends on a local key set.
private def tailProgram (localSet : Bool) : OwnProgram Ty :=
  let source := if localSet then wholeOf "tmp" else via "ks"
  let args := [Arg.ref (via "m"), .ref (via "ks"), .ref (via "picked")]
  [{ params := [("m", mapTy, .ref), ("ks", keySetTy, .ref), ("es", viewTy, .ref)]
     locals := [("tmp", keySetTy, .own), ("alias", keySetTy, .ref), ("picked", viewTy, .ref)]
     nodes := [{ evs := [.init "tmp" (.leaf (.lit (Prelude.KeySet.owned {}))),
                         .formRef "alias" source, .formEntries "picked" (via "m") (via "alias") 0,
                         .call 0 args [] none true] }] }]

private def tailRoots (localSet : Bool) :=
  tailArgsFromParams table (fun _ _ _ => false) (tailProgram localSet)

#guard tailRoots false
#guard !tailRoots true

/-! ## The key sets of a reference argument at a call [EFF-5, PRE-1]

The caller owns a map whose entries hold key sets and two further sets. It
selects entries by `set` and passes them to function 1. Each pair of guards
changes only `set`, which no comparison but `argSetsApart` reads. The
derivation grants the variant facts a payload's formation asks [REF-1]. -/

private def argSets (set : RPlace Ty) (call : Ev Ty) (params : List (String × Ty × BindMode))
    (row : List RowEntry) : Bool :=
  refArgsApart table (fun _ _ q => match q with | .variant .. => true | _ => false)
    [{ params := [("map", Ty.prelude "ConcurrentHashMap" [keySetTy], .own), ("keys", keySetTy, .own),
                  ("other", keySetTy, .own)]
       locals := [("picked", Ty.prelude "Entries" [keySetTy], .ref)]
       nodes := [{ evs := [.formEntries "picked" (wholeOf "map") set 0, call] }] },
     { params, row }]

private def picked : RPlace Ty := via "picked"
private def es : String × Ty × BindMode := ("es", Ty.prelude "Entries" [keySetTy], .ref)

-- The call writes `keys` through its second reference argument, or reads it.
private def besideSet (cat : RowCat) (set : RPlace Ty) :=
  argSets set (.call 1 [.ref picked, .ref keys] (if cat == .writes then [keys] else []) none false)
    [es, ("ks", keySetTy, .ref)] [⟨.reads, ⟨"es", []⟩⟩, ⟨cat, ⟨"ks", []⟩⟩]
#guard !besideSet .writes keys
#guard besideSet .writes other
#guard besideSet .reads keys

-- The call writes the selected entries through its one argument, and an
-- entry of the map may hold the selecting set.
private def ownWrite (set : RPlace Ty) :=
  argSets set (.call 1 [.ref picked] [picked] none false) [es] [⟨.writes, ⟨"es", []⟩⟩]
#guard !ownWrite ⟨.binding "map", [.key 0, .payload 1 0]⟩
#guard ownWrite keys

-- The call consumes `keys` as an owned argument.
private def besideMove (set : RPlace Ty) :=
  argSets set (.call 1 [.ref picked, .own (.use keys .move)] [] none false)
    [es, ("ks", keySetTy, .own)] [⟨.reads, ⟨"es", []⟩⟩]
#guard !besideMove keys
#guard besideMove other

-- An atomic update consumes its target `keys` as its first argument [OP-12].
private def besideUpdate (set : RPlace Ty) :=
  argSets set (.update keys 1 [.ref picked] []) [("ks", keySetTy, .own), es] [⟨.reads, ⟨"es", []⟩⟩]
#guard !besideUpdate keys
#guard besideUpdate other

end MapReferences
