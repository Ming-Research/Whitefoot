import Whitefoot.TypeProof.Storage

/-! # Key sets in windows, structs, map entries and loops [PRE-1, REF-2, EFF-5, FN-10]

Each group is the accepted and rejected source of the conformance cases it
names, as the ownership analysis reads it. The expected answers are those
cases' verdicts in `tests/conformance/manifest.jsonl`. In each pair only the
place the program writes, or one fact of the state, differs. -/

namespace MapReferencesTesting
open Kernel

local instance : DecidableEq Ty := Ty.decEq

private def mapOf (v : Ty) := Ty.prelude "ConcurrentHashMap" [v]
private def entriesOf (v : Ty) := Ty.prelude "Entries" [v]
private def setsTy := Ty.prelude "Slots" [keySetTy] [.lit 2]
private def groupTy := Ty.named (.program bundleModule "Group") [] [] []
private def inv := Inventory.of [("Group", {
  fields := [{ name := "keys", ty := keySetTy }, { name := "count", ty := Ty.u64 }] })]
private def tc := L3.actualCells inv (fun _ => none)

private def body : Body Ty :=
  { params := [("m", mapOf Ty.u8, .own), ("sets", setsTy, .own), ("spare", keySetTy, .own),
               ("group", groupTy, .own), ("groups", mapOf groupTy, .own), ("taken", keySetTy, .own),
               ("keys", keySetTy, .own)]
    locals := [("chosen", keySetTy, .ref), ("entries", entriesOf Ty.u8, .ref), ("slot", Ty.option Ty.u8, .ref)] }

-- The derivation grants bounds and variants, and `told` is whether it also
-- proves the positions 1 and 2 distinct. `direct` is whether the call at the
-- node applies a window row itself and not a function that declares it.
private def ctx (told : Bool) (direct : Bool := false) : Ctx Ty :=
  { tc, body := { body with rowCalls := if direct then [0] else [] }, node := 0,
    pr := fun _ q => match q with
      | .ltLen .. | .variant .. => true
      | .ne i j => told && ((i == 1 && j == 2) || (i == 2 && j == 1))
      | _ => false }

private def via (r : String) : RPlace Ty := ⟨.binding r, [.deref]⟩
private def setAt (i : Sym) : RPlace Ty := ⟨.binding "sets", [.index setsTy i]⟩
private def groupKeys (key : Sym) : RPlace Ty := ⟨.binding "groups", [.key key, .payload 1 0, .field 0]⟩

/-- `chosen = &set`, `entries = &m^[chosen^]`, `slot = &entries^[0]`. -/
private def selected (c : Ctx Ty) (set : RPlace Ty) : AState Ty × List OwnRejection :=
  [Ev.formRef "chosen" set, .formEntries "entries" (wholeOf "m") (via "chosen") 7,
   .formRef "slot" ⟨.binding "entries", [.deref, .index (entriesOf Ty.u8) 8]⟩].foldl
    (fun (s, rs) e => let (t, r) := evStep c s e; (t, rs ++ r)) (entryState body, [])

/-- Whether the selection forms, and `entries` and `slot` both stay usable
after `e` (`some true`) or both end by REF-2 (`some false`). -/
private def usable (set : RPlace Ty) (e : Ev Ty) (told : Bool := false) (direct : Bool := false) : Option Bool := do
  let c := ctx told direct
  let (s, []) := selected c set | none
  let after := (evStep c s e).1
  let rule := fun r => (accessRejection c after (via r)).map (·.rule)
  match rule "entries", rule "slot" with
  | none, none => some true
  | some "REF-2", some "REF-2" => some false
  | _, _ => none

private def insert (p : RPlace Ty) : Ev Ty := .call 1 [.ref p] [p] none false
private def rowOf (ps : List (List (StepR Ty))) : Ev Ty :=
  .call 1 [.ref (wholeOf "sets")] (ps.map fun s => ⟨.binding "sets", s⟩) none false
private def part (w : WinPart) : List (StepR Ty) := [.part setsTy w]
private def len : List (StepR Ty) := [.measure Layout.len]

-- ref2-neg-entries-after-a-key-set-at-an-unproved-position-is-written,
-- ref2-pos-entries-after-another-key-set-of-the-window-is-written
#guard usable (setAt 1) (insert (setAt 2)) == some false
#guard usable (setAt 1) (insert (setAt 2)) true == some true
#guard usable (setAt 1) (insert (setAt 1)) true == some false

-- ref2-pos-entries-after-another-key-set-of-the-window-is-exchanged [OP-11]
#guard usable (setAt 1) (.swap (setAt 2) (wholeOf "spare")) == some false
#guard usable (setAt 1) (.swap (setAt 2) (wholeOf "spare")) true == some true
#guard usable (setAt 1) (.swap (setAt 1) (wholeOf "spare")) true == some false
#guard usable (setAt 1) (.swap (wholeOf "spare") (setAt 1)) true == some false

-- ref2-neg-one-entry-after-the-window-of-its-key-set-is-cleared,
-- ref2-neg-entries-after-a-callee-takes-from-the-window-of-their-key-set,
-- ref2-pos-one-entry-after-a-key-set-is-placed-behind-its-own [OP-10]
#guard usable (setAt 1) (rowOf [part .filled, len]) (direct := true) == some false
#guard usable (setAt 1) (rowOf [part .last, len]) == some false
#guard usable (setAt 1) (.pop (wholeOf "sets") "taken") == some false
#guard usable (setAt 1) (rowOf [part .next, len]) == some true

-- ref2-neg-entries-after-a-map-entry-that-may-hold-their-key-set-is-written:
-- nothing proves two keys different [OWN-7]. An entry of the map the
-- selection reaches is another place than the one holding the set.
#guard usable (groupKeys 1) (insert ⟨.binding "groups", [.key 2]⟩) == some false
#guard usable (groupKeys 1) (insert ⟨.binding "groups", [.key 1]⟩) == some false
#guard usable (groupKeys 1) (insert ⟨.binding "m", [.key 2]⟩) == some true

-- PRE-1: a write to a prefix of the set's path ends the selection, a write to
-- a field beside the set does not (eff5-pos-field-written-beside-the-key-set).
#guard usable ⟨.binding "group", [.field 0]⟩ (insert (wholeOf "group")) == some false
#guard usable ⟨.binding "group", [.field 0]⟩ (insert ⟨.binding "group", [.field 1]⟩) == some true

-- SHARE-3: a statement's completion ends every reference into the state,
-- and so a selection by a set of that state.
#guard usable ⟨.state "s", [.field 0]⟩ (.atomicEnd "s") == some false
#guard usable ⟨.state "s", [.field 0]⟩ (.atomicEnd "t") == some true

-- A set whose reference has ended, or a consumed set, selects nothing. A
-- clearing ends the reference though its bound is granted; the call of a
-- function whose row writes the same parts keeps it then [OP-10].
private def reselect (before : Ev Ty) (set : RPlace Ty) (direct : Bool := false) : Bool :=
  let c := ctx false direct
  let s := (evStep c (selected c (setAt 1)).1 before).1
  (evStep c s (.formEntries "entries" (wholeOf "m") set 9)).2.isEmpty
#guard !reselect (rowOf [part .filled, len]) (via "chosen") (direct := true)
#guard reselect (rowOf [part .filled, len]) (via "chosen")
#guard reselect (rowOf [part .next, len]) (via "chosen")
#guard !reselect (.init "taken" (.leaf (.use (wholeOf "keys") .move))) (wholeOf "keys")
#guard reselect (.init "taken" (.leaf (.use (wholeOf "spare") .move))) (wholeOf "keys")

/-! ## Rounds of a loop -/

private def noFacts : Nat → Query Ty → Bool := fun _ q =>
  match q with
  | .ltLen .. => true
  | _ => false

private def loopBody (nodes : List (Node Ty)) : Body Ty :=
  { params := [("m", mapOf Ty.u8, .own), ("keys", keySetTy, .own), ("other", keySetTy, .own),
               ("third", keySetTy, .own), ("more", Ty.bool, .own)]
    locals := [("entries", entriesOf Ty.u8, .ref), ("fresh", entriesOf Ty.u8, .ref), ("one", Ty.option Ty.u8, .ref)]
    nodes }

private def rulesOf (b : Body Ty) : List String :=
  ((analyzeBody tc noFacts b).rejections.map (·.rule)).eraseDups
private def settled (b : Body Ty) : Bool := (analyzeBody tc noFacts b).converged

-- ref2-neg-entries-after-their-key-set-is-written-in-the-next-round and
-- ref2-neg-one-entry-after-its-key-set-is-written-in-the-next-round
private def nextRound (used : String) (written : String) : Body Ty := loopBody [
  { evs := [.formEntries "entries" (wholeOf "m") (wholeOf "keys") 0,
            .formRef "one" ⟨.binding "entries", [.deref, .index (entriesOf Ty.u8) 1]⟩], succ := [1] },
  { evs := [.branch (wholeOf "more")], succ := [2, 3] },
  { evs := [.read (via used), insert (wholeOf written)], back := some 1 },
  {}]
#guard rulesOf (nextRound "entries" "keys") == ["REF-2"]
#guard rulesOf (nextRound "one" "keys") == ["REF-2"]
#guard rulesOf (nextRound "entries" "other") == []
#guard rulesOf (nextRound "one" "other") == []

-- The variable is rebound in the round, through an alias, to a selection by
-- another set. The round after may hold either selection [REF-1].
private def rebound (written : String) : Body Ty := loopBody [
  { evs := [.formEntries "entries" (wholeOf "m") (wholeOf "keys") 0], succ := [1] },
  { evs := [.branch (wholeOf "more")], succ := [2, 3] },
  { evs := [.read (via "entries"), .formEntries "fresh" (wholeOf "m") (wholeOf "other") 1,
            .formRef "entries" (via "fresh")], succ := [4] },
  { evs := [insert (wholeOf written), .read (via "entries")] },
  { evs := [], back := some 1 }]
#guard rulesOf (rebound "keys") == ["REF-2"]
#guard rulesOf (rebound "other") == ["REF-2"]
#guard rulesOf (rebound "third") == []
#guard ["keys", "other", "third"].all fun w => settled (rebound w)

/-! ## Calls and self-tail transfers -/

-- eff5-neg-outer-key-set-written-beside-the-entries-of-an-inner-one: the
-- inner selection's set lies in an entry the outer set selected.
private def innerCall (written : RPlace Ty) : Bool :=
  let outerTy := entriesOf groupTy
  refArgsApart tc (fun _ _ q => match q with | .ltLen .. | .variant .. => true | _ => false)
    [{ params := [("groups", mapOf groupTy, .own), ("m", mapOf Ty.u8, .own), ("keys", keySetTy, .own),
                  ("other", keySetTy, .own)]
       locals := [("outer", outerTy, .ref), ("slot", Ty.option groupTy, .ref), ("group", groupTy, .ref),
                  ("inner", entriesOf Ty.u8, .ref)]
       nodes := [{ evs := [
         .formEntries "outer" (wholeOf "groups") (wholeOf "keys") 0,
         .formRef "slot" ⟨.binding "outer", [.deref, .index outerTy 1]⟩,
         .selectRef (via "slot") 1 [("group", 0)],
         .formEntries "inner" (wholeOf "m") ⟨.binding "group", [.deref, .field 0]⟩ 2,
         .call 1 [.ref (via "inner"), .ref written] [written] none false] }] },
     { params := [("es", entriesOf Ty.u8, .ref), ("ks", keySetTy, .ref)],
       row := [⟨.reads, ⟨"es", []⟩⟩, ⟨.writes, ⟨"ks", []⟩⟩] }]
#guard !innerCall (wholeOf "keys")
#guard !innerCall ⟨.binding "group", [.deref, .field 0]⟩
#guard innerCall (wholeOf "other")

-- fn10-neg-entries-that-may-depend-on-a-local-key-set and
-- fn10-neg-one-entry-over-a-local-key-set: one branch selects by a set the
-- activation owns.
private def transfer (set : RPlace Ty) (one : Bool) : Bool :=
  let picked := via "picked"
  let arg := if one then ⟨.binding "picked", [.deref, .index (entriesOf Ty.u8) 3]⟩ else picked
  tailArgsFromParams tc (fun _ => noFacts)
    [{ params := [("m", mapOf Ty.u8, .ref), ("ks", keySetTy, .ref), ("more", Ty.bool, .own),
                  ("es", if one then Ty.option Ty.u8 else entriesOf Ty.u8, .ref)]
       locals := [("tmp", keySetTy, .own), ("picked", entriesOf Ty.u8, .ref)]
       nodes := [
         { evs := [.init "tmp" (.leaf (.lit (Prelude.KeySet.owned {}))), .branch (wholeOf "more")], succ := [1, 2] },
         { evs := [.formEntries "picked" (via "m") set 0], succ := [3] },
         { evs := [.formEntries "picked" (via "m") (via "ks") 1], succ := [3] },
         { evs := [.call 0 [.ref (via "m"), .ref (via "ks"), .own (.lit (.bool false)), .ref arg] [] none true] }] }]
#guard !transfer (wholeOf "tmp") false
#guard !transfer (wholeOf "tmp") true
#guard transfer (via "ks") false
#guard transfer (via "ks") true

/-! ## The arguments after an in-place update's take [OP-12, REF-2]

`set target = f(move target, argument)` after `let k = &source`: the first
argument takes the target before the later one is evaluated. -/

private def nestTy := Ty.named (.program bundleModule "Nest") [] [] []
private def nestCells := L3.actualCells (Inventory.of [
  ("Group", { fields := [{ name := "keys", ty := keySetTy }, { name := "count", ty := Ty.u64 }] }),
  ("Nest", { fields := [{ name := "group", ty := groupTy }, { name := "beside", ty := keySetTy }] })])
  (fun _ => none)
private def inNest (path : List Nat) : RPlace Ty := ⟨.binding "nest", path.map .field⟩

/-- The rules that reject the update, with `after` run at the node behind it. -/
private def updateRules (source target : RPlace Ty) (argument : Arg Ty) (after : List (Ev Ty) := []) :
    List String :=
  let caller : Body Ty :=
    { params := [("m", mapOf Ty.u8, .own), ("nest", nestTy, .own), ("other", nestTy, .own)]
      locals := [("k", keySetTy, .ref)]
      syms := [(5, "k")]
      nodes := [{ evs := [.formRef "k" source], succ := [1] },
        { evs := [.update target 1 [argument] []], succ := [2] }, { evs := after, succ := [3] },
        { evs := [.ret none none], succ := [] }] }
  (checkOwnership nestCells (fun _ _ _ => false) [caller, {}]).map (·.rule)

private def byKey : Arg Ty := .own (.use ⟨.binding "m", [.key 5]⟩ .bare)
private def entryByKey : Arg Ty := .ref ⟨.binding "m", [.key 5]⟩
private def itself : Arg Ty := .ref (via "k")

-- ref2-neg-update-takes-the-key-of-a-later-entry-with-its-binding, and with
-- its field; the entry itself or a reference to it.
#guard updateRules (inNest [0, 0]) (inNest []) byKey == ["REF-2"]
#guard updateRules (inNest [0, 0]) (inNest [0]) byKey == ["REF-2"]
#guard updateRules (inNest [0, 0]) (inNest [0]) entryByKey == ["REF-2"]
-- ref2-neg-update-passes-a-reference-into-its-target, and to its target
#guard updateRules (inNest [0, 0]) (inNest [0]) itself == ["REF-2"]
#guard updateRules (inNest [0]) (inNest [0]) itself == ["REF-2"]
-- ref2-pos-update-with-a-later-key-elsewhere: another binding, a sibling field
#guard updateRules ⟨.binding "other", [.field 0]⟩ (inNest []) byKey == []
#guard updateRules (inNest [1]) (inNest [0]) byKey == []
#guard updateRules (inNest [1]) (inNest [0]) itself == []
-- A target whose type has copy is read and stays in place.
#guard updateRules (inNest [0, 1]) (inNest [0, 1]) itself == []
-- ref2-pos-reference-to-an-update-target-after-the-update; one into the
-- target ends with the update.
#guard updateRules (inNest [0]) (inNest [0]) (.own (.lit (.int 8 false 0))) [.read (via "k")] == []
#guard updateRules (inNest [0, 0]) (inNest [0]) (.own (.lit (.int 8 false 0))) [.read (via "k")] == ["REF-2"]

/-- The rules that reject `set target = f(move target, k)` behind the join of
two arms, which form `k` to `left` and to `right`. -/
private def joinedRules (left right target : RPlace Ty) : List String :=
  let caller : Body Ty :=
    { params := [("nest", nestTy, .own), ("other", nestTy, .own)]
      locals := [("k", groupTy, .ref)]
      nodes := [{ evs := [], succ := [1, 2] }, { evs := [.formRef "k" left], succ := [3] },
        { evs := [.formRef "k" right], succ := [3] }, { evs := [.update target 1 [itself] []], succ := [4] },
        { evs := [.ret none none], succ := [] }] }
  (checkOwnership nestCells (fun _ _ _ => false) [caller, {}]).map (·.rule)

/-- The rules that reject the same update in a loop, whose rounds each form
`k` to `next` behind it. -/
private def loopedRules (first next target : RPlace Ty) : List String :=
  let caller : Body Ty :=
    { params := [("nest", nestTy, .own), ("other", nestTy, .own)]
      locals := [("k", groupTy, .ref)]
      nodes := [{ evs := [.formRef "k" first], succ := [1] }, { evs := [], succ := [2, 3] },
        { evs := [.update target 1 [itself] [], .formRef "k" next], succ := [], back := some 1 },
        { evs := [.ret none none], succ := [] }] }
  (checkOwnership nestCells (fun _ _ _ => false) [caller, {}]).map (·.rule)

private def otherGroup : RPlace Ty := ⟨.binding "other", [.field 0]⟩
private def otherBeside : RPlace Ty := ⟨.binding "other", [.field 1]⟩

-- ref2-neg-update-passes-a-joined-reference-to-its-target, the target in
-- either arm; ref2-pos-update-beside-joined-references-elsewhere
#guard joinedRules otherGroup (inNest [0]) (inNest [0]) == ["REF-2"]
#guard joinedRules (inNest [0]) otherGroup (inNest [0]) == ["REF-2"]
#guard joinedRules otherGroup (inNest [1]) (inNest [0]) == []
-- ref2-neg-update-passes-a-reference-a-loop-rebinds-to-its-target,
-- ref2-pos-update-passes-a-reference-a-loop-rebinds-elsewhere
#guard loopedRules otherGroup (inNest [0]) (inNest [0]) == ["REF-2"]
#guard loopedRules otherGroup otherBeside (inNest [0]) == []

end MapReferencesTesting
