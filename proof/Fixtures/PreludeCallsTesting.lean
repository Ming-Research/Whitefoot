import Whitefoot.Prelude.Supplied
import Whitefoot.Interface.Relations
import Whitefoot.ValidityDigest
import Whitefoot.FactsClosure
import Whitefoot.MachineKey
import Whitefoot.TypeProof.Storage
import Whitefoot.Rows

/-! # Supplied storage, key-set and scan calls against the specification's rules

Each run links one PRE-1 function, calls it from a caller's bindings and
compares what the call leaves with OP-10, OP-11, OP-13 and PRE-1. A window is
compared part by part, so a slot that kept a moved element or a wrong ring
head fails. A call outside its record's requirement gives no execution. -/

namespace PreludeCallsTesting
open Kernel Kernel.Prelude

abbrev PC := CallPoint Nat
private def u8 : Ty := .int 8 false
private def byte (n : Nat) := Owned.int 8 false (Int.ofNat n)
def word (n : Nat) := Owned.int 64 false (Int.ofNat n)
def here := Place.binding ([], 0)

def value (v : Owned) : Actual PC :=
  ⟨.byValue false none [] "", fun k => k (.owned v)⟩
def ref (name : String) (h : Held) : Actual PC := ⟨.ref [⟨.binding name, []⟩], fun k => k h⟩
def borrow (name : String) : Actual PC := ref name (.ref (here name))
private def moved (name : String) : Actual PC :=
  ⟨.byValue true (some ⟨.binding name, []⟩) [] "", fun k => .consume (here name) k⟩
private def returned (p : Place) : Row PC :=
  .consume p fun h =>
    match h with
    | .owned v => .finish (.ret [v])
    | _ => .outside "a reference result"

/-- Put values and then references into the caller's bindings, make one call
and return its result, with the machine it leaves. -/
def exec (name : String) (types : List Ty) (roots : List (String × Owned))
    (args : List (Actual PC)) (env : Env := {}) (consts : List CArg := [])
    (form : Row PC → Row PC := id) : Option (Owned × Machine PC) := do
  let c ← LinkedCode.ofInstances (Inventory.of []) env.inputs 0 [{ id := "it", name, types, consts }]
    fun defs i _ =>
      match defs, i with
      | _, 0 => roots.foldr (fun (n, v) rest => .write (here n) (.owned v) rest) (form (.finish (.goto (.source 1))))
      | [d], 1 => d.invoke args (here "res") (.source 2)
      | _, _ => returned (here "res")
  let .ended [(.owned v)] m := run c env 40 | none
  return (v, m)

private def left (r : Option (Owned × Machine PC)) (names : List String) :
    Option (Owned × List (Option Held)) :=
  r.map fun (v, m) => (v, names.map fun n => m.store.get? (here n))

/-- The paths below binding `x` written after the caller's setup. -/
private def writes (r : Option (Owned × Machine PC)) (x : String) : List Path :=
  match r with
  | none => []
  | some (_, m) => (m.trace.toList.filterMap fun e =>
      match e.kind with
      | .access a => if a.kind == .write && a.place.root == (here x).root then some a.place.path else none
      | _ => none).drop 1

/-- WIN-1: logical element `i` lies at slot `(head + i) mod cap`, and a slot
with no element holds none. -/
private def window (cap head : Nat) (xs : List Owned) : Owned :=
  let slots := (List.range cap).map fun j => xs[(j + cap - head) % cap]?
  .agg false 0 (Parts.ofList ([word xs.length, word cap, word head, .agg false 0 (Parts.ofList slots)].map some))

private def slotsTy (n : Nat) := Ty.prelude "Slots" [u8] [.lit n]
private def ringTy (n : Nat) := Ty.prelude "Ring" [u8] [.lit n]
private def bytes (xs : List Nat) := xs.map byte
private def own (v : Owned) : Option Held := some (.owned v)

-- A supplied entry may name a parameter even when no slot is touched.
-- A member inherits its starter's holding until it has its own.
private def observed : Place := ⟨.state ([], 7), []⟩
private def observedStore : Store :=
  { roots := [(observed.root, .owned (window 4 3 (bytes [10, 20]))),
              ((here "view").root, .ref observed)] }
private def observer : Strand PC := { id := [1], frames := [] }
#guard windowOperand observedStore observer ([], 0) .clear "view" == some observed
#guard windowChange observedStore observer observed == none
#guard windowChange observedStore { observer with holding := [([], 7)] } observed ==
  some ⟨observed, 2, 3, 4⟩
#guard windowChange observedStore { observer with member := true, within := [([], 7)] } observed ==
  some ⟨observed, 2, 3, 4⟩
#guard windowChange observedStore
  { observer with member := true, within := [([], 7)], holding := [([], 8)] } observed == none

/-! ## Window rows [OP-10] -/

-- The elements wrap around the end of the ring's storage. Insertion at
-- index 1 moves two of them and keeps the slot of index 0 unwritten.
private def ringBefore := window 4 2 (bytes [10, 20, 30])
private def inserted (at_ : Nat) := exec "insert_at" [ringTy 4, u8] [("w", ringBefore)]
  [borrow "w", value (word at_), value (byte 99)]
#guard left (inserted 0) ["w"] == some (.unit, [own (window 4 2 (bytes [99, 10, 20, 30]))])
#guard left (inserted 1) ["w"] == some (.unit, [own (window 4 2 (bytes [10, 99, 20, 30]))])
#guard left (inserted 3) ["w"] == some (.unit, [own (window 4 2 (bytes [10, 20, 30, 99]))])
#guard (inserted 4).isNone
#guard !(writes (inserted 1) "w").contains [] && !(writes (inserted 1) "w").contains (Layout.slotPath 2)
#guard (exec "insert_at" [slotsTy 1, u8] [("w", window 1 0 (bytes [1]))]
  [borrow "w", value (word 0), value (byte 2)]).isNone

private def removed (at_ : Nat) := exec "remove_at" [ringTy 4, u8] [("w", ringBefore)] [borrow "w", value (word at_)]
#guard left (removed 0) ["w"] == some (byte 10, [own (window 4 2 (bytes [20, 30]))])
#guard left (removed 1) ["w"] == some (byte 20, [own (window 4 2 (bytes [10, 30]))])
#guard left (removed 2) ["w"] == some (byte 30, [own (window 4 2 (bytes [10, 20]))])
#guard (removed 3).isNone

private def appended (cap : Nat) := exec "append" [slotsTy cap, ringTy 3]
  [("d", window cap 0 (bytes [1])), ("s", window 3 2 (bytes [2, 3]))] [borrow "d", borrow "s"]
#guard left (appended 4) ["d", "s"] ==
  some (.unit, [own (window 4 0 (bytes [1, 2, 3])), own (window 3 2 [])])
#guard left (appended 3) ["d", "s"] ==
  some (.unit, [own (window 3 0 (bytes [1, 2, 3])), own (window 3 2 [])])
#guard (appended 2).isNone
#guard !(writes (appended 4) "d").contains [] && !(writes (appended 4) "d").contains (Layout.slotPath 0)

private def split (at_ : Nat) := exec "split_off" [ringTy 3, slotsTy 3]
  [("s", window 3 2 (bytes [1, 2, 3])), ("d", window 3 0 (bytes [9]))]
  [borrow "s", value (word at_), borrow "d"]
#guard left (split 1) ["s", "d"] ==
  some (.unit, [own (window 3 2 (bytes [1])), own (window 3 0 (bytes [9, 2, 3]))])
#guard left (split 3) ["s", "d"] ==
  some (.unit, [own (window 3 2 (bytes [1, 2, 3])), own (window 3 0 (bytes [9]))])
#guard !(writes (split 1) "s").contains []
#guard (split 0).isNone
#guard (split 4).isNone

-- A front row moves the head by one and no element, and its write ends
-- every reference into the window.
private def pushed (head : Nat) := exec "place_front" [ringTy 3, u8] [("w", window 3 head (bytes [5]))]
  [borrow "w", value (byte 4)]
#guard left (pushed 0) ["w"] == some (.unit, [own (window 3 2 (bytes [4, 5]))])
#guard left (pushed 1) ["w"] == some (.unit, [own (window 3 0 (bytes [4, 5]))])
#guard (writes (pushed 0) "w").contains []
#guard (exec "place_front" [ringTy 1, u8] [("w", window 1 0 (bytes [5]))] [borrow "w", value (byte 4)]).isNone
private def popped (xs : List Nat) := exec "take_front" [ringTy 3, u8] [("w", window 3 2 (bytes xs))] [borrow "w"]
#guard left (popped [4, 5]) ["w"] == some (byte 4, [own (window 3 0 (bytes [5]))])
#guard (popped []).isNone

private def grown (to : Nat) := exec "grow" [u8] [("b", rebox (window 2 0 (bytes [5])))]
  [borrow "b", value (word to)]
#guard left (grown 3) ["b"] == some (.unit, [own (rebox (window 3 0 (bytes [5])))])
#guard left (grown 2) ["b"] == some (.unit, [own (rebox (window 2 0 (bytes [5])))])
#guard (grown 1).isNone

/-- Clearing releases the elements in ascending logical order. The first
element is in the last slot, so storage order is the other one. -/
private def clearOrder : Option (List ObjId) := do
  let handle := Ty.prelude "Shared" [u8]
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "mk", name := "shared_new", types := [u8] },
     { id := "clear", name := "clear", types := [Ty.prelude "Ring" [handle] [.lit 2], handle] }]
    fun defs i _ =>
      match defs, i with
      | [mk, _], 0 => mk.invoke [value (byte 1)] (here "a") (.source 1)
      | [mk, _], 1 => mk.invoke [value (byte 2)] (here "b") (.source 2)
      | _, 2 => .consume (here "a") fun a => .consume (here "b") fun b =>
        match a, b with
        | .owned x, .owned y => .write (here "w") (.owned (window 2 1 [x, y])) (.finish (.goto (.source 3)))
        | _, _ => .outside "expected two handles"
      | [_, clear], 3 => clear.invoke [borrow "w"] (here "res") (.source 4)
      | _, _ => returned (here "res")
  let .ended [(.owned .unit)] m := run c {} 40 | none
  guard (m.store.get? (here "w") == own (window 2 1 []))
  return m.trace.toList.filterMap fun e =>
    match e.kind with
    | .endOfLife o _ => some o
    | _ => none
#guard clearOrder == some [([], 0), ([], 1)]

/-! ## The exchange [OP-11] and constructions [OP-13] -/

private def boxU8 := Ty.prelude "Box" [u8]
private def swapped (second : String) := exec "swap" [boxU8]
  [("a", rebox (byte 1)), ("b", rebox (byte 2))] [borrow "a", borrow second]
#guard left (swapped "b") ["a", "b"] == some (.unit, [own (rebox (byte 2)), own (rebox (byte 1))])
#guard left (swapped "a") ["a", "b"] == some (.unit, [own (rebox (byte 1)), own (rebox (byte 2))])

private def segments (ns : List Nat) : Option (List Nat × Option Held) := do
  let from_ := Held.range (here "ns").run ((List.range ns.length).map fun i => (here "ns").below (Layout.slotPath i))
  let (v, m) ← exec "box_segments_filled" [u8] [("ns", .fullArray (ns.map word))] [ref "ns" from_, value (byte 7)]
  let .agg true 0 (.full inner .nil) := v | none
  let some (.agg _ _ slots) := inner.at? [Layout.slots] | none
  guard (slots.toList == List.replicate ns.sum (some (byte 7)))
  return (← L3.segmentsLengths inner, m.store.get? (here "ns"))
#guard segments [2, 0, 1] == some ([2, 0, 1], own (.fullArray ([2, 0, 1].map word)))
#guard segments [0] == some ([0], own (.fullArray [word 0]))
#guard segments [] == some ([], own (.fullArray []))

#guard (exec "slots_new" [u8] [] [] {} [.lit 3]).map (·.1) == some (window 3 0 [])
#guard (exec "ring_new" [u8] [] [] {} [.lit 3]).map (·.1) == some (window 3 0 [])
#guard (exec "box_ring_new" [u8] [] [value (word 2)]).map (·.1) == some (rebox (window 2 0 []))
#guard (exec "slots_into_array" [u8] [("w", window 2 0 (bytes [1]))] [moved "w"] {} [.lit 2]).isNone

/-! ## Maps and key sets [PRE-1] -/

private def someByte (n : Nat) := Owned.agg false 1 (.full (byte n) .nil)
private def none_ := Owned.agg false 0 .nil

/-- One key in the map; `gone` writes `None` under it again. -/
private def oneKey (gone : Bool) : Option Owned := do
  let slot := [Layout.slots, Sparse.index [97]]
  let m ← (Owned.emptyMap 0).setAt slot (some (someByte 4))
  if gone then m.setAt slot (some none_) else m
#guard oneKey true == some (Owned.emptyMap 0)
#guard ((oneKey true).bind mapCount, (oneKey false).bind mapCount) == (some 0, some 1)

-- Inserting one key needs 3 bytes for a while and retains 5: a peak of 8.
private def env (extent : Nat) : Env :=
  let maps : MapInputs := { cost := fun _ fresh =>
    if fresh.isEmpty then {} else { required := [3, 5], moves := [.acquire 3, .acquire 5, .free 3] } }
  { inputs := { maps, inputValue := fun _ _ => .owned (.int 65 false (Int.ofNat extent)) } }

private def scanWithin (limit : Nat) (gone : Bool := false) (ks : KeySet := {}) (extent : Nat := 2 ^ 64) := do
  let m ← oneKey gone
  let r := exec "map_scan_within" [u8] [("m", m), ("ks", ks.owned)]
    [borrow "m", value (word 0), value (word 1), value (word limit), borrow "ks"] (env extent)
  let (v, held) ← left r ["m", "ks"]
  guard (held.head? == some (own m))
  return (v, held[1]?.join, (writes r "ks").length)

-- `Next` is variant 0 of ScanStep and `Needs` variant 1. A step that needs
-- more than its limit leaves the set unwritten, and the size it names is
-- enough for the retry.
private def next (n : Nat) := Owned.agg false 0 (.full (word n) .nil)
private def needs (n : Nat) := Owned.agg false 1 (.full (word n) .nil)
private def held97 : KeySet := { keys := [[97]], bytes := 5 }
#guard scanWithin 7 == some (needs 8, own (KeySet.owned {}), 0)
#guard scanWithin 8 == some (next 0, own held97.owned, 1)
#guard (scanWithin 8 false {} 9).map (·.1) == some (next 9)
#guard (scanWithin 0 true).map (fun r => (r.1, r.2.1)) == some (next 0, own (KeySet.owned {}))
#guard (scanWithin 0 false held97).map (fun r => (r.1, r.2.1)) == some (next 0, own held97.owned)

-- A new key takes the index `len` had; a key the set holds keeps its own.
private def insertKey (n : Nat) := left (exec "key_set_insert" [] [("ks", held97.owned), ("k", .fullArray [byte n])]
  [borrow "ks", ref "k" (.range (here "k").run [(here "k").below (Layout.slotPath 0)])]
  { inputs := { maps := { cost := fun _ fresh =>
      if fresh.isEmpty then {} else { required := [2], moves := [.acquire 2] } } } }) ["ks"]
#guard insertKey 97 == some (word 0, [own held97.owned])
#guard insertKey 98 == some (word 1, [own (KeySet.owned { keys := [[97], [98]], bytes := 7 })])

/-! ## A window call and the entries its key set selects

`x` is `&m^[sets^[0]]`, formed before the call. The answers are those of the
cases ref2-neg-one-entry-after-the-window-of-its-key-set-is-cleared,
ref2-neg-entries-after-a-callee-takes-from-the-window-of-their-key-set and
ref2-pos-one-entry-after-a-key-set-is-placed-behind-its-own, read from the
trace of the supplied function's own accesses [REF-2]. -/

private def setsTy := Ty.prelude "Slots" [keySetTy] [.lit 2]
private def stays (name : String) (args : List (Actual PC)) : Option Bool := do
  let sets := here "sets"
  let form := fun (rest : Row PC) =>
    Row.mapEntries (.ref (here "m")) (.ref (sets.below (Layout.slotPath 0))) fun x => .write (here "x") x rest
  let (_, m) ← exec name [setsTy, keySetTy]
    [("m", .emptyMap 0), ("sets", window 2 0 [held97.owned])] (borrow "sets" :: args) {} [] form
  return refValid m.trace (here "x").root

private def spare := value (KeySet.owned {})
#guard stays "place_back" [spare] == some true
#guard stays "insert_at" [value (word 1), spare] == some true
#guard stays "insert_at" [value (word 0), spare] == some false
#guard stays "take_back" [] == some false
#guard stays "remove_at" [value (word 0)] == some false
#guard stays "clear" [] == some false

/- OP-10 ends even a selection whose bound still holds. The empty range
has no targets or key sets. Its base distinguishes it from the other range. -/
private def selectedBefore (name : String) :=
  let w := here "w"
  let first := w.below (Layout.slotPath 0)
  let form := fun (rest : Row PC) =>
    Row.write (here "elem") (.ref first) <|
    Row.write (here "empty") (.range w.run []) <|
    Row.write (here "prefix") (.range w.run [first]) <|
    Row.write (here "whole") (.ref w) <|
    Row.write (here "other") (.range (here "v").run []) rest
  exec name [slotsTy 2, u8] [("w", window 2 0 (bytes [1, 2])), ("v", window 2 0 [])]
    [borrow "w"] {} [] form

private def validityAfter (name : String) := (selectedBefore name).map fun (_, m) =>
  ["elem", "empty", "prefix", "whole", "other"].map fun x => refValid m.trace (here x).root

#guard validityAfter "take_back" == some [false, false, false, true, true]
#guard validityAfter "clear" == some [false, false, false, true, true]

-- ref2-neg-empty-range-after-clear also starts with an empty window.
#guard (exec "clear" [slotsTy 2, u8] [("w", window 2 0 [])] [borrow "w"] {} []
  (Row.write (here "empty") (.range (here "w").run []))).map
    (fun (_, m) => refValid m.trace (here "empty").root) == some false

-- PRE-1 permits no whole-window access here. Ignore the setup write.
private def accessesRoot (r : Option (Owned × Machine PC)) (x : String) : Bool :=
  match r with
  | none => true
  | some (_, m) => (m.trace.toList.filterMap fun e =>
      match e.kind with
      | .access a => if a.place == here x then some a else none
      | _ => none).length != 1

#guard !accessesRoot (exec "place_back" [slotsTy 2, u8] [("w", window 2 0 (bytes [1]))]
  [borrow "w", value (byte 2)]) "w"
#guard !(writes (selectedBefore "take_back") "w").contains []
#guard !(writes (selectedBefore "clear") "w").contains []
#guard !(writes (removed 1) "w").contains []
#guard !(writes (appended 4) "s").contains []

/-- Compare the complete ordered accesses to the operands, excluding
only their initial installation. Failure to execute is a separate result. -/
private def operandTrace (names : List String) (result : Option (Owned × Machine PC)) :
    Option (List (AccessKind × Place)) := do
  let (_, m) ← result
  let roots := names.map fun x => (here x).root
  let events := m.trace.toList.filterMap fun e => match e.kind with
    | .access a => if roots.contains a.place.root then some (a.kind, a.place) else none
    | _ => none
  guard (events.take names.length == names.map fun x => (AccessKind.write, here x))
  return events.drop names.length

private def wordsAt (x : String) : List (AccessKind × Place) :=
  [Layout.len, Layout.cap, Layout.head].map fun w => (.read, (here x).below [w])

private def slotAt (x : String) (i : Nat) := (here x).below (Layout.slotPath i)
private def resizeAt (x : String) := (AccessKind.write, (here x).below [Layout.len])

#guard operandTrace ["w"] (exec "place_back" [slotsTy 2, u8] [("w", window 2 0 (bytes [1]))]
  [borrow "w", value (byte 2)]) == some (wordsAt "w" ++ [(.write, slotAt "w" 1), resizeAt "w"])
#guard operandTrace ["w"] (selectedBefore "take_back") ==
  some (wordsAt "w" ++ [(.consume, slotAt "w" 1), resizeAt "w"])
#guard operandTrace ["w"] (selectedBefore "clear") ==
  some (wordsAt "w" ++ [(.consume, slotAt "w" 0), (.consume, slotAt "w" 1), resizeAt "w"])
#guard operandTrace ["w"] (inserted 1) == some (wordsAt "w" ++
  [(.read, slotAt "w" 3), (.read, slotAt "w" 0), (.write, slotAt "w" 3),
   (.write, slotAt "w" 0), (.write, slotAt "w" 1), resizeAt "w"])
#guard operandTrace ["w"] (removed 1) == some (wordsAt "w" ++
  [(.read, slotAt "w" 3), (.consume, slotAt "w" 0), (.write, slotAt "w" 3), resizeAt "w"])
#guard operandTrace ["d", "s"] (appended 4) == some (wordsAt "d" ++ wordsAt "s" ++
  [(.consume, slotAt "s" 2), (.consume, slotAt "s" 0), (.write, slotAt "d" 1),
   (.write, slotAt "d" 2), resizeAt "s", resizeAt "d"])
#guard operandTrace ["s", "d"] (split 1) == some (wordsAt "s" ++ wordsAt "d" ++
  [(.consume, slotAt "s" 0), (.consume, slotAt "s" 1), (.write, slotAt "d" 1),
   (.write, slotAt "d" 2), resizeAt "s", resizeAt "d"])
#guard [pushed 0, popped [4, 5]].all fun result =>
  operandTrace ["w"] result == some [(.read, here "w"), (.write, here "w")]
#guard operandTrace ["b"] (grown 3) == some [(.read, here "b"), (.write, here "b")]

private def boundaries (t : History) : List WindowBoundary :=
  t.toList.filterMap fun e => match e.kind with
    | .window b => some b
    | _ => none

-- Notifications for two callers can cross. A notification to the very
-- caller being resumed cannot be treated as an independent update.
private def noticeOrder (same : Bool) : Bool :=
  let caller : ActId := ([], 0)
  let other : ActId := ([1], 0)
  let target := if same then caller else other
  let notify : EvKind := .window {
    caller := ([0], 0), holders := [], operation := some .takeBack
    direct := true, operands := [here "w"], changes := [⟨here "w", 0, 0, 2⟩], receivers := [target] }
  let resume : EvKind := .window {
    caller, holders := [], operation := none
    direct := false, operands := [], changes := [], delivered := true }
  let initial := [(caller, here "old")]
  let left := [notify, resume].foldl Machine.noteMemberWindow initial
  let right := [resume, notify].foldl Machine.noteMemberWindow initial
  right == [(target, here "w")] && left == (if same then [] else right)

#guard noticeOrder false
#guard noticeOrder true

-- Siblings can name a common base more than once. Preserve both
-- distinct bases of the same caller, once each, whichever comes first.
private def repeatedNotices : Bool :=
  let caller : ActId := ([], 0)
  let send := fun (i : Nat) (base : Place) => EvKind.window {
    caller := ([i], 0), holders := [], operation := some .takeBack,
    direct := true, operands := [base], changes := [⟨base, 0, 0, 2⟩], receivers := [caller] }
  let first := send 0 (here "w")
  let second := send 1 (here "d")
  let left := [first, second, first].foldl Machine.noteMemberWindow []
  let right := [second, first, second].foldl Machine.noteMemberWindow []
  [left, right].all fun kept => kept.length == 2 && kept.contains (caller, here "w") &&
    kept.contains (caller, here "d")

#guard repeatedNotices

private def recorded (result : Option (Owned × Machine PC)) (op : WinOp) (names : List String) : Bool :=
  result.any fun (_, m) => match boundaries m.trace with
    | [b] => b.operation == some op && b.operands == names.map here && b.direct &&
        b.caller == ([], 0) && m.trace.all fun e => match e.kind with
          | .window _ => !e.host && !e.shared && !e.ending
          | _ => true
    | _ => false

#guard recorded (appended 4) .append ["d", "s"]
#guard recorded (split 1) .splitOff ["s", "d"]
#guard recorded (selectedBefore "clear") .clear ["w"]
#guard !recorded (appended 4) .splitOff ["d", "s"]
#guard !recorded (split 1) .splitOff ["d", "s"]

-- Removing the operation leaves the same physical accesses. They alone
-- cannot end an empty range whose endpoint is still within the window.
#guard (selectedBefore "clear").any fun (_, m) =>
  let omitted := m.trace.filter fun e => match e.kind with
    | .window _ => false
    | _ => true
  let r := (here "empty").root
  !refValid m.trace r && refValid omitted r && (boundaries omitted).isEmpty

-- The same selected instance can be reached from either kind of call.
-- The caller's first slot stays in bounds when only the second is taken.
private def takeAtSite (indirect : Bool) : Option (Bool × Bool) := do
  let w := here "w"
  let code ← LinkedCode.ofInstances (indirect := fun q => indirect && q == 2) (Inventory.of []) {} 0
      [{ id := "chosen", name := "take_back", types := [slotsTy 2, u8] }] fun ds i _ =>
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 (bytes [1, 2]))) <|
        .write (here "first") (.ref (slotAt "w" 0)) (.finish (.goto (.source 1)))
    | [d], 1 => d.invoke [borrow "w"] (here "result") (.source 2)
    | _, _ => returned (here "result")
  let .ended [(.owned v)] m := run code {} 10 | none
  guard (v == byte 2 && m.store.get? w == own (window 2 0 [byte 1]))
  let [b] := boundaries m.trace | none
  guard (b.operation == some .takeBack && b.operands == [w])
  return (b.direct, refValid m.trace (here "first").root)

#guard takeAtSite false == some (true, false)
#guard takeAtSite true == some (false, true)

/-- At the supplied return the operand is the member's copy when the site
overlaps and the original window otherwise. The next step completes the
member. In order, the starter below it is not an ordinary caller. -/
private def memberTake (overlap : Bool) : Option (Owned × List (AccessKind × Place)) := do
  let w := here "w"
  let initial := window 2 0 [byte 9]
  let localWindow := window 2 0 (bytes [1, 2])
  let env : Env := { overlap := fun _ _ => overlap }
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "take", name := "take_back", types := [slotsTy 2, u8] }] fun ds i act =>
    match ds, i with
    | _, 0 => .write w (.owned initial) <| .finish
        (.overlap [(.source 1, [])] [{ cell := w, family := .mark localWindow }] (.source 3))
    | [d], 1 => .write w (.owned localWindow) <|
        d.invoke [borrow "w"] (Place.binding act "result") (.source 2)
    | _, _ => .finish (.ret [.unit])
  let launched ← stepBy c env (Machine.start c) []
  let strand : StrandId := if overlap then [0] else []
  let entered ← stepBy c env launched strand
  let taken ← stepBy c env entered strand
  let act : ActId := ([0], 0)
  let copy := if overlap then copyPlace act 0 else w
  guard (entered.store.get? copy == own localWindow)
  guard (!overlap || taken.store.get? w == own initial)
  guard (taken.store.get? copy == own (window 2 0 [byte 1]))
  let some (.owned v) := taken.store.get? (Place.binding act "result") | none
  let [b] := boundaries taken.trace | none
  guard (b.operation == some .takeBack && b.caller == act && b.direct &&
    b.operands == [copy] && b.changes == [⟨copy, 1, 0, 2⟩])
  let accesses := (taken.trace.toList.drop entered.trace.size).filterMap fun e => match e.kind with
    | .access a => if a.place.root == copy.root || a.place.root == w.root then some (a.kind, a.place) else none
    | _ => none
  let completed ← stepBy c env taken strand
  let resumed ← completed.strand? strand
  guard (resumed.windows.isEmpty && boundaries completed.trace == [b])
  return (v, accesses)

#guard [false, true].all fun overlap => (memberTake overlap).isSome
#guard [false, true].all fun overlap =>
  let copy := if overlap then copyPlace ([0], 0) 0 else here "w"
  memberTake overlap == some (byte 2, [(.read, copy.below [Layout.len]), (.read, copy.below [Layout.cap]),
    (.read, copy.below [Layout.head]), (.consume, copy.below (Layout.slotPath 1)), (.write, copy.below [Layout.len])])

/-- Empty clear has no slot consumption. Only the boundary can end the
starter's empty range, and a private copy has a different physical root. -/
private def starterClear (overlap copied : Bool) : Option (Bool × Bool) := do
  let w := here "w"
  let v := here "v"
  let empty := window 2 0 []
  let env : Env := { overlap := fun _ _ => overlap }
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "clear", name := "clear", types := [slotsTy 2, u8] }] fun ds i act =>
    match ds, i with
    | _, 0 => .write w (.owned empty) <| .write v (.owned empty) <|
        .write (here "old") (.range w.run []) <| .write (here "other") (.range v.run []) <|
        .finish (.overlap [(.source 1, [])]
          (if copied then [{ cell := w, family := .mark empty }] else []) (.source 3))
    | [d], 1 =>
      let row := d.invoke [borrow "w"] (Place.binding act "result") (.source 2)
      if copied then .write w (.owned empty) row else row
    | _, _ => .finish (.ret [.unit])
  let launched ← stepBy c env (Machine.start c) []
  let strand : StrandId := if overlap then [0] else []
  let entered ← stepBy c env launched strand
  guard (refValid entered.trace (here "old").root)
  let cleared ← stepBy c env entered strand
  let [b] := boundaries cleared.trace | none
  let target := if copied && overlap then copyPlace ([0], 0) 0 else w
  guard (b.direct && b.operation == some .clear && b.operands == [target] &&
    cleared.store.get? target == own empty && cleared.store.get? w == own empty)
  return (refValid cleared.trace (here "old").root, refValid cleared.trace (here "other").root)

#guard starterClear false false == some (false, true)
#guard starterClear true false == some (false, true)
#guard starterClear true true == some (true, true)

/-- The entry's argument reaches the older caller's window. Only the
entry has a frame. Clearing the window ends the entry's empty capture
without leaving a notification for the storage owner. -/
private def entryMemberClear (parallel : Bool) : Option Bool := do
  let w := here "w"
  let initial := window 2 0 []
  let entry : EntryStart := { caller := [("w", initial)], args := [("p", .ref w)] }
  let param := Place.binding entry.act "p"
  let old := Place.binding entry.act "old"
  let env : Env := { overlap := fun _ _ => parallel }
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "clear", name := "clear", types := [slotsTy 2, u8] }] fun ds i act =>
    match ds, i with
    | _, 0 => .write old (.range w.run []) <|
        .finish (.overlap [(.source 1, [])] [] (.source 3))
    | [d], 1 =>
      let arg : Actual PC := ⟨.ref [⟨.binding "p", []⟩], fun k => .read param k⟩
      d.invoke [arg] (Place.binding act "result") (.source 2)
    | _, _ => .finish (.ret [.unit])
  let start := Machine.startAt (Code.entry c) [] entry
  let launched ← stepBy c env start []
  let s : StrandId := if parallel then [0] else []
  let entered ← stepBy c env launched s
  let cleared ← stepBy c env entered s
  let [b] := boundaries cleared.trace | none
  guard (entered.liveWindows s [] == [entry.act] && refValid entered.trace old.root)
  guard (b.direct && b.operation == some .clear && b.operands == [w] && b.receivers.isEmpty)
  return cleared.memberWindows.isEmpty && !refValid cleared.trace old.root &&
    cleared.store.get? w == own initial && cleared.store.get? param == some (.ref w)

#guard entryMemberClear false == some true
#guard entryMemberClear true == some true

/-- A helper takes the only slot. The starter waits through consumption
and sees the final length when the helper returns to the member. -/
private def starterTake (overlap : Bool) : Option (Bool × Bool) := do
  let w := here "w"
  let env : Env := { overlap := fun _ _ => overlap }
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "take", name := "take_back", types := [slotsTy 2, u8] }] fun ds i act =>
    let dest := Place.binding act "result"
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 [byte 9])) <|
        .write (here "old") (.ref (slotAt "w" 0)) <|
        .finish (.overlap [(.source 1, [])] [] (.source 5))
    | _, 1 => .finish (.call (.source 2) [] [dest] (.source 4))
    | [d], 2 => d.invoke [borrow "w"] dest (.source 3)
    | _, 3 => returned dest
    | _, _ => .finish (.ret [.unit])
  let launched ← stepBy c env (Machine.start c) []
  let strand : StrandId := if overlap then [0] else []
  let helper ← stepBy c env launched strand
  let entered ← stepBy c env helper strand
  let cut ← stepBy c env entered strand
  let back ← stepBy c env cut strand
  let [take, delivered] := boundaries back.trace | none
  guard (take.operation == some .takeBack && take.waitingStarter == some ([], 0) &&
    delivered.operation.isNone && delivered.caller == ([0], 0) &&
    back.store.get? w == own (window 2 0 []) &&
    back.store.get? (Place.binding ([0], 0) "result") == own (byte 9))
  return (refValid cut.trace (here "old").root, refValid back.trace (here "old").root)

#guard starterTake false == some (true, false)
#guard starterTake true == some (true, false)

private def need {α : Type} (why : String) : Option α → Except String α
  | some x => .ok x
  | none => .error why

/-- The machine with the cells its waiting starters reduce left out. A cell's
family can hold a function, so `sameKeyB` equates no two joins with cells. -/
private def _root_.Kernel.Machine.withoutCells {P : Type} (m : Machine P) : Machine P :=
  { m with strands := m.strands.map fun x => match x.mode with
    | .joining ids _ next => { x with mode := .joining ids [] next }
    | _ => x }

/-- A starter already owes the outer caller a change to "prior". Inside
the member a helper takes from "w". In order both changes occupy the same
strand until the helper returns. With overlap the member has its own list. -/
private def nestedMember (overlap : Bool) : Except String Bool := do
  let prior := here "prior"
  let w := here "w"
  let env : Env := { overlap := fun _ _ => overlap }
  let c ← need "link" <| LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "take", name := "take_back", types := [slotsTy 2, u8] }] fun ds i act =>
    let dest := Place.binding act "result"
    match ds, i with
    | _, 0 => .write prior (.owned (window 2 0 [byte 9])) <|
        .write w (.owned (window 2 0 [])) <|
        .finish (.call (.source 1) [] [here "done"] (.source 8))
    | [d], 1 => d.invoke [borrow "prior"] dest (.source 2)
    | _, 2 => .finish (.overlap [(.source 3, [])] [{ cell := w, family := .mark (window 2 0 [byte 1]) }] (.source 7))
    | _, 3 => .write w (.owned (window 2 0 (bytes [1, 2]))) <|
        .finish (.call (.source 4) [] [dest] (.source 6))
    | [d], 4 => d.invoke [borrow "w"] dest (.source 5)
    | _, 5 => returned dest
    | _, 8 => returned (here "done")
    | _, _ => .finish (.ret [.unit])
  let wrapper ← need "wrapper" (stepBy c env (Machine.start c) [])
  let taking ← need "taking" (stepBy c env wrapper [])
  let ready ← need "ready" (stepBy c env taking [])
  let starter ← need "starter" (ready.strand? [])
  unless (starter.windows == [(([], 0), [⟨prior, 0, 0, 2⟩])]) do throw "guard 1"
  let launched ← need "launched" (stepBy c env ready [])
  let strand : StrandId := if overlap then [0] else []
  let member : ActId := ([0], 0)
  let target := if overlap then copyPlace member 0 else w
  let inherited := if overlap then [] else starter.windows
  let helper ← need "helper" (stepBy c env launched strand)
  let entered ← need "entered" (stepBy c env helper strand)
  let cut ← need "cut" (stepBy c env entered strand)
  let inside ← need "inside" (cut.strand? strand)
  unless (inside.windows == (member, [⟨target, 1, 0, 2⟩]) :: inherited) do throw "guard 2"
  let back ← need "back" (stepBy c env cut strand)
  let reduced ← need "reduced" (stepBy c env cut.dropTrace strand)
  unless (back.dropTrace.withoutCells.sameKeyB reduced.dropTrace.withoutCells) do throw "guard 3"
  unless (back.trace.toList.drop cut.trace.size == reduced.trace.toList.drop cut.dropTrace.trace.size) do throw "guard 4"
  let resumed ← need "resumed" (back.strand? strand)
  unless (resumed.windows == inherited && back.store.get? (Place.binding member "result") == own (byte 2)) do throw "guard 5"
  let [first, second, delivered] := boundaries back.trace | throw "boundaries"
  unless (first.caller == ([], 1) && first.operands == [prior] && second.caller == ([0], 1) &&
    second.operands == [target] && delivered.caller == member && delivered.operation.isNone &&
    delivered.changes == [⟨target, 1, 0, 2⟩]) do throw "guard 6"
  -- A redirected private copy is never a debt of the outer caller.
  unless (back.memberWindows == if overlap then [] else [(([], 0), w)]) do throw "guard 7"
  let finished ← need "finished" (stepBy c env back strand)
  let outer ← need "outer" (finished.strand? [])
  return outer.windows == starter.windows && boundaries finished.trace == boundaries back.trace

#guard (nestedMember false).toOption == some true
#guard (nestedMember true).toOption == some true

/-- A generic machine control, independent of the source restriction to
self-tail transfers. A helper shortens one window and transfers its result destination
to a supplied take on the other. The receiving activation is unchanged
by the tail transfer. Both final lengths must reach that activation. -/
private def tailTake : Option (Owned × List WindowExtent) := do
  let a := here "a"
  let b := here "b"
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "take", name := "take_back", types := [slotsTy 2, u8] }] fun ds i act =>
    match ds, i with
    | _, 0 => .write a (.owned (window 2 0 [byte 1])) <|
        .write b (.owned (window 2 0 [byte 2])) <|
        .finish (.call (.source 1) [] [here "result"] (.source 3))
    | [d], 1 => d.invoke [borrow "a"] (Place.binding act "first") (.source 2)
    | [d], 2 => withPassed d.modes [.ref b] fun args => .finish (.tail d.entry args [])
    | _, _ => returned (here "result")
  let .ended [(.owned v)] m := run c {} 20 | none
  let caller ← m.strand? []
  guard (caller.windows.isEmpty && m.store.get? a == own (window 2 0 []) &&
    m.store.get? b == own (window 2 0 []))
  let [first, last] := boundaries m.trace | none
  guard (first.operands == [a] && last.operation == some .takeBack &&
    last.operands == [b] && last.caller == ([], 0))
  return (v, last.changes)

#guard tailTake == some (byte 2, [⟨here "b", 0, 0, 2⟩, ⟨here "a", 0, 0, 2⟩])

/-- Check the digest at every event, including intermediate consumptions
and the retained captures of references no longer valid. -/
private def prefixAnswers (trace : History) (roots : List Root) : Bool :=
  let (_, _, ok) := trace.foldl (init := ((#[] : History), ([] : ValidityDigest), true)) (fun (h, d, ok) e =>
    let h := h.push e
    let d := ValidityDigest.step d e
    let agrees := roots.all fun r =>
      let captured := (lastBind h r).bind fun (_, ts, b) =>
        b.base.map fun p => (p, ts, b.selectors)
      d.valid r == refValid h r && d.range r == captured
    (h, d, ok && agrees))
  ok

#guard ["clear", "take_back"].all fun name =>
  (selectedBefore name).any fun (_, m) =>
    prefixAnswers m.trace (["elem", "empty", "prefix", "whole", "other"].map fun x => (here x).root)

/-! ## The same take at two call depths [OP-10]

The wrapper receives the caller's window. Check its local binding before
the wrapper returns, since scope exit would also end that binding. -/

private def replaceLast (wrapped : Bool) (xs : List Nat) : Option Bool := do
  let w := here "w"
  let slot := w.below (Layout.slotPath 0)
  let tys := [slotsTy 2, u8]
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "take", name := "take_back", types := tys },
     { id := "put", name := "place_back", types := tys }] fun ds i a =>
    let atAct := Place.binding a
    let arg : Actual PC := if wrapped then
        ⟨.ref [⟨.binding "p", []⟩], fun k => .read (atAct "p") k⟩
      else borrow "w"
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 (bytes xs))) <|
        .write (here "first") (.ref slot) (.finish (.goto (.source (if wrapped then 1 else 3))))
    | _, 1 => .finish (.call (.source 2) [("p", .ref w)] [here "result"] (.source 6))
    | _, 2 => .write (atAct "local") (.ref slot) (.finish (.goto (.source 3)))
    | [take, _], 3 => take.invoke [arg] (atAct "old") (.source 4)
    | [_, put], 4 => put.invoke [arg, value (byte 7)] (atAct "result") (.source 5)
    | _, 5 => if wrapped then returned (atAct "result")
      else .write (here "fresh") (.ref slot) (returned (atAct "result"))
    | _, _ => returned (here "result")
  let .outOfFuel mid := run c {} (if wrapped then 5 else 3) | none
  let act : ActId := ([], if wrapped then 1 else 0)
  guard (mid.store.get? (Place.binding act "old") == own (byte (xs.getLast?.getD 0)))
  guard (mid.store.get? w == own (window 2 0 (bytes xs.dropLast)))
  let holder := if wrapped then Place.binding act "local" else here "first"
  guard (mid.store.get? holder == some (.ref slot) && !refValid mid.trace holder.root)
  let .ended [(.owned .unit)] m := runFrom c {} 20 mid | none
  guard (m.store.get? w == own (window 2 0 (bytes (xs.dropLast ++ [7]))))
  guard (m.store.get? (here "first") == some (.ref slot))
  guard (wrapped || refValid m.trace (here "fresh").root)
  guard (prefixAnswers m.trace [holder.root, (here "first").root, (here "fresh").root])
  return refValid m.trace (here "first").root

#guard [false, true].all fun wrapped =>
  [[1], [1, 2]].all fun xs => (replaceLast wrapped xs).isSome
#guard replaceLast false [1] == some false && replaceLast false [1, 2] == some false
#guard replaceLast true [1] == some true
#guard replaceLast true [1, 2] == some true

private def cells := L3.actualCells (Inventory.of []) (fun _ => none)

/-- Capture the first page and descend through its first element. Taking
the last element leaves the nested selection occupied. Clearing and filling
again puts a new element at the same address. Neither revives a binding. -/
private def pageAfterRemoval (clearAll : Bool) : Option Bool := do
  let inner := slotsTy 1
  let paged := Ty.prelude "Paged" [inner]
  let w := (here "box").below [0]
  let arg := ref "box" (.ref w)
  let item := fun n => window 1 0 [byte n]
  let capture := fun (tag : String) (rest : Row PC) =>
    withDescriptor ⟨.node "place" [], none, .page (cells.pageSize paged), cells.subscript paged⟩
      { place := w } (.owned (word 0)) fun page =>
        match page with
        | .range _ (first :: _) _ =>
          .write (here (tag ++ "Page")) page <|
          .write (here (tag ++ "Nested")) (.ref (first.below (Layout.slotPath 0))) rest
        | _ => .outside "missing first page"
  let tys := [paged, inner]
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "remove", name := if clearAll then "clear" else "take_back", types := tys },
     { id := "put", name := "place_back", types := tys }] fun ds i _ =>
    match ds, i with
    | _, 0 => .write (here "box") (.owned (rebox (window 2 0 [item 1, item 2]))) <|
        capture "old" (.finish (.goto (.source 1)))
    | [remove, _], 1 => remove.invoke [arg] (here "result") (.source 2)
    | [_, put], 2 => put.invoke [arg, value (item 7)] (here "placed") (.source 3)
    | _, _ => capture "new" (returned (here "placed"))
  let roots := ["oldPage", "oldNested", "newPage", "newNested"].map fun x => (here x).root
  let answers := fun (m : Machine PC) => roots.map (refValid m.trace)
  let .outOfFuel before := run c {} 1 | none
  guard (answers before == [true, true, false, false])
  let .outOfFuel mid := runFrom c {} 2 before | none
  let kept := if clearAll then [] else [item 1]
  guard (mid.store.get? w == own (window 2 0 kept) && answers mid == [false, false, false, false])
  let .ended [(.owned .unit)] m := runFrom c {} 10 mid | none
  guard (m.store.get? w == own (window 2 0 (kept ++ [item 7])))
  return answers m == [false, false, true, true] && prefixAnswers m.trace roots

#guard pageAfterRemoval true == some true
#guard pageAfterRemoval false == some true

/-- A member performs the only removal inside an ordinary wrapper. Its
caller must survive the temporary hole. The empty end range distinguishes
an unrecovered bound from immediate consumption of the occupied slot. -/
private def wrappedMember (parallel nested restore split : Bool) : Option (Bool × Bool × Bool) := do
  let w := here "w"
  let d := here "d"
  let first := here "first"
  let edge := here "edge"
  let env : Env := { overlap := fun _ _ => parallel }
  let ty := slotsTy 2
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "take", name := "take_back", types := [ty, u8] },
     { id := "split", name := "split_off", types := [ty, ty] },
     { id := "put", name := "place_back", types := [ty, u8] }] fun ds i a =>
    let dest := Place.binding a "result"
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 [byte 9])) <|
        .write d (.owned (window 2 0 [])) <|
        .write first (.ref (slotAt "w" 0)) <|
        .write edge (.range (w.run.advance 1) []) <|
        .finish (.call (.source 1) [] [here "result"] (.source 7))
    | _, 1 => .finish (.overlap [(.source (if nested then 2 else 3), [])] [] (.source 5))
    | _, 2 => .finish (.overlap [(.source 3, [])] [] (.source 4))
    | [take, move, _], 3 =>
      if split then move.invoke [borrow "w", value (word 0), borrow "d"] dest (.source 4)
      else take.invoke [borrow "w"] dest (.source 4)
    | [_, _, put], 5 => if restore then put.invoke [borrow "w", value (byte 7)] dest (.source 6)
      else .finish (.ret [.unit])
    | _, 7 => returned (here "result")
    | _, _ => .finish (.ret [.unit])
  let .outOfFuel cut := run c env (if nested then 5 else 4) | none
  let [op] := boundaries cut.trace | none
  guard (op.receivers == [([], 0)] && cut.memberWindows.contains (([], 0), w) &&
    cut.memberWindows.contains (([], 0), d) == split)
  guard (op.operation == some (if split then .splitOff else .takeBack) &&
    cut.store.get? w == own (window 2 0 []) &&
    cut.store.get? d == own (window 2 0 (if split then [byte 9] else [])))
  let .ended [(.owned .unit)] final := runFrom c env 32 cut | none
  let .ended [(.owned .unit)] reduced := runFrom c env 32 cut.dropTrace | none
  guard (final.memberWindows.isEmpty && final.dropTrace.sameKeyB reduced.dropTrace &&
    final.trace.toList.drop cut.trace.size == reduced.trace.toList.drop cut.dropTrace.trace.size &&
    final.store.get? w == own (window 2 0 (if restore then [byte 7] else [])) &&
    prefixAnswers final.trace [first.root, edge.root])
  return (refValid cut.trace first.root && refValid cut.trace edge.root,
    refValid final.trace first.root, refValid final.trace edge.root)

#guard [false, true].all fun parallel => [false, true].all fun nested =>
  wrappedMember parallel nested true false == some (true, true, true)
#guard [false, true].all fun parallel => [false, true].all fun nested =>
  wrappedMember parallel nested false true == some (true, false, false)

-- The inner function returns short. The middle function can restore the
-- slot for its caller but cannot revive its own binding. Stop inside the
-- inner call and resume from both a full trace and the external history.
private def nestedTake (restore : Bool) : Option (Bool × Bool × Bool) := do
  let w := here "w"
  let first := slotAt "w" 0
  let tys := [slotsTy 2, u8]
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "take", name := "take_back", types := tys },
     { id := "put", name := "place_back", types := tys }] fun ds i a =>
    let localAt := Place.binding a
    let arg := fun name => (⟨.ref [⟨.binding name, []⟩], fun k => .read (localAt name) k⟩ : Actual PC)
    let bind := fun (next : Row PC) => Row.write (localAt "first") (.ref first) next
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 [byte 3])) <| bind <|
        .finish (.call (.source 1) [("p", .ref w), ("alias", .ref w)] [here "res"] (.source 7))
    | _, 1 => bind <| .read (localAt "p") fun h =>
        .finish (.call (.source 2) [("p", h)] [localAt "done"] (.source 5))
    | _, 2 => bind (.finish (.goto (.source 3)))
    | [take, _], 3 => take.invoke [arg "p"] (localAt "old") (.source 4)
    | _, 4 => .finish (.ret [.unit])
    | [_, put], 5 => if restore then put.invoke [arg "alias", value (byte 7)] (localAt "put") (.source 6)
      else .finish (.ret [.unit])
    | _, 6 => .finish (.ret [.unit])
    | _, _ => returned (here "res")
  let .outOfFuel cut := run c {} 5 | none
  let root := fun n => Root.binding ([], n) "first"
  guard (cut.store.get? w == own (window 2 0 []) && cut.store.get? (Place.binding ([], 2) "old") == own (byte 3))
  let .outOfFuel back := runFrom c {} 1 cut | none
  let .ended [(.owned .unit)] full := runFrom c {} 20 cut | none
  let .ended [(.owned .unit)] reduced := runFrom c {} 20 cut.dropTrace | none
  let tail := full.trace.toList.drop cut.trace.size
  guard (tail == reduced.trace.toList.drop cut.dropTrace.trace.size)
  guard (full.dropTrace.sameKeyB reduced.dropTrace)
  guard (full.store.roots == reduced.store.roots && full.store.acts == reduced.store.acts)
  guard (full.store.get? w == own (window 2 0 (if restore then [byte 7] else [])))
  guard (tail.foldl ValidityDigest.step (ValidityDigest.ofTrace cut.trace) == ValidityDigest.ofTrace full.trace)
  guard (prefixAnswers full.trace ([0, 1, 2].map root))
  let consumed ← cut.trace.toList.findIdx? fun e => match e.kind with
    | .access a => a.kind == .consume && a.place == first
    | _ => false
  let [take] := boundaries cut.trace | none
  guard (take.operation == some .takeBack && take.direct && take.caller == ([], 2) &&
    take.operands == [w] && take.changes == [⟨w, 0, 0, 2⟩])
  let returns := (boundaries full.trace).filter fun b => b.operation.isNone
  guard (returns.map (·.caller) == [([], 1), ([], 0)])
  guard (returns.map (·.changes) == [[⟨w, 0, 0, 2⟩], [⟨w, if restore then 1 else 0, 0, 2⟩]])
  let during := cut.trace.extract 0 (consumed + 1)
  guard (!refValid during (root 2) && !refValid cut.trace (root 2))
  return (refValid during (root 0) && refValid cut.trace (root 1),
    refValid back.trace (root 1), refValid full.trace (root 0))

#guard (nestedTake true).isSome && (nestedTake false).isSome
#guard nestedTake true == some (true, false, true)
#guard nestedTake false == some (true, false, false)

-- Isolate a slot consumption from both the old whole write and any
-- operation record. Only the element going out of bounds loses its
-- value during the call. The slot itself continues to exist.
private def slotOnly (xs : List Nat) : Option (Bool × Bool × Bool) := do
  let w := here "w"
  let first := w.below (Layout.slotPath 0)
  let old := window 2 0 (bytes xs)
  let short := window 2 0 (bytes xs.dropLast)
  let final := window 2 0 (bytes (xs.dropLast ++ [7]))
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0 [] fun _ i _ =>
    match i with
    | 0 => .write w (.owned old) <| .write (here "first") (.ref first) (.finish (.goto (.source 1)))
    | 1 => .consume (w.below (Layout.slotPath xs.dropLast.length)) fun _ =>
        .write (w.below [Layout.len]) (.owned (word xs.dropLast.length)) (.finish (.goto (.source 2)))
    | _ => .write (w.below (Layout.slotPath xs.dropLast.length)) (.owned (byte 7)) <|
        .write (w.below [Layout.len]) (.owned (word xs.length)) (.finish (.ret [.unit]))
  let .outOfFuel mid := run c {} 2 | none
  let .ended [(.owned .unit)] m := runFrom c {} 3 mid | none
  guard (mid.store.get? w == own short && mid.store.placeExists first && m.store.get? w == own final)
  let fit := fun s => selFitsExcept cells s [] u8 (some (.one first))
  return (fit mid.store, fit m.store, refValid m.trace (here "first").root)

#guard slotOnly [1] == some (false, true, false)
#guard slotOnly [1, 2] == some (true, true, true)

private def splitEmpty : Option (Bool × Bool) := do
  let w := here "w"
  let empty := fun (i : Nat) (x : String) (next : Row PC) =>
    withRun (some (cells.subscript (slotsTy 2))) (.ref w) (.owned (word i)) (.owned (word i))
      fun r => .write (here x) r next
  let (.unit, m) ← exec "split_off" [slotsTy 2, slotsTy 2]
    [("w", window 2 0 (bytes [1, 2])), ("d", window 2 0 [])]
    [borrow "w", value (word 1), borrow "d"] {} [] (empty 0 "lo" ∘ empty 1 "edge" ∘ empty 2 "hi") | none
  guard (m.store.get? w == own (window 2 0 [byte 1]) &&
    m.store.get? (here "d") == own (window 2 0 [byte 2]))
  let names := ["lo", "edge", "hi"]
  guard (prefixAnswers m.trace (names.map fun x => (here x).root))
  guard (refValid m.trace (here "edge").root)
  for (x, i) in names.zipIdx do
    let some (.range b [] []) := m.store.get? (here x) | none
    guard (b.toPlace == w && b.start == some i)
  return (refValid m.trace (here "lo").root, refValid m.trace (here "hi").root)

#guard (splitEmpty.map Prod.fst) == some true
#guard splitEmpty == some (true, false)

/-- Slice [1,2) again at either end and pass the empty capture to an
ordinary callee. It splits the source and then loops without returning.
Only its own holder sees the shorter bound at this cut. -/
private def waitingSlice (offset : Nat) : Option (Bool × Bool) := do
  let w := here "w"
  let d := here "d"
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
      [{ id := "split", name := "split_off", types := [slotsTy 2, slotsTy 2] }] fun ds i act =>
    match ds, i with
    | _, 0 => .write w (.owned (window 2 0 (bytes [1, 2]))) <|
        .write d (.owned (window 2 0 [])) <|
        withRun (some (cells.subscript (slotsTy 2))) (.ref w) (.owned (word 1)) (.owned (word 2)) fun parent =>
          withRun none parent (.owned (word offset)) (.owned (word offset)) fun empty =>
            .write (here "saved") empty <| .read (here "saved") fun copy =>
              .finish (.call (.source 1) [("copy", copy)] [here "done"] (.source 3))
    | [splitter], 1 => splitter.invoke [borrow "w", value (word 1), borrow "d"]
        (Place.binding act "result") (.source 2)
    | _, 2 => .finish (.goto (.source 2))
    | _, _ => returned (here "done")
  let .outOfFuel cut := run c {} 6 | none
  let saved := here "saved"
  let copy := Place.binding ([], 1) "copy"
  let expected := some (Held.range (w.run.advance (1 + offset)) [])
  guard (cut.store.get? saved == expected && cut.store.get? copy == expected)
  guard (cut.store.get? w == own (window 2 0 [byte 1]) && cut.store.get? d == own (window 2 0 [byte 2]))
  let [b] := boundaries cut.trace | none
  guard (b.operation == some .splitOff && b.caller == ([], 1) && b.operands == [w, d])
  guard (prefixAnswers cut.trace [saved.root, copy.root])
  return (refValid cut.trace saved.root, refValid cut.trace copy.root)

#guard waitingSlice 0 == some (true, true)
#guard waitingSlice 1 == some (true, false)
#guard (waitingSlice 2).isNone

private def emptyTransfer (append : Bool) : Option Bool := do
  let src := here "s"
  let dst := here "d"
  let empty := window 2 0 []
  let args := if append then [borrow "d", borrow "s"] else [borrow "s", value (word 0), borrow "d"]
  let result := exec (if append then "append" else "split_off") [slotsTy 2, slotsTy 2]
    [("s", empty), ("d", empty)] args {} [] (Row.write (here "old") (.range src.run []))
  let (.unit, m) ← result | none
  guard (m.store.get? src == own empty && m.store.get? dst == own empty)
  let operands := if append then ["d", "s"] else ["s", "d"]
  guard (recorded result (if append then .append else .splitOff) operands)
  guard (operandTrace ["s", "d"] result ==
    some (operands.flatMap wordsAt ++ [resizeAt "s", resizeAt "d"]))
  return refValid m.trace (here "old").root

#guard emptyTransfer true == some false && emptyTransfer false == some true

private def pagedGrowth := exec "grow_paged" [u8] [("b", rebox (window 2 0 [byte 3]))]
  [borrow "b", value (word 3)]
#guard left pagedGrowth ["b"] == some (.unit, [own (rebox (window 3 0 [byte 3]))])
#guard operandTrace ["b"] pagedGrowth == some [(.read, here "b"), (.write, here "b")]
#guard (exec "paged_page_len" [u8] [] []).any fun (n, m) =>
  n == word (cells.pageSize (Ty.prelude "Paged" [u8])) &&
    m.trace.toList.all fun e => match e.kind with
      | .access a => a.place == here "res"
      | _ => true
private def freed := exec "free_empty" [slotsTy 2] [("w", window 2 0 [])] [moved "w"]
#guard left freed ["w"] == some (.unit, [none])
#guard operandTrace ["w"] freed == some [(.consume, here "w")]

-- Supply the facts at formation and at the successor separately. A split
-- does not set the unconditional removal flag in the ownership view.
local instance : DecidableEq Ty := Ty.decEq

private def keepsAtCall (direct : Bool) (endpoint : Option Nat) : Option Bool := do
  let t := slotsTy 2
  let b : Body Ty := { params := [("w", t, .own)], nodes := [{ succ := [1] }, {}],
                       rowCalls := if direct then [0] else [] }
  let c : Ctx Ty := { tc := cells, body := b, node := 0, pr := fun j q => match q with
    | .ltLen i _ => i == 0
    | .leLen hi _ => hi == 0 || (j == 0 && hi == 2)
    | .le i k => i == k
    | _ => false }
  let w : RPlace Ty := wholeOf "w"
  let (s, errs) := match endpoint with
    | none => formRef c (entryState b) "r" (w.extend [.index t 0])
    | some i => formRange c (entryState b) "r" w (.at i) (.at i)
  guard errs.isEmpty
  let writes := [w.extend [.part t (if endpoint.isSome then .filled else .last)], w.extend [.measure Layout.len]]
  let (out, rs) := callStep c s [.ref w]
    (if !direct && endpoint.isNone then writes ++ [w.extend [.part t .next]] else writes) []
  guard rs.isEmpty
  let h ← out.holders.find? (·.name == "r")
  return h.invalid.isNone

#guard keepsAtCall true none == some false && keepsAtCall false none == some true
#guard keepsAtCall false (some 0) == some true && keepsAtCall false (some 2) == some false

-- WIN-1, OP-10, REF-2. Logical indices 0 and 1 occupy physical slots
-- 2 and 0. A member splits off slot 0. The middle caller sees the
-- shortened ring before it can append the suffix for the outer caller.
private def memberRingSplit (parallel restore : Bool) : Option (List Bool) := do
  let w := here "w"
  let d := here "d"
  let initial := window 3 2 (bytes [4, 5])
  let tys := [ringTy 3, slotsTy 1]
  let bind := fun (a : ActId) (next : Row PC) =>
    Row.write (Place.binding a "first") (.ref (w.below (Layout.slotPath 2))) <|
    .write (Place.binding a "last") (.ref (w.below (Layout.slotPath 0))) next
  let c ← LinkedCode.ofInstances (Inventory.of []) {} 0
    [{ id := "split", name := "split_off", types := tys },
     { id := "append", name := "append", types := tys }] fun ds i a =>
    let dest := Place.binding a "result"
    match ds, i with
    | _, 0 => .write w (.owned initial) <| .write d (.owned (window 1 0 [])) <|
        bind a (.finish (.call (.source 1) [] [dest] (.source 7)))
    | _, 1 => bind a (.finish (.call (.source 2) [] [dest] (.source 5)))
    | _, 2 => .finish (.overlap [(.source 3, [])] [] (.source 4))
    | [splitRow, _], 3 =>
        splitRow.invoke [borrow "w", value (word 1), borrow "d"] dest (.source 4)
    | [_, appendRow], 5 => if restore then
        appendRow.invoke [borrow "w", borrow "d"] (Place.binding a "unit") (.source 6)
      else .finish (.goto (.source 6))
    | _, 6 => returned dest
    | _, 7 => returned dest
    | _, _ => .finish (.ret [.unit])
  let .ended [(.owned .unit)] m := run c { overlap := fun _ _ => parallel } 40 | none
  guard (m.store.get? w == own (if restore then initial else window 3 2 [byte 4]))
  guard (m.store.get? d == own (window 1 0 (if restore then [] else [byte 5])))
  let middle := Place.binding ([], 1)
  let stop ← m.trace.toList.findIdx? fun e => match e.kind with
    | .access a => a.kind == .consume && a.place == middle "result"
    | _ => false
  let beforeExit := m.trace.extract 0 stop
  return [refValid beforeExit (middle "first").root, refValid beforeExit (middle "last").root,
    refValid m.trace (here "first").root, refValid m.trace (here "last").root]

#guard [false, true].all fun parallel =>
  [false, true].all fun restore => (memberRingSplit parallel restore).isSome
#guard memberRingSplit false false == some [true, false, true, false]
#guard memberRingSplit true false == some [true, false, true, false]
#guard memberRingSplit false true == some [true, false, true, true]
#guard memberRingSplit true true == some [true, false, true, true]

end PreludeCallsTesting
