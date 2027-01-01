import Whitefoot.Prelude.Supplied
import Whitefoot.ReadyArrivals
import Whitefoot.Interface.Relations
import Whitefoot.TypeProof.Storage
import Whitefoot.WalkRealizes

/-! # Supplied PRE-1 calls, from the caller through the machine's return -/

namespace SuppliedProbe
open Kernel
open Kernel.Prelude

abbrev PC := CallPoint Nat
private def sharedByte := Ty.prelude "Shared" [Ty.u8]
private def mapTy := Ty.prelude "ConcurrentHashMap" [sharedByte]
private def dbTy := Ty.named (.program bundleModule "Databases") [] [] []
private def inv := Inventory.of [("Databases", {
  fields := [{ name := "dbs", ty := Ty.prelude "Array" [mapTy] [.lit 2] }] })]
private def here := Place.binding ([], 0)
private def first : ObjId := ([], 0)
private def u8 : Ty := .int 8 false
private def byte (n : Nat) := Owned.int 8 false (Int.ofNat n)
private def word (n : Nat) := Owned.int 64 false (Int.ofNat n)
private def absent := Owned.agg false 0 .nil
private def present (v : Owned) := Owned.agg false 1 (.full v .nil)

private def value (v : Owned) : Actual PC :=
  ⟨.byValue false none [] "", fun k => k (.owned v)⟩

private def moved (a : ActId) (name : String) : Actual PC :=
  ⟨.byValue true (some ⟨.binding name, []⟩) [] "", fun k => .consume (Place.binding a name) k⟩

private def ref (name : String) (h : Held) : Actual PC :=
  ⟨.ref [⟨.binding name, []⟩], fun k => k h⟩

private def borrow (a : ActId) (name : String) : Actual PC :=
  ref name (.ref (Place.binding a name))

private def returned (p : Place) : Row PC :=
  .consume p fun h =>
    match h with
    | .owned v => .finish (.ret [v])
    | _ => .outside "reference escaped"

private def link (names : List (String × List Ty)) (caller : List (Definition PC) →
    Nat → ActId → Row PC) (env : Env := {}) (consts : List CArg := []) : Option (LinkedCode Nat) :=
  let instances := names.zipIdx.map fun ((name, types), i) =>
    ({ id := s!"{name}#{i}", name, types, consts } : Prelude.Application)
  LinkedCode.ofInstances inv env.inputs 0 instances caller

/-- Exercise every declared name, with a concrete argument at each
generic position, including the type absent from paged_page_len's row. -/
private def links (f : Prelude.Function) : Bool :=
  let ring := Ty.prelude "Ring" [u8] [.lit 2]
  let ts := (f.header.generics.filter (·.kind != "const")).map fun g =>
    if g.name == "W" || g.name == "X" then ring else u8
  let ns := (f.header.generics.filter (·.kind == "const")).map fun _ => CArg.lit 2
  (link [(f.name, ts)] (fun _ _ _ => .finish (.ret [])) {} ns).isSome

#guard (Prelude.functions.filter (fun f => !links f)).map (·.name) == []

private def viaWindow (fill : Bool) : Option Bool := do
  let t := Ty.prelude "Slots" [u8]
  let box := Ty.prelude "Box" [t]
  let c ← link [("box_slots_new", [u8]), ("place_back", [t, u8]), ("take_back", [t, u8]),
      ("free_empty", [box])] fun defs i a =>
    let p := Place.binding a
    let w : Actual PC := ⟨.ref [⟨.binding "box", [.field "inner"]⟩],
      fun k => k (.ref ((p "box").below [0]))⟩
    match defs, i with
    | [mk, _, _, _], 0 => mk.invoke [value (word 2)] (p "box") (.source (if fill then 1 else 2))
    | [_, put, _, _], 1 => put.invoke [w, value (byte 17)] (p "added") (.source 2)
    | [_, _, take, _], 2 => take.invoke [w] (p "got") (.source 3)
    | [_, _, _, free], 3 => free.invoke [moved a "box"] (p "done") (.source 4)
    | _, _ => returned (p "got")
  let .ended [result] m := run c {} 24 | none
  return result == .owned (byte 17) && m.store.acts == [([], 0)] &&
    !m.store.holds (here "box") && m.store.get? (here "done") == some (.owned .unit)

#guard viaWindow true == some true
#guard (viaWindow false).isNone

private def fixedRoundTrip : Option Bool := do
  let c ← link [("array_filled", [u8]), ("slots_from_array", [u8]), ("slots_into_array", [u8])]
      (fun defs i a =>
        let p := Place.binding a
        match defs, i with
        | [mk, _, _], 0 => mk.invoke [value (byte 9)] (p "a") (.source 1)
        | [_, slots, _], 1 => slots.invoke [moved a "a"] (p "s") (.source 2)
        | [_, _, arr], 2 => arr.invoke [moved a "s"] (p "b") (.source 3)
        | _, _ => returned (p "b")) {} [.lit 3]
  let .ended [(.owned w)] m := run c {} 12 | none
  let v ← (WindowLayout.machine false).view w
  return v.elems == List.replicate 3 (byte 9) && v.cap == 3 &&
    !m.store.holds (here "a") && !m.store.holds (here "s")

#guard fixedRoundTrip == some true

private def clearHandles : Option Bool := do
  let slots := Ty.prelude "Slots" [sharedByte] [.lit 1]
  let c ← link [("shared_new", [u8]), ("place_back", [slots, sharedByte]),
      ("clear", [slots, sharedByte])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _], 0 =>
      let v := Owned.agg false 0 (.full (word 0) (.full (word 1) (.full (word 0)
        (.full (.agg false 0 (.vacant .nil)) .nil))))
      .write (p "w") (.owned v) (mk.invoke [value (byte 8)] (p "h") (.source 1))
    | [_, put, _], 1 => put.invoke [borrow a "w", moved a "h"] (p "a") (.source 2)
    | [_, _, clear], 2 => clear.invoke [borrow a "w"] (p "done") (.source 3)
    | _, _ => returned (p "done")
  let .ended _ m := run c {} 20 | none
  let some (.owned v) := m.store.get? (here "w") | none
  let w ← (WindowLayout.machine false).view v
  let obj ← m.obj? first
  return w.len == 0 && w.cap == 1 && obj.ended == 1 && !obj.live

#guard clearHandles == some true

/-- The state is itself None. A test for a sentinel in place of the
receiver's presence would lose it. The first close is non-last. -/
private def closes (spawn : Bool) := link
    [("shared_new", [Ty.option u8]), ("shared_share", [Ty.option u8]),
     ("shared_close", [Ty.option u8])] fun defs i a =>
  let p := Place.binding a
  match defs, i with
  | [mk, _, _], 0 => mk.invoke [value absent] (p "cell") (.source 1)
  | [_, dup, _], 1 => dup.invoke [borrow a "cell"] (p "extra") (.source 2)
  | [_, _, close], 2 => close.invoke [moved a "extra"] (p "early") (.source 3)
  | [_, _, close], 3 => close.invoke [moved a "cell"] (p "late") (.source 4) spawn
  | _, 4 => .finish (if spawn then .joinOne (p "late") (.source 5) else .goto (.source 5))
  | _, _ => returned (p "late")

private def checkClose (spawn : Bool) : Bool := Id.run do
  let some c := closes spawn | return false
  let .ended [h] m := run c {} 40 | return false
  let some obj := m.obj? first | return false
  return h == .owned (present absent) && m.store.get? (here "early") == some (.owned absent) &&
    !obj.live && obj.handles == 0 && obj.ended == 2 && m.shared == 2 &&
    m.store.acts == [([], 0)] && m.trace.toList.countP (·.kind == .endOfLife first true) == 1

#guard checkClose false
#guard checkClose true

/-- Run the child to completion before the parent even enters the join.
The child's frame goes away and the result is installed only at the join. -/
private def joinTiming : Option Bool := do
  let c ← closes true
  let step := fun (m : Machine PC) s => stepBy c {} m s
  let parent ← (List.replicate 10 ([] : StrandId)).foldlM step (Machine.start c)
  let child ← (List.replicate 3 ([0] : StrandId)).foldlM step parent
  let st ← child.strand? [0]
  let waiting ← step child []
  let joined ← step waiting []
  return st.completed && st.result == some (.owned (present absent)) &&
    (child.store.get? (here "late")).isNone && (waiting.store.get? (here "late")).isNone &&
    joined.store.get? (here "late") == some (.owned (present absent)) &&
    joined.store.acts == [([], 0)]

#guard joinTiming == some true

/-- A caller that returns the new object must first resume, then move its
own result. The frozen projection reaches the immutable object root. -/
private def returnedObject : Bool := Id.run do
  let some c := link [("frozen_new", [u8])] (fun defs i a =>
    let dest := Place.binding a "tmp"
    match defs, i with
    | [mk], 0 => mk.invoke [value (byte 1)] dest (.source 1)
    | _, _ => returned dest) | return false
  let .ended [(.owned (.handle o))] m := run c {} 10 | return false
  return o == first && m.store.acts == [([], 0)] && !m.store.holds (here "tmp") &&
    m.store.get? ⟨.frozen o, []⟩ == some (.owned (byte 1))

#guard returnedObject

/-- Both orders of decision-cell-run-winners.wf. A read, two equal
claims and a competing claim through the alias, then another read. -/
private def decision (written : Bool) : Bool := Id.run do
  let win := if written then "claim_written" else "claim_killed"
  let lose := if written then "claim_killed" else "claim_written"
  let some c := link [("decision_cell_new", []), ("decision_cell_share", []),
      ("decision_cell_read", []), (win, []), (lose, []), ("release", [Ty.prelude "DecisionCell" []])]
      (fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _, _, _, _], 0 => mk.invoke [] (p "cell") (.source 1)
    | [_, dup, _, _, _, _], 1 => dup.invoke [borrow a "cell"] (p "alias") (.source 2)
    | [_, _, rd, _, _, _], 2 => rd.invoke [borrow a "cell"] (p "before") (.source 3)
    | [_, _, _, claim, _, _], 3 => claim.invoke [borrow a "cell"] (p "winner") (.source 4)
    | [_, _, _, claim, _, _], 4 => claim.invoke [borrow a "cell"] (p "again") (.source 5)
    | [_, _, _, _, other, _], 5 => other.invoke [borrow a "alias"] (p "late") (.source 6)
    | [_, _, rd, _, _, _], 6 => rd.invoke [borrow a "alias"] (p "after") (.source 7)
    | [_, _, _, _, _, drop], 7 => drop.invoke [moved a "alias"] (p "a") (.source 8)
    | [_, _, _, _, _, drop], 8 => drop.invoke [moved a "cell"] (p "b") (.source 9)
    | _, _ => .finish (.ret [.unit])) | return false
  let .ended _ m := run c {} 50 | return false
  let some obj := m.obj? first | return false
  let verdict := Owned.agg false (if written then 1 else 2) .nil
  return m.shared == 5 && obj.claims == 3 && obj.ended == 2 && !obj.live &&
    m.store.get? (here "before") == some (.owned (.agg false 0 .nil)) &&
    ["winner", "again", "late", "after"].all fun n => m.store.get? (here n) == some (.owned verdict)

#guard decision true
#guard decision false

/-- The machine in which strand `s`, stepping alone, is about to execute the
row at `p`. -/
private def upTo (c : LinkedCode Nat) (s : StrandId) (p : PC) : Nat → Machine PC → Option (Machine PC)
  | 0, _ => none
  | n + 1, m =>
    if ((readyOf m).lookup s).any (·.point == p) then some m else (stepBy c {} m s).bind (upTo c s p n)

/-- The walk must record the same object as the taken library step, even
though the definition's entry has no source node. -/
private def cellCreation : Option Bool := do
  let c ← link [("decision_cell_new", [])] fun defs i a =>
    match defs, i with
    | [mk], 0 => mk.invoke [] (Place.binding a "cell") (.source 1)
    | _, _ => .finish (.ret [.unit])
  let m ← upTo c [] (.enter 0) 4 (Machine.start c)
  let st ← m.strand? []
  let after ← stepBy c {} m []
  let obj ← after.obj? first
  let .word := obj.kind | none
  let .some (.owned (.agg false 0 .nil)) := after.store.root? (.word first) | none
  let t := Ty.prelude "DecisionState" []
  let points : NodeMap PC Ty :=
    { node := fun | .source i => some (0, i) | _ => none
      supplied := fun | .enter 0 => some ⟨1, 0, true, some ("decision_cell_new", t)⟩ | _ => none }
  return strandCreation c [] points m st == some (first, t) &&
    (points.creationType [] (.enter 0) .shared).isNone &&
    (points.creationType [] (.resume 0) .word).isNone

#guard cellCreation.isSome
#guard cellCreation == some true

/-- A decision cell declaration cannot supply a shared state, even
when its content type matches. -/
private def forgedShared : NodeMap PC Ty :=
  { node := fun _ => none
    supplied := fun | .enter 0 => some ⟨1, 0, true, some ("decision_cell_new", Ty.prelude "DecisionState" [])⟩
                    | _ => none }

#guard (forgedShared.creationType [] (.enter 0) .shared).isNone

/-- What the row a strand executes next returns in this machine. -/
private def returns (c : LinkedCode Nat) (m : Machine PC) (s : StrandId) : Option (List Owned) := do
  let f ← (readyOf m).lookup s
  let st ← m.strand? s
  match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | .ok _ _ (.ret rs) => some rs
  | _ => none

/-- The one row of `decision_cell_read` reads the word and returns it. While the
caller's strand is about to execute it, a started context claims the word. So
the row returns `Open` in the machine at which the strand came to it and
`Written` in the one at which it was executed, and the caller gets the second.
`FrameReturns` therefore names the last machine at which the frame is about to
execute its row. -/
private def returnedWord : Option (List Owned × List Owned × Option Held) := do
  let c ← link [("decision_cell_new", []), ("decision_cell_share", []), ("decision_cell_read", []),
      ("claim_written", [])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _, _], 0 => mk.invoke [] (p "cell") (.source 1)
    | [_, dup, _, _], 1 => dup.invoke [borrow a "cell"] (p "alias") (.source 2)
    | _, 2 => .consume (p "alias") fun h =>
        .finish (.start (.source 10) [("alias", h)] (some (p "late")) (.source 3) none)
    | [_, _, rd, _], 3 => rd.invoke [borrow a "cell"] (p "seen") (.source 4)
    | [_, _, _, claim], 10 => claim.invoke [borrow a "alias"] (p "won") (.source 11)
    | _, _ => .outside "the run stops here"
  let came ← upTo c [] (.enter 2) 20 (Machine.start c)
  let claimed ← upTo c [0] (.source 11) 20 came
  let back ← stepBy c {} claimed []
  return (← returns c came [], ← returns c claimed [], back.store.get? (here "seen"))

#guard returnedWord ==
  some ([.agg false 0 .nil], [.agg false 1 .nil], some (.owned (.agg false 1 .nil)))

/-- The caller passes an ordered range. The declaration requires one
entry binding per reference, in addition to the parameter itself. -/
private def throughRange : Option Bool := do
  let keys : KeySet := { keys := [[65, 66]] }
  let out := here "buffer"
  let slot := fun i => out.below (Layout.slotPath i)
  let sel := Held.range out.run [slot 1, slot 0, slot 2]
  let c ← link [("key_set_read_key", [])] fun defs i a =>
    match defs, i with
    | _, 0 => .write (here "keys") (.owned keys.owned)
        (.write out (.owned (.fullArray (List.replicate 3 (byte 7))))
          (.finish (.goto (.source 1))))
    | [rd], 1 => rd.invoke [borrow a "keys", value (word 0), ref "buffer" sel]
        (here "length") (.source 2)
    | _, _ => returned (here "length")
  let frame ← stepBy c {} (Machine.start c) []
  let entered ← stepBy c {} frame []
  let arg := fun n => entered.store.get? (Place.binding ([], 1) n)
  let .ended [result] m := runFrom c {} 6 entered | none
  return arg "out" == some sel && arg (entryName "out") == some sel &&
    arg (entryName "keys") == some (.ref (here "keys")) &&
    result == .owned (word 2) && m.store.acts == [([], 0)] &&
    [0, 1, 2].map (fun j => m.store.get? (slot j)) ==
      [66, 65, 7].map (fun j => some (.owned (byte j)))

#guard throughRange == some true

/-- The case `share-pos-map-clear-ends-held-handles`, including the
array field of the shared state. In
both calls the original handle is closed while the cleared map is still
live. The control without clear relies on ordinary destruction instead. -/
private def clearResult (nested destroy : Bool) : Option Nat := do
  let server : ObjId := ([], 1)
  let place : Place := if nested then ⟨.state server, [0, Layout.slots, 1]⟩ else here "local"
  let path : CodePath := if nested then ⟨.state "s", [.field "dbs", .index "1"]⟩ else ⟨.binding "local", []⟩
  let arg : Actual PC := ⟨.ref [path], fun k => k (.ref place)⟩
  let amount : Nat := if nested then 4 else 3
  let c ← link [("shared_new", [u8]), ("shared_share", [u8]), ("map_new", [sharedByte]),
      ("shared_new", [dbTy]), ("map_clear", [sharedByte]), ("map_count", [sharedByte]),
      ("shared_close", [u8]), ("release", [mapTy]), ("release", [Ty.prelude "Shared" [dbTy]])]
      fun defs i a =>
    let p := Place.binding a
    let goto : Nat → Row PC := fun n => .finish (.goto (.source n))
    match defs, i with
    | [mk, _, _, _, _, _, _, _, _], 0 => mk.invoke [value (byte amount)] (p "cell") (.source 1)
    | [_, dup, _, _, _, _, _, _, _], 1 => dup.invoke [borrow a "cell"] (p "extra") (.source 2)
    | [_, _, mk, _, _, _, _, _, _], 2 =>
      mk.invoke [value (word 1)] (p "local") (.source (if nested then 3 else 5))
    | [_, _, _, mk, _, _, _, _, _], 3 => .consume (p "local") fun h =>
      match h with
      | .owned m =>
        let array := Owned.fullArray [.emptyMap 1, m]
        mk.invoke [value (.agg false 0 (.full array .nil))] (p "server") (.source 4)
      | _ => .outside "expected a map"
    | _, 4 => .read (p "server") fun h =>
      if h == .owned (.handle server) then .finish (.atomicBegin server {} (.source 5))
      else .outside "wrong server handle"
    | _, 5 => .consume (p "extra") fun h =>
      match h with
      | .owned v => .write (place.entry [97]) (.owned (present v)) (goto 6)
      | _ => .outside "expected an owned handle"
    | [_, _, _, _, clear, _, _, drop, _], 6 =>
      if destroy then drop.invoke [moved a "local"] (p "done") (.source 9)
      else clear.invoke [arg] (p "done") (.source 7)
    | [_, _, _, _, _, count, _, _, _], 7 => count.invoke [arg] (p "left") (.source 8)
    | _, 8 => if nested then .finish (.atomicEnd (.source 9)) else goto 9
    | [_, _, _, _, _, _, close, _, _], 9 =>
      close.invoke [moved a "cell"] (p "closed") (.source (if destroy then 11 else 10))
    | [_, _, _, _, _, _, _, localDrop, serverDrop], 10 =>
      if nested then serverDrop.invoke [moved a "server"] (p "released") (.source 11)
      else localDrop.invoke [moved a "local"] (p "released") (.source 11)
    | _, _ => returned (p "closed")
  let .ended [(.owned (.agg false 1 (.full (.int 8 false result) .nil)))] m := run c {} 64 | none
  let obj ← m.obj? first
  guard (!obj.live && obj.ended == 2 && m.store.acts == [([], 0)])
  guard (destroy || m.store.get? (here "left") == some (.owned (word 0)))
  guard (m.objects.all fun pair => !pair.2.live)
  return result.toNat

#guard clearResult false false == some 3
#guard clearResult true false == some 4
#guard ((do return (← clearResult false false) + (← clearResult true false)) : Option Nat) == some 7
#guard clearResult false true == some 3

/-- The input at each count is consumed once. The set keeps its
allocation report and receives the key through the real caller binding. -/
private def scanProgram (reported : Nat) : Option Bool := do
  let inputValue := fun (_ : StrandId) (i : Nat) =>
    Held.owned (if i == 0 then word 8 else if i == 1 then .int 65 false (2^64) else word reported)
  let maps : MapInputs := { cost := fun _ fresh =>
    if fresh.isEmpty then {} else { required := [3], moves := [.acquire 3] } }
  let env : Env := { inputs := { inputValue, maps } }
  let c ← link [("key_set_new", []), ("map_scan", [u8]), ("key_set_bytes", []),
      ("release", [keySetTy]), ("release", [Ty.prelude "ConcurrentHashMap" [u8]])]
      (fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _, _, _], 0 => .write (p "m") (.owned (.emptyMap 0))
        (.write ((p "m").entry [8]) (.owned (present (byte 4)))
          (mk.invoke [value (word 0)] (p "s") (.source 1)))
    | [_, scan, _, _, _], 1 =>
      scan.invoke [borrow a "m", value (word 0), value (word 1), borrow a "s"] (p "cursor") (.source 2)
    | [_, _, bytes, _, _], 2 => .read (p "s") fun h =>
      if h == .owned (KeySet.owned { keys := [[8]], bytes := 11 }) then
        bytes.invoke [borrow a "s"] (p "bytes") (.source 3)
      else .outside "wrong scan contents"
    | [_, _, _, drop, _], 3 => drop.invoke [moved a "s"] (p "dropped") (.source 4)
    | [_, _, _, _, drop], 4 => drop.invoke [moved a "m"] (p "closed") (.source 5)
    | _, _ => returned (p "bytes")) env
  let .ended [result] m := run c env 40 | none
  return result == .owned (word 11) && m.store.get? (here "cursor") == some (.owned (word 0)) &&
    (m.counts []).inputs == 3 && m.store.acts == [([], 0)]

#guard scanProgram 11 == some true
#guard (scanProgram 10).isNone

/-- Both scans start at zero on the same untouched empty map. Each
reads its own input, including the mathematical endpoint past u64. -/
private def emptyScans (firstExtent secondExtent : Nat) : Option (Owned × Owned) := do
  let env : Env := { inputs := { inputValue := fun _ i =>
    match i with
    | 0 => .owned (word 0)
    | 1 => .owned (.int 65 false (Int.ofNat firstExtent))
    | 2 => .owned (.int 65 false (Int.ofNat secondExtent))
    | _ => .owned .unit } }
  let c ← link [("key_set_new", []), ("map_scan", [u8]), ("release", [keySetTy]),
      ("release", [Ty.prelude "ConcurrentHashMap" [u8]])] (fun defs i a =>
    let p := Place.binding a
    let args := [borrow a "table", value (word 0), value (word 1), borrow a "keys"]
    match defs, i with
    | [mk, _, _, _], 0 => .write (p "table") (.owned (.emptyMap 0))
        (mk.invoke [value (word 1)] (p "keys") (.source 1))
    | [_, scan, _, _], 1 => scan.invoke args (p "left") (.source 2)
    | [_, scan, _, _], 2 => scan.invoke args (p "right") (.source 3)
    | [_, _, drop, _], 3 => drop.invoke [moved a "keys"] (p "done") (.source 4)
    | [_, _, _, drop], 4 => drop.invoke [moved a "table"] (p "closed") (.source 5)
    | _, _ => returned (p "right")) env
  let .ended [.owned right] m := run c env 40 | none
  guard ((m.counts []).inputs == 3 && m.store.acts == [([], 0)])
  let some (.owned left) := m.store.get? (here "left") | none
  return (left, right)

#guard emptyScans 1 (2^64) == some (word 1, word 0)
#guard emptyScans (2^64) 1 == some (word 0, word 1)
#guard (emptyScans 0 1).isNone
#guard (emptyScans 1 (2^64 + 1)).isNone

/-- Suspend the parent on the report continuation while its child
enters and returns from the very same supplied instance. Both consume
input zero of their own origin. The parent's next step retires its frame. -/
private def interleavedReports (record : Bool) : Option Bool := do
  let env : Env := { inputs := { inputValue := fun o _ => .owned (word (if o.isEmpty then 17 else 31)) } }
  let c ← link [("key_set_new", [])] (fun defs i a =>
    match defs, i with
    | _, 0 => .finish (.start (.source 1) [] none (.source 1) none)
    | [mk], 1 => mk.invoke [value (word 1)] (Place.binding a "keys") (.source 2)
    | _, _ => .outside "end of prefix") env
  let advance := fun (m : Machine PC) s => stepBy c env m s
  let paused ← (List.replicate 3 ([] : StrandId)).foldlM advance (Machine.start c record)
  let f ← (readyOf paused).lookup []
  guard (f.point == .resume 0 && (stepAt c env paused (.host [])).isNone)
  let child ← advance paused [0]
  let both ← advance child [0]
  let g ← (readyOf both).lookup [0]
  guard (g.point == f.point && g.act != f.act)
  let done ← advance both [0]
  guard ([paused, child, both, done].all fun m =>
    ((readyOf m).lookup []).any (fun h => h.act == f.act && h.point == f.point) &&
    m.store.get? (resultPlace f.act) == some (.owned (word 17)))
  let back ← advance done []
  return back.store.get? (here "keys") == some (.owned (KeySet.owned { capacity := 1, bytes := 17 })) &&
    back.store.get? (Place.binding ([0], 0) "keys") == some (.owned (KeySet.owned { capacity := 1, bytes := 31 })) &&
    !back.store.acts.contains f.act && !back.store.acts.contains g.act &&
    (back.counts []).inputs == 1 && (back.counts [0]).inputs == 1 && (record || back.trace.isEmpty)

#guard interleavedReports true == some true
#guard interleavedReports false == some true

/-- Both strands are ready at the same window entry. Returning from
one invocation changes only its own window and retires only its frame. -/
private def interleavedWindows (record childFirst : Bool) : Option Bool := do
  let slots := Ty.prelude "Slots" [u8] [.lit 1]
  let vacant ← emptyWindow slots 1
  let c ← link [("place_back", [slots, u8])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | _, 0 => .finish (.start (.source 1) [] none (.source 1) none)
    | [put], 1 => .write (p "w") (.owned vacant)
        (put.invoke [borrow a "w", value (byte (if a.1.isEmpty then 7 else 8))] (p "done") (.source 2))
    | _, _ => .outside "end of prefix"
  let advance := fun (m : Machine PC) s => stepBy c {} m s
  let both ← [[], [], [0]].foldlM advance (Machine.start c record)
  let x : StrandId := if childFirst then [0] else []
  let y : StrandId := if childFirst then [] else [0]
  let f ← (readyOf both).lookup x
  let g ← (readyOf both).lookup y
  guard (f.act != g.act && f.point == .enter 0 && g.point == f.point)
  let window := fun (id : StrandId) => Place.binding (id, 0) "w"
  let item := fun (id : StrandId) => Held.owned (byte (if id.isEmpty then 7 else 8))
  let kept := fun (m : Machine PC) =>
    m.store.get? (Place.binding g.act "window") == some (.ref (window y)) &&
    m.store.get? (Place.binding g.act (entryName "window")) == some (.ref (window y)) &&
    m.store.get? (Place.binding g.act "value") == some (item y) &&
    m.store.get? (window y) == some (.owned vacant)
  let middle ← advance both x
  guard (kept both && kept middle && !middle.store.acts.contains f.act &&
    ((readyOf middle).lookup y).any fun h => h.act == g.act && h.point == g.point)
  let last ← advance middle y
  let written := fun (m : Machine PC) (id : StrandId) =>
    m.store.get? ((window id).below (Layout.slotPath 0)) == some (item id)
  return written middle x && written last x && written last y &&
    !last.store.acts.contains g.act && (record || last.trace.isEmpty)

#guard interleavedWindows true true == some true
#guard interleavedWindows true false == some true
#guard interleavedWindows false true == some true

/-- A read-only share and a share of it keep the same identity. Test
the handle retained from begin through the point, before completion. -/
private def readers : Option Bool := do
  let readTy := Ty.prelude "SharedRead" [u8]
  let c ← link [("shared_new", [u8]), ("shared_read", [u8]), ("shared_read_share", [u8]),
      ("release", [readTy]), ("shared_close", [u8])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _, _, _], 0 => mk.invoke [value (byte 6)] (p "cell") (.source 1)
    | [_, share, _, _, _], 1 => share.invoke [borrow a "cell"] (p "r") (.source 2)
    | [_, _, dup, _, _], 2 => dup.invoke [borrow a "r"] (p "rr") (.source 3)
    | _, 3 => .read (p "rr") fun h =>
      if h == .owned (.handle first) then
        .finish (.atomicBegin first { readOnly := true } (.source 4))
      else .outside "different identity"
    | _, 4 => .read ⟨.state first, []⟩ fun h =>
      if h == .owned (byte 6) then .finish (.atomicEnd (.source 5)) else .outside "wrong state"
    | [_, _, _, drop, _], 5 => drop.invoke [moved a "rr"] (p "a") (.source 6)
    | [_, _, _, drop, _], 6 => drop.invoke [moved a "r"] (p "b") (.source 7)
    | [_, _, _, _, close], 7 => close.invoke [moved a "cell"] (p "result") (.source 8)
    | _, _ => returned (p "result")
  let active ← (List.range 11).foldlM (fun m _ => stepBy c {} m []) (Machine.start c)
  let st ← active.strand? []
  let obj ← active.obj? first
  let bad : Row PC := .write ⟨.state first, []⟩ (.owned (byte 7)) (.finish (.goto (.source 4)))
  let .stuck _ := execRow st.reach bad active.store [] | none
  let .ended [result] m := runFrom c {} 32 active | none
  let ended ← m.obj? first
  return obj.handles == 4 && st.readOnly && st.holding == [first] &&
    !ended.live && ended.ended == 4 && result == .owned (present (byte 6))

#guard readers == some true

/-- Frozen aliases both project at the frozen root. Only the second
release can end its lifetime, and the value cannot be written there. -/
private def frozenAliases : Option Bool := do
  let c ← link [("frozen_new", [u8]), ("frozen_share", [u8]),
      ("release", [Ty.prelude "Frozen" [u8]])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | [mk, _, _], 0 => mk.invoke [value (byte 9)] (p "f") (.source 1)
    | [_, dup, _], 1 => dup.invoke [borrow a "f"] (p "alias") (.source 2)
    | [_, _, drop], 2 => drop.invoke [moved a "f"] (p "one") (.source 3)
    | _, 3 => .read (p "alias") fun h => frozenInner h fun root =>
      .read root fun got => .write (p "got") got (.finish (.goto (.source 4)))
    | [_, _, drop], 4 => drop.invoke [moved a "alias"] (p "two") (.source 5)
    | _, _ => returned (p "got")
  let .ended [result] m := run c {} 32 | none
  let obj ← m.obj? first
  let w : Access := { place := ⟨.frozen first, []⟩, kind := .write }
  return !w.admitted [] && result == .owned (byte 9) && !obj.live && obj.ended == 2 &&
    m.trace.toList.countP (·.kind == .endOfLife first false) == 1

#guard frozenAliases == some true

/-- The two selections coincide. A call inserting an existing key
through a reference parameter writes exactly one of the selecting sets. -/
private def insertionThroughCall : Option Bool := do
  let keys := KeySet.owned { keys := [[97]], bytes := 3 }
  let c ← link [("key_set_insert", [])] fun defs i a =>
    let p := Place.binding a
    match defs, i with
    | _, 0 =>
      .write (p "map") (.owned (.emptyMap 0)) <|
      .write (p "ks") (.owned keys) <|
      .write (p "ks2") (.owned keys) <|
      .write (p "byte") (.owned (.fullArray [byte 97])) <|
      .write (p "alias") (.ref (p "ks")) <|
      .mapEntries (.ref (p "map")) (.ref (p "ks")) fun x =>
      .mapEntries (.ref (p "map")) (.ref (p "ks2")) fun y =>
      .write (p "x") x (.write (p "y") y (.finish (.goto (.source 1))))
    | [insert], 1 =>
      let target : Actual PC := ⟨.ref [⟨.binding "ks", []⟩], fun k => .read (p "alias") k⟩
      let key := ref "byte" (.range (p "byte").run [(p "byte").below (Layout.slotPath 0)])
      insert.invoke [target, key] (p "idx") (.source 2)
    | _, _ => returned (p "idx")
  let started ← stepBy c {} (Machine.start c) []
  guard (refValid started.trace (here "x").root && refValid started.trace (here "y").root)
  let .ended [result] m := runFrom c {} 10 started | none
  return result == .owned (word 0) && m.store.get? (here "ks") == some (.owned keys) &&
    !refValid m.trace (here "x").root && refValid m.trace (here "y").root

#guard insertionThroughCall == some true

end SuppliedProbe
