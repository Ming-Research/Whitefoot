import Whitefoot.Prelude.Supplied
import Whitefoot.TypeProof.Storage

/-! # Supplied PRE-1 calls, from the caller through the machine's return -/

namespace SuppliedProbe
open Kernel
open Kernel.Prelude

abbrev PC := CallPoint Nat
private def cells := L3.actualCells (Inventory.of []) fun _ => none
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
    Nat → ActId → Row PC) (env : Env := {}) : Option (LinkedCode Nat) := do
  let defs ← names.zipIdx.mapM fun ((name, ts), i) => do
    let fn ← instanceOf name ts
    supply cells env.inputs fn (.enter i) (.resume i)
  return { start := 0, source := caller defs, definitions := defs }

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
  let .ended h m := run c {} 40 | return false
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
  let .ended (.owned (.handle o)) m := run c {} 10 | return false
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

/-- The caller passes an ordered range. The declaration requires one
entry binding per reference, in addition to the parameter itself. -/
private def throughRange : Option Bool := do
  let keys : KeySet := { keys := [[65, 66]] }
  let out := here "buffer"
  let sel := Held.range out [out.below [1], out.below [0], out.below [2]]
  let c ← link [("key_set_read_key", [])] fun defs i a =>
    match defs, i with
    | _, 0 => .write (here "keys") (.owned keys.owned)
        (.write out (.owned (.agg false 0 (Parts.ofList (List.replicate 3 (some (byte 7))))))
          (.finish (.goto (.source 1))))
    | [rd], 1 => rd.invoke [borrow a "keys", value (word 0), ref "buffer" sel]
        (here "length") (.source 2)
    | _, _ => returned (here "length")
  let frame ← stepBy c {} (Machine.start c) []
  let entered ← stepBy c {} frame []
  let arg := fun n => entered.store.get? (Place.binding ([], 1) n)
  let .ended result m := runFrom c {} 6 entered | none
  return arg "out" == some sel && arg (entryName "out") == some sel &&
    arg (entryName "keys") == some (.ref (here "keys")) &&
    result == .owned (word 2) && m.store.acts == [([], 0)] &&
    [0, 1, 2].map (fun j => m.store.get? (out.below [j])) ==
      [66, 65, 7].map (fun j => some (.owned (byte j)))

#guard throughRange == some true

end SuppliedProbe
