import Whitefoot.FirstCaseProbe
import Whitefoot.Prelude.Supplied
import Whitefoot.TypeProof.Storage

/-! # Creation and sharing at the first case's two binding statements

The source walk puts the result directly in the binding. An ordinary
call takes three steps to reach the same boundary. Its private argument
and result places disappear on return. Compare the object, its state,
the two caller places and the ordered effects on all three places.
-/

namespace Kernel.FirstCasePrelude
open Prelude

private def cell := binderName "cell" [0]
private def aliasName := binderName "handle" [1, 0, 0]
private def obj : ObjId := ([], 0)
private def state : Place := ⟨.state obj, []⟩
private def zero := Owned.int 64 false 0

private def calls : Option (LinkedCode Nat) := do
  let mk ← instanceOf "shared_new" [Ty.u64]
  let dup ← instanceOf "shared_share" [Ty.u64]
  let tc := L3.actualCells (Inventory.of []) fun _ => none
  LinkedCode.ofInstances tc firstCaseEnv.inputs 0 [(mk.name, mk), (dup.name, dup)] fun defs i a =>
    match defs, i with
    | [d, _], 0 =>
      d.invoke [⟨.byValue false none [] "", fun k => k (.owned zero)⟩]
        (Place.binding a cell) (.source 1)
    | [_, d], 1 =>
      d.invoke [⟨.ref [⟨.binding cell, []⟩], fun k => k (.ref (Place.binding a cell))⟩]
        (Place.binding a aliasName) (.source 2)
    | _, _ => .outside "past the two bindings"

private def effects {P : Type} (m : Machine P) : List EvKind :=
  m.trace.toList.map (·.kind) |>.filter fun e =>
    match e with
    | .create .. | .share .. => true
    | .access a => [state, Place.binding ([], 0) cell, Place.binding ([], 0) aliasName].contains a.place
    | _ => false

private def atBinding (shared : Bool) : Bool := Id.run do
  let some c := calls | return false
  let direct := firstCaseAfter (if shared then 4 else 1) (Machine.start firstCaseCode)
  let steps := List.replicate (if shared then 6 else 3) ([] : StrandId)
  let some called := steps.foldlM (stepBy c firstCaseEnv) (Machine.start c) | return false
  let p := Place.binding ([], 0) cell
  let q := Place.binding ([], 0) aliasName
  let handle := some (Held.owned (.handle obj))
  let created := [EvKind.create obj, .access { kind := .write, place := state },
    .access { kind := .write, place := p }]
  let copied := [EvKind.access { kind := .read, place := p }, .share obj,
    .access { kind := .write, place := q }]
  return direct.objects == called.objects &&
    called.objects == [(obj, { kind := .shared, handles := if shared then 2 else 1 })] &&
    called.store.acts == [([], 0)] &&
    [state, p, q].all (fun t => direct.store.get? t == called.store.get? t) &&
    called.store.get? state == some (.owned zero) && called.store.get? p == handle &&
    called.store.get? q == (if shared then handle else none) &&
    effects direct == effects called && effects called == (if shared then created ++ copied else created)

set_option maxHeartbeats 4000000 in
/-- The direct rows at main [0] and [1,0,0] agree with the instantiated
entries after the corresponding returns, before the start consumes the alias. -/
theorem bindings_agree : atBinding false = true ∧ atBinding true = true := by
  decide +kernel

end Kernel.FirstCasePrelude
