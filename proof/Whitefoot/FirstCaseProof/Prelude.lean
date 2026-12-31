module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProbe
public import Whitefoot.Prelude.Supplied
public import Whitefoot.TypeProof.Storage

/-! # Creation and sharing at the first case's two binding statements

The source walk puts the result directly in the binding. An ordinary
call takes three steps to reach the same boundary. Its private argument
and result places disappear on return. Compare the object, its state,
the two caller places and the ordered effects on all three places.
-/

@[expose] public section


namespace Kernel.FirstCasePrelude
open Prelude

def cell := binderName "cell" [0]
def aliasName := binderName "handle" [1, 0, 0]
def obj : ObjId := ([], 0)
def state : Place := ⟨.state obj, []⟩
def zero := Owned.int 64 false 0

def calls : Option (LinkedCode Nat) :=
  let instances := ["shared_new", "shared_share"].map fun name =>
    ({ id := name, name, types := [Ty.u64] } : Application)
  LinkedCode.ofInstances (Inventory.of []) firstCaseEnv.inputs 0 instances fun defs i a =>
    match defs, i with
    | [d, _], 0 =>
      d.invoke [⟨.byValue false none [] "", fun k => k (.owned zero)⟩]
        (Place.binding a cell) (.source 1)
    | [_, d], 1 =>
      d.invoke [⟨.ref [⟨.binding cell, []⟩], fun k => k (.ref (Place.binding a cell))⟩]
        (Place.binding a aliasName) (.source 2)
    | _, _ => .outside "past the two bindings"

def effects {P : Type} (m : Machine P) : List EvKind :=
  m.trace.toList.map (·.kind) |>.filter fun e =>
    match e with
    | .create .. | .share .. => true
    | .access a => [state, Place.binding ([], 0) cell, Place.binding ([], 0) aliasName].contains a.place
    | _ => false

def atBinding (shared : Bool) : Bool := Id.run do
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

/-- The direct rows at main [0] and [1,0,0] agree with the instantiated
entries after the corresponding returns, before the start consumes the alias. -/
def BindingsAgree : Prop := atBinding false = true ∧ atBinding true = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bindings_agree : BindingsAgree := by
  unfold BindingsAgree
  decide +kernel

end Kernel.FirstCasePrelude
