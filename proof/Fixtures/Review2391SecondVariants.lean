import Fixtures.Review2391Return
import Fixtures.Review2391Copy

namespace Review2391
open Kernel CellWriteValues Kernel.CellWriteValues Kernel.CellDelivery Kernel.Varied

namespace Ret
def three := {double with dests := [target, other, target]}
def vals : List Owned := [.int 64 false 1, .int 64 false 1, .int 64 false 2]
def puts3 := [(target, value 1), (other, value 1), (target, value 2)]
def middle := (after 1).setRoot other.root (some (value 1))
def lastStore := middle.setRoot target.root (some (value 2))

example : ReturnOrder active three vals m.store puts3 lastStore :=
  ⟨rfl, rfl, after 1, rfl, rfl, middle, rfl, rfl, lastStore, rfl, rfl, rfl⟩

-- The middle and last puts suffice to obtain the exact same store.
example : SerialMemberCalls.Puts initial puts3.tail lastStore :=
  ⟨initial.setRoot other.root (some (value 1)), rfl, rfl, lastStore, rfl, rfl, rfl⟩

example : ¬ ReturnOrder active three vals m.store puts3.tail lastStore :=
  fun h => (by decide : puts3.tail ≠ puts3) h.1

example (xs : List (Place × Held)) (s : Store) :
    ¬ ReturnOrder active three results m.store xs s :=
  fun h => Bool.noConfusion h.2.1

example : ReturnOrder active {three with dests := []} vals m.store [] initial :=
  ⟨rfl, rfl, rfl⟩
end Ret

def rhs (E : Row Held) : Row Nat := accRow false ev target E (displace id target temp (.goto 0))
def inspectR : Row Nat → Option Held
  | .read _ k => match k (.owned (b 1)) with
    | .read _ l => match l (.owned (b 0)) with
      | .read _ j => match j (.owned (b 0)) with
        | .write _ _ (.write _ v _) => some v
        | _ => none
      | _ => none
    | _ => none
  | _ => none

example (a : Assignment) : ¬ a.Matches {} (rhs readOther) (.goto 0) false ev
    alt target target temp := by
  rintro ⟨_, _, _, _, _, _, _, eq⟩
  exact (by decide : some (Held.owned (b 1)) ≠ some (.owned (b 2))) (congrArg inspectR eq)

-- No restriction on the operation or its injectivity.
example {P : Type} {a : Assignment} {r : StrandReach} {start : Row P} {ctl : Control P}
    {left eval E old q tmp s t es u d op T mid saved events i w mid' evs' d'}
    (h : a.Matches r start ctl left eval E old q tmp)
    (delivery : Delivery r s t es left eval E old q tmp u d op T mid saved events)
    (edit : At r start s t es ctl i q w)
    (actual : execRow r a.operand s [] = .ok mid' evs' (.goto (.owned d'))) :
    d = d' ∧ mid = mid' ∧ events = evs' :=
  operandUnique (delivery.atEdit h edit).2.2.2 actual

namespace Copy
def three : Row Nat := .write target (value 7) steps
def recs : List RowEvent := [.access a none, .access a none, .access a none]
def n3 : Machine SourcePt := {m with trace := #[event, event, event]}

example : execRow actor.reach three m.store [] = .ok n3.store recs (.goto 0) := rfl
theorem middleAt : At actor.reach three m.store n3.store recs (.goto 0) 1 q (some byte) := by
  have start : RowAdvance actor.reach three m.store a [.access a none] steps m.store :=
    .write rfl rfl rfl
  exact ⟨steps, m.store, [.access a none], a, [.access a none], markTail, bad, .step .entry start,
    rfl, .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩
example : SourceCopyValues.LegalAt marked z n3.store := ok
example : ¬ (∀ i w, At actor.reach three m.store n3.store recs (.goto 0) i q w →
    ∃ e b v, (stepEvents m n3)[i]? = some e ∧ e.kind = .access b ∧ b.place = q ∧
      b.writes = true ∧ w = some (.owned v) ∧ sourceDomain marked v) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, eq, typed⟩ := h _ _ middleAt
  cases eq
  change Varied.CellTy.Values (.int 64 false) (.int 8 false 7) at typed
  cases typed
end Copy
end Review2391

