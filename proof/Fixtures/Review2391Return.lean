import Fixtures.CellWriteValues
import Whitefoot.ConcurrencyProof.SerialMemberCalls

namespace Review2391.Ret
open Kernel CellWriteValues Kernel.CellWriteValues

def double : Frame Nat := { returning with act := ([],1), origin := [], dests := [target, target] }
def parent : Frame Nat := { point := 1, act := ([],0), origin := [] }
def active : Strand Nat := { id := [], frames := [double, parent] }
def m : Machine Nat := { store := { initial with acts := [([],1), ([],0)] }, strands := [active] }

inductive Test where | run
instance : Code Test Nat where
  entry := fun _ => 0
  rowAt := fun _ _ _ => .finish (.ret results)

def n := (stepBy Test.run {} m []).getD m
theorem run : stepBy Test.run {} m [] = some n := rfl
#guard (((stepEvents m n).map (·.kind)).filter (· == .access access)).length == 2
#guard n.store.get? target == some (value 2)

def writes (xs : List Owned) := (double.dests.map active.reached).zip (xs.map Held.owned)

theorem actual : ReturnOrder active double results m.store (writes results) n.store ∧
    FrameStep.Edits (Returned active double results) target.root m.store n.store := by
  apply returnPuts (q := target) (f := double) (g := parent) (fs := []) (st := active)
    (events := []) run rfl rfl rfl rfl rfl
  intro a name h
  cases h
  exact List.mem_cons_self

-- Same endpoint and target, but attributing the final value to result zero.
def reversed : List Owned := [.int 64 false 2, .int 64 false 1]
theorem projected_wrongOrder : FrameStep.Edits (Returned active double reversed) target.root m.store n.store :=
  .same (.put (t := m.store) (u := m.store.setRoot target.root (some (value 2)))
    .refl (p := target) (w := some (value 2))
    ⟨0, target, .int 64 false 2, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl

-- In contrast the list of actual puts distinguishes the orders.

example : SerialMemberCalls.Puts initial (writes results) n.store :=
  ⟨after 1, rfl, rfl, after 2, rfl, rfl, rfl⟩

example : ¬ SerialMemberCalls.Puts initial (writes reversed) n.store := by
  rintro ⟨s, _, h, t, _, k, eq⟩
  change some (after 2) = some s at h
  cases h
  change some (after 1) = some t at k
  cases k
  change n.store = after 1 at eq
  have wrong := congrArg (fun z : Store => z.get? target) eq
  exact (by decide : some (value 2) ≠ some (value 1)) wrong

-- Even holding the result list fixed, the same result ordinal can be used twice.
theorem projected_twiceSecond : FrameStep.Edits (Returned active double results) target.root m.store n.store := by
  have snd : Returned active double results target (some (value 2)) :=
    ⟨1, target, .int 64 false 2, rfl, rfl, rfl, rfl⟩
  let u := m.store.setRoot target.root (some (value 2))
  have one : FrameStep.Edits (Returned active double results) target.root m.store u :=
    .put .refl snd rfl rfl
  exact .same (.put (u := u) one snd rfl rfl) rfl

theorem projected_wrongLast : FrameStep.Edits (Returned active double results) target.root m.store (after 1) :=
  .same (.put (t := m.store) (u := m.store.setRoot target.root (some (value 1)))
    .refl (p := target) (w := some (value 1))
    ⟨0, target, .int 64 false 1, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl
-- Each projected counterexample fails for the complete ordered delivery.
theorem wrongOrder : ¬ ReturnOrder active double reversed m.store (writes reversed) n.store := by
  rintro ⟨_, _, s, _, h, t, _, k, eq⟩
  change some (after 2) = some s at h
  cases h
  change some (after 1) = some t at k
  cases k
  exact (by decide : some (value 2) ≠ some (value 1))
    (congrArg (fun z : Store => z.get? target) (show n.store = after 1 from eq))

theorem twiceSecond : ¬ ReturnOrder active double results m.store
    [(target, value 2), (target, value 2)] n.store := by
  intro h
  exact (by decide : [(target, value 2), (target, value 2)] ≠ writes results) h.1

theorem wrongLast : ¬ ReturnOrder active double results m.store (writes results) (after 1) := by
  rintro ⟨_, _, s, _, h, t, _, k, eq⟩
  change some (after 1) = some s at h
  cases h
  change some (after 2) = some t at k
  cases k
  exact (by decide : some (value 1) ≠ some (value 2))
    (congrArg (fun z : Store => z.get? target) (show after 1 = after 2 from eq))
-- Zip alone would silently discard the third result.
example : ¬ ReturnOrder active double (results ++ [.int 64 false 3]) m.store (writes results) n.store :=
  fun h => Bool.noConfusion h.2.1

end Review2391.Ret
