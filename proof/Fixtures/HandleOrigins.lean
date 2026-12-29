import Fixtures.EntryStartTesting
import Fixtures.HandlePremises

/-! # What the start and the ordered rows say about handles

These are machine inputs and rows. The frozen type fails SHARE-1, and
the row that makes a handle is deliberately outside the construct table.
-/

namespace Probe.HandleOrigins

open Kernel OwnFixture.EntryArguments OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

def shared := Ty.prelude "Shared" [.u64]

def inside : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk actual .u64⟩
def outside : StartObject := ⟨.frozen, 1, .handle ([], 0), releaseWalk actual shared⟩

/-- The caller keeps the only handle of the frozen object. The entry
mentions neither object in its signature. -/
def retained : EntryStart :=
  { caller := [("k", .handle ([], 1))], objects := [inside, outside] }

theorem retained_formed : StartFormed actual (some {}) retained where
  formed := formed_of_check (by decide +kernel)
  kept := by
    intro b eq
    cases eq
    intro x t h mem
    cases mem
  typed := by
    refine ⟨fun _ => Ty.prelude "Frozen" [shared], fun i => if i = 0 then Ty.u64 else shared,
      ⟨?_, ?_, ?_, ?_⟩, trivial⟩
    · intro i obj get
      match i with
      | 0 => cases get; exact ⟨by decide +kernel, rfl⟩
      | 1 => cases get; exact ⟨by decide +kernel, rfl⟩
      | _ + 2 => cases get
    · intro x v mem
      simp only [retained, List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro b eq x t mem
      cases eq
      cases mem
    · intro b eq x t mem
      cases eq
      cases mem

def received : Started Script :=
  ⟨⟨[[fun _ => .finish (.ret [])]]⟩, retained, retained_formed.formed⟩

example : Receives (T := Ty) [] retained.args := ⟨rfl, rfl⟩

theorem frozen_holds_shared (env : Env) (m : Machine Pt) : ¬ CreationsListHandles received env m := by
  intro h
  have bad : (Machine.start received).holdsShared (.owned outside.value) = false :=
    (show (outside.walk outside.value).Perm outside.value.handles ∧
      (Machine.start received).holdsShared (.owned outside.value) = false from h.start 1 outside rfl).2
  exact Bool.false_ne_true bad.symm

/-- A member runs after the launch. The second script writes a new handle.
Both programs take the very same launch with no arguments or cells. -/
def launch (makeHandle : Bool) : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
   fun _ => .finish (.ret [])],
  [fun a => .write (v a "x") (.owned (if makeHandle then .handle ([], 0) else .unit)) (.finish (.goto (1, 1))),
   fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]]⟩

def memberRow (makeHandle : Bool) : Option Bool := do
  let c := launch makeHandle
  let env : Env := { overlap := fun _ _ => true }
  let m ← stepAt c env (Machine.start c) (.strand [])
  guard (m.members.any fun k => k.2.taken)
  let _ ← stepAt c env m (.strand [0])
  return handlesNotMadeAt c env m

#guard memberRow false == some true
#guard memberRow true == some false

/-- Count occurrences, including a handle below a field. A reference to
the original binding contributes nothing. -/
private def nested : Held := .owned (.agg false 0 (Parts.ofList [some (.handle ([], 0))]))

private def handoff (a b : Held) : Control Pt :=
  .overlap [((1, 0), [("r", .ref (v ([], 0) "x")), ("a", a)]), ((2, 0), [("b", b)])] [] (0, 1)

#guard (handoff nested (.owned (.handle ([], 0)))).carriedHandles == [([], 0), ([], 0)]
#guard (handoff (.ref (v ([], 0) "a")) (.ref (v ([], 0) "b"))).carriedHandles == []
#guard (Control.tail (0, 0) [("a", nested)] [] : Control Pt).carriedHandles == [([], 0)]

/-- A row with one handle before and after cannot also hand out a copy. -/
#guard !(([([], 0)] ++ (handoff nested (.owned .unit)).carriedHandles).count ([], 0) ≤ 1)

end Probe.HandleOrigins
