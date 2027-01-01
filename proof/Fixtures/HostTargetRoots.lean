import Whitefoot.DescribeProof.HostFinish
import Fixtures.Calls
import Fixtures.WriteActs

/-!
# The parameter a written host argument starts at (#2385)

A function has two reference parameters, `d` of a record and `x` of a word,
and passes a host function a reference that a join took from a field of `d^`
or from `x`. It was called with `&s` and `&s.right`. `HostTargetsReached` asks
that some path that selects the operand start at the parameter of the
symbolic target. Its earlier form asked it of every path that selects it.

- Where the join is of `d^.right` and `x`, both paths select `s.right`. The
  earlier form fails and the present one holds.
- Where the join is of `d^.left` and `x`, an operand at `s.right` is selected
  by `x` alone. Both forms fail for a symbolic target at `d`. Chapter 9 lists a
  write below the parameter all the same (`listed`), since it compares paths and
  no operand. So the listing does not give the condition: the symbolic target
  has to be the one whose path was taken.

These are the paths and the store alone, with no accepted program around them.
A function that wrote through both parameters in the first case would be
refused at its call.
-/

namespace HostTargetRoots

open Kernel Probe.Calls
open Kernel.DescribeProof.HostCalls (PathReaches)

/-- The paths of the source, each by the parameter it starts at. -/
def left : CodePath := ⟨.refParam "d", [.field "left"]⟩
def right : CodePath := ⟨.refParam "d", [.field "right"]⟩
def word : CodePath := ⟨.refParam "x", []⟩

def resolve (path : CodePath) : Option (Loc FTy) :=
  if path = left then some (.path ⟨.refParam "d", [.field 0]⟩)
  else if path = right then some (.path ⟨.refParam "d", [.field 1]⟩)
  else if path = word then some (.path ⟨.refParam "x", []⟩)
  else none

theorem from_left : resolve left = some (.path ⟨.refParam "d", [.field 0]⟩) := by decide +kernel
theorem from_right : resolve right = some (.path ⟨.refParam "d", [.field 1]⟩) := by decide +kernel
theorem from_word : resolve word = some (.path ⟨.refParam "x", []⟩) := by decide +kernel

/-- The caller's record, and the activation given `&s` and `&s.right`. -/
def s : Place := Place.binding ([], 0) "s"
def act : ActId := ([], 1)
def store : Store where
  roots := [(s.root, .owned (.agg false 0 (Parts.ofList [some (.int 64 false 1), some (.int 64 false 2)]))),
    (.binding act (entryName "d"), .ref s), (.binding act (entryName "x"), .ref (s.below [1]))]

def Reaches (paths : List CodePath) (at_ : Place) (x : String) : Prop :=
  PathReaches callCells (fun _ => 0) store act resolve paths (.ref at_) x

/-- The earlier form: every path that selects the operand starts at `x`. -/
def EveryReaches (paths : List CodePath) (at_ : Place) (x : String) : Prop :=
  ∀ path ∈ paths, ∀ l, resolve path = some l →
    argLocHolds callCells (fun _ => 0) store act l [at_] none = true → l.root = .refParam x

theorem both_select : Reaches [right, word] (s.below [1]) "d" ∧ ¬ EveryReaches [right, word] (s.below [1]) "d" := by
  constructor
  · exact ⟨right, _, _, List.mem_cons_self, from_right, rfl, by decide +kernel, rfl⟩
  · intro every
    have root := every word (List.mem_cons_of_mem _ List.mem_cons_self) _ from_word (by decide +kernel)
    exact absurd root (by decide +kernel)

theorem other_path : ¬ Reaches [left, word] (s.below [1]) "d" ∧ ¬ EveryReaches [left, word] (s.below [1]) "d" := by
  constructor
  · rintro ⟨path, l, ts, mem, leads, held, holds, root⟩
    obtain rfl : [s.below [1]] = ts := Option.some.inj held
    rcases List.mem_cons.mp mem with rfl | mem
    · cases from_left.symm.trans leads
      exact absurd holds (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp mem
      cases from_word.symm.trans leads
      exact absurd root (by decide +kernel)
  · intro every
    have root := every word (List.mem_cons_of_mem _ List.mem_cons_self) _ from_word (by decide +kernel)
    exact absurd root (by decide +kernel)

/-- The target whose path the run took satisfies both forms. -/
theorem taken : Reaches [left, word] (s.below [0]) "d" ∧ EveryReaches [left, word] (s.below [0]) "d" := by
  constructor
  · exact ⟨left, _, _, List.mem_cons_self, from_left, rfl, by decide +kernel, rfl⟩
  · intro path mem l leads holds
    rcases List.mem_cons.mp mem with rfl | mem
    · cases from_left.symm.trans leads
      rfl
    · obtain rfl := List.mem_singleton.mp mem
      cases from_word.symm.trans leads
      exact absurd holds (by decide +kernel)

/-- A call that passes the parameter `p` on and writes `p^.left`, at a node
where chapter 9 has the paths of the second case. The listing takes the state
and the paths, and says nothing of the place an activation passes. -/
theorem listed : CallWritesListed [(SPt.of WriteActs.AtNode.point, some WriteActs.AtNode.caller, WriteActs.AtNode.info)]
    (fun _ => false) (fun _ => some (0, 1)) WriteActs.AtNode.bodies
    (fun _ _ => [⟨.refParam "p", [.field "left"]⟩, word]) := by
  intro p st call mem pt at_ fn j node
  cases List.mem_singleton.mp mem
  cases node
  exact ⟨1, fun _ => rfl, ⟨pt, at_, rfl⟩, ⟨_, _, rfl, rfl⟩, rfl⟩

end HostTargetRoots
