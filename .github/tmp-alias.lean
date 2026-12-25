/-! Temporary (#1917): which forms of an alias an old use accepts. -/
namespace K
theorem kept {α : Type} (l : List α) : l.length = l.length + 0 := rfl
theorem same (a b : Nat) (h : a = b) : b = a := h.symm
theorem same2 (a b : Nat) (h : a = b) : b = a := h.symm
theorem both {a b : Nat} : a = b ↔ b = a := ⟨Eq.symm, Eq.symm⟩
universe u
theorem poly {α : Type u} (l : List α) : l.length = l.length := rfl
def fn (n : Nat) : Nat := n + 1
structure S (n : Nat) : Prop where
  one : n = n
namespace Old
theorem renamed : type_of% @K.kept := @K.kept
theorem renamedB : type_of% @K.both := @K.both
theorem renamedP : type_of% @K.poly := @K.poly
abbrev fnOld := @K.fn
abbrev SOld := @K.S
export K (same)
end Old
end K
namespace K.Use1
open Old
example : 1 = 1 := same 1 1 rfl
example : 1 = 1 := Old.same 1 1 rfl
example : 1 = 1 := K.Old.same 1 1 rfl
example (l : List Nat) : l.length = l.length + 0 := by rw [renamed]
example (l : List Nat) : l.length = l.length := renamedP l
example (h : 1 = 2) : 2 = 1 := renamedB.mp h
example : fnOld 1 = 2 := by unfold fnOld; rfl
example (h : SOld 1) : 1 = 1 := h.one
example : SOld 1 := ⟨rfl⟩
end K.Use1
#print K.Old.renamedP
section
open K.Old (same)
example : 1 = 1 := same 1 1 rfl
end
