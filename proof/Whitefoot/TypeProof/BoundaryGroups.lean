import Whitefoot.TypeProof.BoundaryConsts
import Whitefoot.TypeProof.ArgumentHeads

/-! # The group introductions of an interface declaration and its definition (#1607)

`InterfaceGroupsQuiet` asks the group part of `constQuestions` of an interface
declaration to be empty where the definition's is. MOD-15 compares the two
generic lists position by position, so the introduction at one position of the
declaration names the interface the definition's does, and FN-3 checks each
binder's spelling against that one interface. This file reads that comparison
off `normalize`, the checks off `groupFaults`, and the one resolution off
`resolvePath`. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target Sig Path)

/-! ## The generic lists MOD-15 compares -/

theorem normalize_generic {res : Path → String} {s : Sig} {i : Nat} {g : Generic}
    (h : s.generics[i]? = some g) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  exact ⟨_, rfl, rfl⟩

/-- A group introduction normalizes to the identity of its interface's path
and one token for each binder. -/
theorem normalize_interface {res : Path → String} {s : Sig} {i : Nat} {g : Generic} {q : Path}
    (h : s.generics[i]? = some g) (bound : g.bound = none) (ty : g.ty = [])
    (group : g.group = some q) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind ∧
      N.bounds.head? = some (Modules.NTok.ident (res q)) := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  refine ⟨_, rfl, rfl, ?_⟩
  simp [Modules.Generic.ntoks, bound, ty, group, Modules.ntok, Modules.ntok0, Modules.TyW.toks]

/-- Two signatures with one normal form have, at each position of the first
generic list, a generic of the second with the same normal form. -/
theorem generics_align {res₁ res₂ : Path → String} {s₁ s₂ : Sig}
    (h : Modules.normalize res₁ s₁ = Modules.normalize res₂ s₂) {i : Nat} {g₁ : Generic}
    (h₁ : s₁.generics[i]? = some g₁) :
    ∃ g₂ N₁ N₂, s₂.generics[i]? = some g₂ ∧ (Modules.normalize res₁ s₁).generics[i]? = some N₁ ∧
      (Modules.normalize res₂ s₂).generics[i]? = some N₂ ∧ N₁ = N₂ := by
  obtain ⟨N₁, hN₁, _⟩ := normalize_generic (res := res₁) h₁
  have len : s₁.generics.length = s₂.generics.length := by
    have := congrArg (fun x => x.generics.length) h
    simpa [Modules.normalize] using this
  have lt : i < s₂.generics.length := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp h₁).1
  obtain ⟨g₂, h₂⟩ : ∃ g₂, s₂.generics[i]? = some g₂ := ⟨s₂.generics[i], List.getElem?_eq_getElem lt⟩
  obtain ⟨N₂, hN₂, _⟩ := normalize_generic (res := res₂) h₂
  refine ⟨g₂, N₁, N₂, h₂, hN₁, hN₂, ?_⟩
  have same : (Modules.normalize res₁ s₁).generics[i]? = (Modules.normalize res₂ s₂).generics[i]? := by
    rw [h]
  rw [hN₁, hN₂] at same
  exact Option.some.inj same

end L3
end Kernel
