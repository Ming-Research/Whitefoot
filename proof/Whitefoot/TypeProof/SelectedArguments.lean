import Whitefoot.TypeProof.Dependencies

/-! # Selection through generic arguments

A function contributes its home and all the functions in its actuals.
Forwarded parameters introduce no homes. Substitution can only reuse
those of the term and the supplied arguments. -/

namespace Kernel.L3.Selection

open Modules (BoundUnit DeclRef)

def Home (u : BoundUnit) : DeclRef → Prop
  | .prel _ => True
  | .decl n _ => n ∈ u.modules

inductive Covered (u : BoundUnit) : Argument → Prop where
  | typeParam (i) : Covered u (.typeParam i)
  | fnParam (i) : Covered u (.fnParam i)
  | constant (c) : Covered u (.constant c)
  | int (b s) : Covered u (.int b s)
  | float (b) : Covered u (.float b)
  | unit : Covered u .unit
  | nominal (d xs) : (∀ a ∈ xs, Covered u a) → Covered u (.nominal d xs)
  | function (r xs) : Home u r → (∀ a ∈ xs, Covered u a) → Covered u (.function r xs)

def CoveredList (u : BoundUnit) (xs : List Argument) : Prop := ∀ a ∈ xs, Covered u a

variable {u : BoundUnit} {a b : Argument} {xs ys args : List Argument}

theorem Covered.subterm (ha : Covered u a) (h : Subterm a b) : Covered u b := by
  induction h with
  | self => exact ha
  | nominal d xs x a hx _ ih =>
    cases ha with
    | nominal _ _ all => exact ih (all x hx)
  | function r xs x a hx _ ih =>
    cases ha with
    | function _ _ _ all => exact ih (all x hx)
  | left _ _ _ _ _ ih => exact ih (.constant _)
  | right _ _ _ _ _ ih => exact ih (.constant _)

theorem Covered.single (ha : Covered u a) : CoveredList u [a] := by
  intro x hx
  exact (List.mem_singleton.mp hx).symm ▸ ha

theorem CoveredList.append (hx : CoveredList u xs) (hy : CoveredList u ys) :
    CoveredList u (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

theorem forwarded (u : BoundUnit) (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    CoveredList u (forwards sc gi g) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    split
    · exact .typeParam _
    · exact .constant _
  · obtain ⟨⟨i, n⟩, _, he⟩ := List.mem_filterMap.mp ha
    change (if n.startsWith s!"#{gi}." then some (Argument.fnParam i) else none) = some a at he
    split at he
    · cases he; exact .fnParam _
    · contradiction

private theorem substituted_member (h : substituteList args xs = some ys) (hb : b ∈ ys) :
    ∃ x ∈ xs, substitute args x = some b := by
  induction xs generalizing ys with
  | nil => simp [substituteList] at h; subst ys; contradiction
  | cons x xs ih =>
    cases he : substitute args x with
    | none => simp [substituteList, he] at h
    | some y =>
      cases hl : substituteList args xs with
      | none => simp [substituteList, he, hl] at h
      | some zs =>
        simp [substituteList, he, hl] at h
        subst ys
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨x, by simp, he⟩
        · obtain ⟨z, hz, eq⟩ := ih hl hb
          exact ⟨z, List.mem_cons_of_mem _ hz, eq⟩

theorem Covered.substitution (ha : Covered u a) (hs : CoveredList u args)
    (h : substitute args a = some b) : Covered u b := by
  induction ha generalizing b with
  | typeParam i | fnParam i =>
    simp only [substitute, actual] at h
    exact hs _ (List.mem_filter.mp (List.mem_of_getElem? h)).1
  | constant c => simp only [substitute, Option.some.injEq] at h; subst b; exact .constant _
  | int _ _ | float _ | unit =>
    simp only [substitute, Option.some.injEq] at h
    subst b
    constructor
  | nominal d xs _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .nominal _ _ ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := substituted_member he hy
    exact ih x hx eq
  | function r xs hr _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .function _ _ hr ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := substituted_member he hy
    exact ih x hx eq

end Kernel.L3.Selection
