module

public import Whitefoot.TypeProof.BoundaryGroups
public import Whitefoot.TypeProof.Names

/-! # The names checked within each declaration [TYPE-6] -/

@[expose] public section

namespace Kernel.ReadProgram

open Modules (DeclView FieldView)

def DeclNames (d : Decl) : Prop :=
  (d.variants.map Variant.name).Nodup ∧
  (d.fields.map Field.name).Nodup ∧
  ∀ v ∈ d.variants, (v.fields.map Field.name).Nodup

private theorem earlier {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (lt : i < j) : xs[i] ∈ xs.take j :=
  List.mem_iff_getElem?.mpr ⟨i, by
    rw [List.getElem?_take_of_lt lt]
    exact List.getElem?_eq_getElem hi⟩

/-- A payload competes only with fields of the same variant. -/
theorem elaboratedNames {l3 : L3Params} {d : DeclView}
    (clean : ownerConditions l3 d = []) (sc : NameScope) :
    DeclNames (elaborate sc d) := by
  unfold ownerConditions at clean
  dsimp only at clean
  obtain ⟨fields, variants⟩ := List.append_eq_nil_iff.mp clean
  have unique : d.variants.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have fault := List.filterMap_eq_nil_iff.mp variants (j, d.variants[j])
      (L3.indexed_iff.mpr (List.getElem?_eq_getElem hj))
    have mem : d.variants[j] ∈ d.variants.take j := eq ▸ earlier hi lt
    simp [mem] at fault
  have group : ∀ fs ∈ (d.fields.filter (!·.payload)) ::
      (d.variants.map fun v => d.fields.filter (·.variant == some v)),
      (fs.map FieldView.name).Nodup := by
    intro fs inGroup
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have fault := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp fields fs inGroup)
      (j, fs[j]) (L3.indexed_iff.mpr (List.getElem?_eq_getElem hj))
    have dup : (fs.take j).any (·.name == fs[j].name) = true :=
      List.any_eq_true.mpr ⟨fs[i], earlier hi lt, beq_iff_eq.mpr eq⟩
    cases h : cond1 l3 .field fs[j].name "field" fs[j].site <;> simp [h, dup] at fault
  unfold DeclNames elaborate
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    change (d.variants.map id).Nodup
    rw [List.map_id]
    exact unique
  · rw [List.map_map]
    exact group _ (List.mem_cons_self)
  · intro v hv
    obtain ⟨label, hl, rfl⟩ := List.mem_map.mp hv
    dsimp only
    rw [List.map_map]
    exact group _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨label, hl, rfl⟩))

theorem programDeclarationNames {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (clean : ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [])
    {entry : DeclId × Decl} (mem : entry ∈ (Inventory.ofProgram pr l3 p).decls) :
    DeclNames entry.2 := by
  rcases List.mem_append.mp mem with fixed | written
  · have all : ∀ e ∈ Prelude.decls ++ Host.decls, DeclNames e.2 := by
      unfold DeclNames
      decide +kernel
    exact all entry fixed
  · obtain ⟨⟨m,f,d⟩, md, found⟩ := List.mem_filterMap.mp written
    obtain ⟨home, inside, md⟩ := List.mem_flatMap.mp md
    obtain ⟨⟨file,decl⟩, declared, eq⟩ := List.mem_map.mp md
    cases eq
    have localOk := L3.local_faults_nil (clean home (List.mem_eraseDups.mp inside))
      (List.mem_filter.mp declared).1
    dsimp only at found
    split at found <;> cases found
    exact elaboratedNames (List.append_eq_nil_iff.mp localOk).1 _

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.programDeclarationNames
