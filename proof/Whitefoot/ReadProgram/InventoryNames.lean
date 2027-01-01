module

public import Whitefoot.TypeProof.BoundaryGroups
public import Whitefoot.TypeProof.Names
public import Whitefoot.ReadProgram.Callables
public import Whitefoot.ReadProgram.Aggregates
public import Whitefoot.ReadProgram.ParallelLaws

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
    have localOk := L3.local_faults_nil (clean _ (List.mem_eraseDups.mp inside))
      (List.mem_filter.mp declared).1
    dsimp only at found
    split at found <;> cases found
    exact elaboratedNames (List.append_eq_nil_iff.mp localOk).1 _

def resultLocal (d : DeclView) (x : Modules.Param) : Modules.LocalName :=
  { name := x.name, domain := some .value, sort := .result, pos := .header, site := d.site }

private theorem results_sublist (d : DeclView) : (d.header.results.map (resultLocal d)).Sublist d.localDecls := by
  unfold Modules.DeclView.localDecls
  dsimp only
  exact ((List.sublist_append_right _ _).trans
    (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)

theorem result_names {pr : Modules.Params} {l3 : L3Params} {ds : List DeclView} {d : DeclView}
    (clean : recordLocalFaults pr l3 ds d = []) :
    (d.header.results.map (·.name)).Nodup := by
  have pw : (localsOf d).Pairwise fun a b =>
      ¬ (a.name == b.name && a.scope == b.scope && competes a.cls b.cls false) = true := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    have cond := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2
      (j,(localsOf d)[j]) (L3.indexed_iff.mpr (List.getElem?_eq_getElem hj))
    have none := L3.redeclared_none (show localCondition pr l3 d.stmts ds (localsOf d) j (localsOf d)[j] = none
      from cond)
    have mem : (localsOf d)[i] ∈ (localsOf d).take j :=
      List.mem_iff_getElem?.mpr ⟨i,by rw [List.getElem?_take_of_lt lt]; exact List.getElem?_eq_getElem hi⟩
    exact List.find?_eq_none.mp none _ mem
  have pair := List.pairwise_map.mp (List.pairwise_map.mp
    (pw.sublist ((results_sublist d).map Modules.LocalName.decl)))
  apply List.pairwise_map.mpr
  refine pair.imp ?_
  intro x y h eq
  apply h
  change (x.name == y.name && true && true) = true
  rw [eq]; simp

theorem callableResults {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {f : Modules.FileId}
    {d : DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    (read : callableAt b i m f d bodied tree = some c) :
    c.results.map Prod.fst = d.header.results.map (·.name) := by
  unfold callableAt at read
  split at read
  · cases read
    dsimp only
    rw [List.map_map]
    rfl
  · contradiction

/-- Packing can omit a non-owned result, but cannot reorder the names
or introduce another occurrence of a name. -/
private theorem packedNames (xs : List (String × MT)) :
    ((xs.filterMap fun (name, t) => (MT.ownedTy? t).map fun ty =>
      ({name, ty} : Field)).map Field.name).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    cases h : MT.ownedTy? t with
    | none =>
      simp only [List.filterMap_cons, h, Option.map_none, List.map_cons]
      exact .cons _ ih
    | some u =>
      simp only [List.filterMap_cons, h, Option.map_some, List.map_cons]
      exact .cons_cons _ ih

section
variable {g : Given} {p : SourceProgram}
    (clean : ∀ m ∈ (ReadRecords.readProgram p).unitModules,
      type6Inventory g.modules g.types (ReadRecords.readProgram p) m = [])
    (headers : ∀ i ∈ (partsOf g p).instances, ∀ m f d,
      declarationOf (ReadRecords.readProgram p) i.fn = some (m,f,d) →
      recordLocalFaults g.modules g.types
        ((Modules.inventory (ReadRecords.readProgram p) m).map (·.2)) d = [])
include clean headers

theorem inventoryNames
    {id : DeclId} {d : Decl} (found : (builtOf g p).inv.find? id = some d) :
    DeclNames d := by
  obtain ⟨entry, selected, rfl⟩ := Option.map_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some selected
  rcases List.mem_append.mp mem with source | packed
  · exact programDeclarationNames clean source
  · obtain ⟨c, hc, shape⟩ := List.mem_filterMap.mp packed
    unfold builtOf assembledOf at hc
    obtain ⟨i, inside, read⟩ := List.mem_filterMap.mp hc
    obtain ⟨⟨m,f,decl⟩, get, made⟩ := Option.bind_eq_some_iff.mp read
    have names := result_names (headers i inside m f decl get)
    rw [← callableResults made] at names
    split at shape <;> cases shape
    exact ⟨List.nodup_nil, names.sublist (packedNames _), fun _ h => nomatch h⟩

/-- The same two TYPE-6 checks cover ordinary declarations and packed results.
This direction does not use the projection from Lawful. -/
theorem checkedNames
    (prm : RowParams) :
    Laws.DistinctNames (chapterInput (builtOf g p) (outerOf (builtOf g p)) prm) := by
  exact ⟨fun _ _ h => (inventoryNames clean headers h).1,
    fun _ _ h => (inventoryNames clean headers h).2⟩

theorem checkedStateLaws
    (prm : RowParams) :
    let b := builtOf g p
    let I := chapterInput b (outerOf b) prm
    I.StructsPlain → StateLaws I.chapterSetting := by
  intro b I plain
  have names := checkedNames clean headers prm
  exact ChapterInput.stateLaws (programLawful g p prm plain names.variantNames names.fieldNames)

end

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.programDeclarationNames
#print axioms Kernel.ReadProgram.inventoryNames
#print axioms Kernel.ReadProgram.checkedStateLaws
