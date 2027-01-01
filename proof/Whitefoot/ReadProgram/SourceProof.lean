module

public import Whitefoot.ReadProgram.InstancesProof
public import Whitefoot.ReadProgram.Source
public import Whitefoot.ReadRecords.InstanceNamesProof
public import Whitefoot.ReadTreesProof

/-!
# What holds of the source the reader builds (GRAM-1, FN-6)

Each of its declarations is a tree the recognizer builds from tokens that were
checked, so it is readable; its functions are those of its declarations; and
no two of them have one name, since each is an instance's.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Inst)

theorem piece_tree {s : Spread} {k : Nat} {u : Piece} {d : Tree} (h : u.tree s k = some d) :
    d.prod = u.production ∧ d.prod ≠ "" ∧ d.Readable ∧ u.inst.isSome = (u.production == "fn_decl") ∧
      (u.inst.isSome = true → (readFn d).name = u.name) := by
  unfold Piece.tree at h
  split at h
  · rename_i known got
    split at h
    · rename_i checks
      cases h
      simp only [Bool.and_eq_true] at checks
      obtain ⟨⟨⟨⟨words, params⟩, order⟩, function⟩, called⟩ := checks
      obtain ⟨shapes, _⟩ := (recognitionExact _ _).1 known d got
      have root : d.prod = u.production := by
        cases shapes with
        | ref => rfl
      have spans := ReadTrees.ascending_spans order
      refine ⟨root, ?_, ⟨by rw [root]; exact shapes, fun t mem => List.all_eq_true.1 words t mem, params, spans.2,
        fun t mem => (spans.1 t mem).2⟩, eq_of_beq function, ?_⟩
      · intro none_
        rw [← root, none_] at known
        exact absurd known (by decide +kernel)
      · intro one
        cases inst : u.inst with
        | none => simp [inst] at one
        | some i => simpa [inst] using called
    · cases h
  · cases h

theorem indexed_second {α : Type} (l : List α) : (Modules.indexed l).map (·.2) = l := by
  unfold Modules.indexed
  exact List.map_snd_zip (by simp)

/-- The declarations of a source some trees make are the trees. -/
theorem assemble_decls {ds : List Tree} (nodes : ∀ d ∈ ds, d.prod ≠ "") : (assemble ds).decls = ds := by
  show ((ds.map fun d => Tree.node "item" [d]).filterMap fun item => (item.kids.filter (·.prod != "")).head?) = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have own : (d.prod != "") = true := by simpa using nodes d (List.mem_cons_self ..)
    simp only [List.map_cons, List.filterMap_cons, Tree.kids, List.filter_cons, own, ite_true, List.filter_nil,
      List.head?_cons]
    exact congrArg (d :: ·) (ih fun x mem => nodes x (List.mem_cons_of_mem _ mem))

theorem assemble_fns (ds : List Tree) :
    (assemble ds).fns = ((assemble ds).decls.filter (·.prod == "fn_decl")).map readFn := rfl

theorem built_mem {s : Spread} {us : List Piece} {d : Tree} (h : d ∈ (builtUnits s us).filterMap (·.2)) :
    ∃ u ∈ us, ∃ k, u.tree s k = some d := by
  obtain ⟨x, mem, e⟩ := List.mem_filterMap.1 h
  obtain ⟨⟨k, u⟩, there, rfl⟩ := List.mem_map.1 mem
  exact ⟨u, indexed_second us ▸ List.mem_map.2 ⟨(k, u), there, rfl⟩, k, e⟩

theorem built_nodes {s : Spread} {us : List Piece} : ∀ d ∈ (builtUnits s us).filterMap (·.2), d.prod ≠ "" := by
  intro d h
  obtain ⟨u, _, k, e⟩ := built_mem h
  exact (piece_tree e).2.1

/-- Every declaration of the built source, a type's included, is readable. -/
theorem source_readable {g : Given} {src : SourceProgram} : ∀ d ∈ (sourceOf g src).decls, d.Readable := by
  intro d h
  unfold sourceOf at h
  rw [assemble_decls built_nodes] at h
  obtain ⟨u, _, k, e⟩ := built_mem h
  exact (piece_tree e).2.2.1

/-- Every function of the built source is read from one of its
declarations. -/
theorem source_functions {g : Given} {src : SourceProgram} :
    ∀ f ∈ (sourceOf g src).fns, ∃ d ∈ (sourceOf g src).decls, d.prod = "fn_decl" ∧ readFn d = f := by
  intro f h
  unfold sourceOf at h ⊢
  rw [assemble_fns] at h
  obtain ⟨d, mem, e⟩ := List.mem_map.1 h
  exact ⟨d, (List.mem_filter.1 mem).1, eq_of_beq (List.mem_filter.1 mem).2, e⟩

theorem names_sublist (s : Spread) : ∀ ps : List (Nat × Piece),
    ((((ps.map fun (k, u) => (u, u.tree s k)).filterMap fun x : Piece × Option Tree => x.2).filter
      (·.prod == "fn_decl")).map fun d => (readFn d).name).Sublist
      (ps.filterMap fun x => x.2.inst.map fun _ => x.2.name)
  | [] => .slnil
  | (k, u) :: ps => by
    have rest := names_sublist s ps
    simp only [List.map_cons, List.filterMap_cons]
    cases built : u.tree s k with
    | none =>
      simp only
      cases inst : u.inst with
      | none => simpa [inst] using rest
      | some i => simpa [inst] using rest.cons u.name
    | some d =>
      obtain ⟨root, _, _, function, name⟩ := piece_tree built
      simp only [List.filter_cons, root]
      cases inst : u.inst with
      | none =>
        have no : (u.production == "fn_decl") = false := by rw [← function, inst]; rfl
        simpa [no] using rest
      | some i =>
        have yes : (u.production == "fn_decl") = true := by rw [← function, inst]; rfl
        have called := name (by rw [inst]; rfl)
        simp only [yes, ite_true, List.map_cons, Option.map_some, called]
        exact rest.cons_cons u.name

theorem nominal_inst {b : Parts} : ∀ u ∈ nominalUnits b, u.inst = none := by
  intro u h
  unfold nominalUnits at h
  split at h
  · obtain ⟨m, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨⟨f, d⟩, _, h⟩ := List.mem_filterMap.1 h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split <;> rfl
    · cases h
  · cases h

theorem function_inst {b : Parts} {i : Inst} {u : Piece} (h : functionUnit b i = some u) :
    u.inst = some i ∧ u.name = b.name i := by
  unfold functionUnit at h
  obtain ⟨⟨m, f, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only
  unfold pieceOf
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem name_injective {b : Parts} {i j : Inst} (e : b.name i = b.name j) : i = j := by
  unfold Parts.name at e
  split at e
  · exact ReadRecords.unitName_injective e
  · exact ReadRecords.instanceName_injective e

theorem functions_sublist {b : Parts} : ∀ is : List Inst,
    ((is.filterMap (functionUnit b)).filterMap fun u => u.inst.map fun _ => u.name).Sublist (is.map b.name)
  | [] => .slnil
  | i :: is => by
    have rest := functions_sublist (b := b) is
    rw [List.filterMap_cons, List.map_cons]
    cases one : functionUnit b i with
    | none => exact rest.cons _
    | some u =>
      obtain ⟨inst, name⟩ := function_inst one
      simp only [List.filterMap_cons, inst, Option.map_some, name]
      exact rest.cons_cons _

theorem source_name_sublist {g : Given} {src : SourceProgram} :
    ((sourceOf g src).fns.map (·.name)).Sublist ((partsOf g src).instances.map (partsOf g src).name) := by
  unfold sourceOf
  rw [assemble_fns, assemble_decls built_nodes, List.map_map]
  refine List.Sublist.trans (names_sublist (spreadOf src (unitsOf (partsOf g src))) (Modules.indexed (unitsOf (partsOf g src)))) ?_
  have second : ((Modules.indexed (unitsOf (partsOf g src))).filterMap fun x => x.2.inst.map fun _ => x.2.name) =
      (unitsOf (partsOf g src)).filterMap fun u => u.inst.map fun _ => u.name := by
    conv => rhs; rw [← indexed_second (unitsOf (partsOf g src)), List.filterMap_map]
    rfl
  rw [second, unitsOf, List.filterMap_append]
  have none_ : ((nominalUnits (partsOf g src)).filterMap fun u => u.inst.map fun _ => u.name) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro u h
    rw [nominal_inst u h]
    rfl
  rw [none_, List.nil_append]
  exact functions_sublist _

theorem no_supplied_name {g : Given} {src : SourceProgram} :
    (sourceOf g src).fn? suppliedFn = none := by
  cases eq : (sourceOf g src).fn? suppliedFn with
  | none => rfl
  | some f =>
    unfold Source.fn? at eq
    have name : f.name = suppliedFn := by simpa using List.find?_some eq
    have inside := (source_name_sublist (g := g) (src := src)).subset
      (List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some eq,name⟩)
    obtain ⟨i, _, hit⟩ := List.mem_map.mp inside
    have ne : ReadRecords.instanceName i ≠ suppliedFn := by
      intro h
      have chars := congrArg (fun s : String => s.toList.head?) h
      simp [ReadRecords.instanceName, suppliedFn] at chars
    unfold Parts.name at hit
    split at hit
    · unfold ReadRecords.unitName at hit
      split at hit
      · contradiction
      · contradiction
    · contradiction

/-- No two functions of the built source have one name. -/
theorem source_names {g : Given} {src : SourceProgram} : ((sourceOf g src).fns.map (·.name)).Nodup := by
  refine source_name_sublist.nodup ?_
  exact List.Pairwise.map _ (fun _ _ differ same => differ (name_injective same)) (instances_nodup (g := g))

end Kernel.ReadProgram
