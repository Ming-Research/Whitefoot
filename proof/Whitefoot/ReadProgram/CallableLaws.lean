module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.DeclarationLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

open Modules (Inst ModId FileId DeclView)

private theorem uniqueFind {α β : Type} [BEq β] [LawfulBEq β] (key : α → Option β)
    (xs : List α) (nd : (xs.filterMap key).Nodup) (y : α) (mem : y ∈ xs)
    (i : β) (eq : key y = some i) : xs.find? (fun x => key x == some i) = some y := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [eq]
    cases h : key x with
    | none =>
      simp only [List.filterMap_cons, h] at nd
      simpa [h] using ih nd mem
    | some j =>
      simp only [List.filterMap_cons, h, List.nodup_cons] at nd
      have ne : j ≠ i := fun e => nd.1 (e.symm ▸ List.mem_filterMap.mpr ⟨y, mem, eq⟩)
      simp [h, ne, ih nd.2 mem]

private theorem unitKeys (g : Given) (p : SourceProgram) :
    ((builtOf g p).units.filterMap (fun x => x.1.inst)).Nodup := by
  let b := partsOf g p
  have h : ((builtOf g p).units.filterMap (fun x => x.1.inst)) = (unitsOf b).filterMap Piece.inst := by
    change ((builtUnits _ (unitsOf b)).filterMap _) = _
    conv => rhs; rw [← indexed_second (unitsOf b)]
    rw [builtUnits, List.filterMap_map, List.filterMap_map]
    rfl
  have sub : ∀ is : List Inst, ((is.filterMap (functionUnit b)).filterMap Piece.inst).Sublist is := by
    intro is
    induction is with
    | nil => exact .slnil
    | cons i is ih =>
      rw [List.filterMap_cons]
      cases e : functionUnit b i with
      | none => exact ih.cons _
      | some u =>
        rw [List.filterMap_cons, (function_inst e).1]
        exact ih.cons_cons _
  rw [h, unitsOf, List.filterMap_append, List.filterMap_eq_nil_iff.mpr (nominal_inst (b := b)), List.nil_append]
  exact (sub _).nodup (instances_nodup (g := g))

/-- The instance key selects the entire numbered unit, including its
optional tree. A nominal declaration cannot supply the key. -/
theorem unit_key {g : Given} {p : SourceProgram} {u : Piece} {tree : Option Tree} {i : Inst}
    (mem : (u, tree) ∈ (builtOf g p).units) (inst : u.inst = some i) :
    u.name = (builtOf g p).parts.name i ∧
      ((builtOf g p).units.find? fun x => x.1.inst == some i) = some (u, tree) := by
  refine ⟨?_, uniqueFind (fun x : Piece × Option Tree => x.1.inst) _ (unitKeys g p) _ mem i inst⟩
  let b := (builtOf g p).parts
  change (u, tree) ∈ builtUnits (builtOf g p).spread (unitsOf b) at mem
  obtain ⟨⟨k,v⟩, hv, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  have inside : v ∈ unitsOf b := indexed_second (unitsOf b) ▸ List.mem_map.mpr ⟨(k,v), hv, rfl⟩
  rcases List.mem_append.mp inside with nominal | functions
  · rw [nominal_inst _ nominal] at inst
    contradiction
  obtain ⟨j, _, unit⟩ := List.mem_filterMap.mp functions
  obtain ⟨selected, name⟩ := function_inst unit
  rw [Option.some.inj (inst.symm.trans selected)]
  exact name

/-- Follow the function key back through the numbered source units. -/
theorem unitOf {g : Given} {p : SourceProgram} {t : Tree}
    (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl") :
    let b := builtOf g p
    ∃ i ∈ b.parts.instances, ∃ m file d k,
      Modules.definitionOf b.parts.raw i.fn = some (m, file, d) ∧
      (pieceOf b.parts i m file d).tree b.spread k = some t ∧
      (readFn t).name = b.parts.name i ∧
      ((b.units.find? fun x => x.1.inst == some i).bind (·.2)) = some t := by
  intro b
  have ds : b.source.decls = b.units.filterMap (·.2) := assemble_decls built_nodes
  rw [ds] at mem
  obtain ⟨⟨u, tr⟩, hu, he⟩ := List.mem_filterMap.mp mem
  change tr = some t at he
  subst tr
  have h := hu
  change (u, some t) ∈ builtUnits b.spread (unitsOf b.parts) at h
  obtain ⟨⟨k, v⟩, hv, he⟩ := List.mem_map.mp h
  obtain ⟨rfl, tree⟩ := Prod.mk.inj he
  have inside : v ∈ unitsOf b.parts := indexed_second (unitsOf b.parts) ▸ List.mem_map.mpr ⟨(k,v), hv, rfl⟩
  obtain ⟨prod, _, _, inst, name⟩ := piece_tree tree
  rw [← prod, fn] at inst
  change v.inst.isSome = true at inst
  rcases List.mem_append.mp inside with nom | funs
  · rw [nominal_inst _ nom] at inst
    cases inst
  obtain ⟨i, hi, unit⟩ := List.mem_filterMap.mp funs
  obtain ⟨key, nm⟩ := function_inst unit
  have hit := uniqueFind (fun x : Piece × Option Tree => x.1.inst) b.units (unitKeys g p) _ hu i key
  obtain ⟨⟨m,file,d⟩, defn, rfl⟩ := Option.map_eq_some_iff.mp unit
  exact ⟨i, hi, m, file, d, k, defn, tree, (name inst).trans nm, by rw [hit]; rfl⟩

private theorem made {b : Parts} {i : Inst} {m : ModId} {file : FileId} {d : DeclView}
    {s : Spread} {k : Nat} {t : Tree} (tree : (pieceOf b i m file d).tree s k = some t) :
    (callableAt b i m file d true (some t)).isSome = true := by
  have valid := (piece_tree tree).2.1
  rw [(piece_tree tree).1] at valid
  unfold pieceOf at valid
  dsimp only at valid
  split at valid
  · rename_i _ _ _ _ _ _ args fns
    simp [callableAt, args, fns]
  · exact absurd rfl valid

theorem keyOf {b : Parts} {i : Inst} {m : ModId} {file : FileId} {d : DeclView}
    {body : Bool} {tree : Option Tree} {c : Callable} (hc : callableAt b i m file d body tree = some c) :
    c.name = b.name i ∧ c.tree = tree ∧ c.bodied = body ∧ c.inst = i ∧
    c.params.map Prod.fst = d.header.params.map Modules.Param.name ∧
    c.results.map Prod.fst = d.header.results.map Modules.Param.name := by
  unfold callableAt at hc
  split at hc
  · cases hc
    simp [Function.comp_def]
  · cases hc

variable {g : Given} {p : SourceProgram}
local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)

/-- A declaration and its callable share the exact tree and original record. -/
theorem callable {t : Tree} (mem : t ∈ (B).source.decls) (fn : t.prod = "fn_decl") :
    ∃ c, (B).callable? (readFn t).name = some c ∧ c.name = (readFn t).name ∧
      c.tree = some t ∧ c.bodied = true ∧
      ∃ m file d k, Modules.definitionOf (B).parts.raw c.inst.fn = some (m, file, d) ∧
        (pieceOf (B).parts c.inst m file d).tree (B).spread k = some t ∧
        c.params.map Prod.fst = d.header.params.map Modules.Param.name ∧
        c.results.map Prod.fst = d.header.results.map Modules.Param.name := by
  obtain ⟨i, hi, m, file, d, k, defn, tree, nm, hit⟩ := unitOf mem fn
  simp only [builtOf, assembledOf] at defn hit tree nm hi
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (made tree)
  have present : a ∈ (B).callables := by
    apply List.mem_filterMap.mpr
    refine ⟨i, hi, ?_⟩
    have e : declarationOf (partsOf g p).raw i.fn = some (m,file,d) := by simp [declarationOf, defn]
    rw [e, Option.bind_some]
    simp only [defn, Option.isSome_some, ↓reduceIte, hit]
    exact ha
  cases h : (B).callable? (readFn t).name with
  | none =>
    have e := List.find?_eq_none.mp h a present
    simp [(keyOf ha).1, nm] at e
  | some c =>
    have eq : c.name = (readFn t).name := by simpa using List.find?_some h
    have hc := List.mem_of_find?_eq_some h
    obtain ⟨j, _, got⟩ := List.mem_filterMap.mp hc
    obtain ⟨⟨m',file',d'⟩, dec, call⟩ := Option.bind_eq_some_iff.mp got
    have ji := name_injective ((keyOf call).1.symm.trans (eq.trans nm))
    subst j
    simp only [declarationOf, defn, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at dec
    obtain ⟨rfl,rfl,rfl⟩ := dec
    simp only [defn, Option.isSome_some, ↓reduceIte, hit] at call
    obtain ⟨_, same, body, key, ps, rs⟩ := keyOf call
    refine ⟨c, rfl, eq, same, body, m, file, d, k, ?_⟩
    rw [key]
    exact ⟨defn, tree, ps, rs⟩

end Kernel.ReadProgram.Declarations
