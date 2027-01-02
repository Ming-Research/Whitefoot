module

public import Whitefoot.ReadProgram.Composition
public import Whitefoot.ReadProgram.Lookup
public import Whitefoot.TypeProof.CallArguments

@[expose] public section


namespace Kernel.ReadProgram
open Modules (Program DeclRef Inst FileId ModId DeclView BoundUnit FunctionDeclared)
attribute [local irreducible] project

private theorem is_func {k : Modules.DeclKind} (h : (k == .func) = true) : k = .func := by
  cases k <;> cases h; rfl

private theorem listed_definition {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    {ms : List ModId} (home : m ∈ ms) (file : f ∈ p.implRecords m)
    (listed : d ∈ (p.view f).decls) (kind : d.kind = .func) :
    FunctionDeclared p ms (.decl m d.name) := by
  refine ⟨home,?_⟩
  have mem : (f,d) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨f,(List.mem_filter.mp file).1,List.mem_map.mpr ⟨_,listed,rfl⟩⟩
  let ds := (moduleDecls p m).filter fun x =>
    Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func
  cases declared : ds.any (·.2.name == d.name) with
  | true =>
    obtain ⟨x,h,eq⟩ := List.any_eq_true.mp declared
    obtain ⟨member,prop⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true] at prop
    exact ⟨x,List.mem_filter.mpr ⟨member,by simp [prop.1.1]⟩,is_func prop.2,eq_of_beq eq⟩
  | false =>
    refine ⟨(f,d),List.mem_filter.mpr ⟨mem,?_⟩,kind,rfl⟩
    simp only [ds] at declared
    simp [declared]

private theorem declared_roots (g : Given) {p : Program} {u : BoundUnit}
    (bound : Modules.boundUnit p = .ok u) :
    ∀ i ∈ roots g p, FunctionDeclared p u.modules i.fn ∧ i.fns = [] := by
  intro i hi
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp ((L3.mem_dedup _ _).mp hi)
  have list : ∃ f d, (r,f,d) ∈ unitFunctions p := by
    rcases List.mem_append.mp member with entry | other
    · have get := Option.mem_toList.mp entry
      obtain ⟨_,h⟩ := Option.filter_eq_some_iff.mp get
      obtain ⟨⟨s,f,d⟩,mem,eq⟩ := List.any_eq_true.mp h
      have same : s = r := eq_of_beq (Bool.and_eq_true_iff.mp eq).1
      exact ⟨f,d,same ▸ mem⟩
    · obtain ⟨⟨_,f,d⟩,hit,rfl⟩ := List.mem_map.mp other
      exact ⟨f,d,(List.mem_filter.mp hit).1⟩
  obtain ⟨f,d,mem⟩ := list
  unfold unitFunctions at mem
  rw [bound] at mem
  obtain ⟨m,home,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨file,hf,hit⟩ := List.mem_flatMap.mp here
  obtain ⟨defn,hd,eq⟩ := List.mem_map.mp hit
  cases eq
  exact ⟨listed_definition home hf (List.mem_filter.mp hd).1
    (is_func (Bool.and_eq_true_iff.mp (List.mem_filter.mp hd).2).1),rfl⟩

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem instance_declared {u : BoundUnit} {sel : Modules.Select}
    (pass : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram p) u)
    {i : Inst} (instanceMem : i ∈ unitInstances g p) :
    FunctionDeclared (typedProgram g p) u.modules i.fn := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp instanceMem
  exact Modules.declared_closure (pr := g.modules) pass.raw.bound (L3.CallArguments.typed_calls pass)
    (declared_roots g pass.raw.bound) _ _ x mem

open L3.ModuleInput in
theorem checked_inventory {u : BoundUnit}
    (pass : L3.ModulesPass g.modules g.types selectReport (ReadRecords.readProgram p) u)
    {m : ModId} (mem : m ∈ u.modules) : type6Inventory g.modules g.types (ReadRecords.readProgram p) m = [] := by
  have all := L3.cleanJudgments (u := u) pass.raw.selects pass.raw.verdict m mem
  rw [← ownType6 pass.source m]
  have six : ∀ j ∈ chapter6Judgments g.modules g.types, j.judge (ReadRecords.readProgram p) m = [] := by
    intro j hj
    rw [← sameReports _ _ j hj _ _ _ (typedRead _ _ _ m)]
    exact all j (List.mem_append_right _ hj)
  exact six _ List.mem_cons_self

end Kernel.ReadProgram
