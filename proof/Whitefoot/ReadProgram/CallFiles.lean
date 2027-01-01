module

public import Whitefoot.Modules.GraphFacts
public import Whitefoot.TypeProof.CallArguments
public import Whitefoot.ReadProgram.CallRecords

/-! # The definition files of the instances in the program walk -/

@[expose] public section

namespace Kernel.ReadProgram

open Modules (Program BoundUnit FunctionDeclared Inst)

private theorem unit_declared {p : Program} {u : BoundUnit} (bound : Modules.boundUnit p = .ok u)
    {x : Modules.DeclRef × Modules.FileId × Modules.DeclView} (mem : x ∈ unitFunctions p) :
    FunctionDeclared p u.modules x.1 := by
  unfold unitFunctions at mem
  rw [bound] at mem
  obtain ⟨m, hm, files⟩ := List.mem_flatMap.mp mem
  obtain ⟨f, hf, decls⟩ := List.mem_flatMap.mp files
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp decls
  obtain ⟨inside, body⟩ := List.mem_filter.mp hd
  have kind := eq_of_beq (Bool.and_eq_true_iff.mp body).1
  have listed : (f,d) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, List.mem_map.mpr ⟨d, inside, rfl⟩⟩
  refine ⟨hm, ?_⟩
  let headers := (moduleDecls p m).filter fun y =>
    Modules.isInterface y.1 && !p.isBundleModule m && y.2.kind == .func
  cases found : headers.any (·.2.name == d.name) with
  | false =>
    refine ⟨(f,d), List.mem_filter.mpr ⟨listed, ?_⟩, kind, rfl⟩
    unfold headers at found
    simp [found]
  | true =>
    obtain ⟨y, hy, same⟩ := List.any_eq_true.mp found
    obtain ⟨all, test⟩ := List.mem_filter.mp hy
    obtain ⟨pair, fn⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨y, List.mem_filter.mpr ⟨all, by simp [(Bool.and_eq_true_iff.mp pair).1]⟩,
      eq_of_beq fn, eq_of_beq same⟩

private theorem root_declared {g : Given} {p : Program} {u : BoundUnit}
    (bound : Modules.boundUnit p = .ok u) (i : Inst) (mem : i ∈ roots g p) :
    i.fns = [] ∧ FunctionDeclared p u.modules i.fn := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((L3.mem_dedup _ _).mp mem)
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.mp hr with entry | other
  · have chosen : entryOf g p = some r := Option.mem_toList.mp entry
    unfold entryOf at chosen
    obtain ⟨⟨b,f,d⟩, hb, good⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp chosen).2
    have eq : b = r := eq_of_beq (Bool.and_eq_true_iff.mp good).1
    subst b
    exact unit_declared bound hb
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp other
    exact unit_declared bound (List.mem_filter.mp hx).1

theorem instance_declared {g : Given} {src : SourceProgram} {u : BoundUnit} {sel : Modules.Select}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {i : Inst} (mem : i ∈ (partsOf g src).instances) :
    FunctionDeclared (typedProgram g src) u.modules i.fn := by
  change i ∈ (walk g (typedProgram g src)).1.map Prod.fst at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact Modules.closure_declared (pr := g.modules) (fuel := g.fuel)
    (qs := List.range (roots g (typedProgram g src)).length) passed.raw.bound (L3.CallArguments.typed_calls passed)
    (root_declared (g := g) passed.raw.bound) hx

end Kernel.ReadProgram
