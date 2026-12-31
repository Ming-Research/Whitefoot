module

public import Whitefoot.TypeProof.RecursionReads
public import Whitefoot.TypeProof.Interfaces

/-! # FN-6 on a module's restricted input (#1561)

A module's FN-6 reports come from the written graph of its own
declarations (`WrittenGraph.build pr l3 P [m]`). The restricted input
holds the module's declarations (`Lookups.own`), so its templates are the
original's, each read in the restricted program. Every scope the graph
holds is a template's, a declaration the input keeps, where each reader
reads alike (`edgesOf_onto`, `calls_onto`, `header_onto`). The two
judgments therefore give the same reports, in the same order, at the
same sites and with the same payloads. -/

@[expose] public section


namespace Kernel

namespace L3.ModuleInput

open Modules (ModId DeclRef)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- The restricted input's templates are the original's, each read in the
restricted program. -/
theorem templates_onto (look : Lookups pr l3 p m) :
    WrittenGraph.templates pr l3 (read p m).program [m] =
      (WrittenGraph.templates pr l3 p [m]).map (WrittenGraph.ontoT (read p m).program) := by
  simp only [WrittenGraph.templates, List.flatMap_cons, List.flatMap_nil, List.append_nil, look.own]
  generalize moduleDecls p m = ds
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, d⟩ := x
    by_cases hk : d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum
    · (simp only [List.filterMap_cons, hk, ↓reduceIte, List.map_cons, ih]) <;> rfl
    · simp only [List.filterMap_cons, hk, ↓reduceIte, ih]

theorem scope_kept {r : DeclRef} {sc : NameScope} (h : ScopeOf pr l3 p r sc) (hm : sc.m = m) :
    Kept pr l3 p m sc := by
  obtain ⟨n, _, f, d, hd, _, _, rfl⟩ := h
  have hn : n = m := hm
  subst hn
  exact ⟨n, f, d, .inl ⟨rfl, hd⟩, rfl⟩

theorem template_kept (hm : m ∈ p.unitModules) {t : WrittenGraph.Template}
    (ht : t ∈ WrittenGraph.templates pr l3 p [m]) : Kept pr l3 p m t.2 := by
  have sub : ∀ n ∈ [m], n ∈ p.unitModules := fun n hn => by
    rw [List.mem_singleton.mp hn]
    exact hm
  obtain ⟨scope, hin⟩ := (WrittenGraph.mem_templates (r := t.1) (sc := t.2) sub).mp ht
  exact scope_kept scope (List.mem_singleton.mp hin)

theorem supplies_owner {ms : List ModId} {dst : DeclRef} {j : Nat} {owner : NameScope}
    {origin : Modules.Site} {a : Argument} (h : Supplies pr l3 p ms dst j owner origin a) :
    ∃ r, ScopeOf pr l3 p r owner ∧ owner.m ∈ ms := by
  induction h with
  | binds r sc _ _ _ _ _ _ hs hm _ _ => exact ⟨r, hs, hm⟩
  | forward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Every scope of a dependency of the module's graph is a kept template's. -/
theorem dependency_kept (hm : m ∈ p.unitModules) {e : Dependency}
    (he : e ∈ WrittenGraph.build pr l3 p [m]) : Kept pr l3 p m e.scope ∧ Kept pr l3 p m e.receiver := by
  have sub : ∀ n ∈ [m], n ∈ p.unitModules := fun n hn => by
    rw [List.mem_singleton.mp hn]
    exact hm
  obtain ⟨src, hsrc, hrecv, hsm, hrm, which⟩ := (WrittenGraph.mem_build sub).mp he
  refine ⟨?_, scope_kept hrecv (List.mem_singleton.mp hrm)⟩
  rcases which with ⟨hs, _⟩ | ⟨_, _, sup⟩
  · rw [hs]
    exact scope_kept hsrc (List.mem_singleton.mp hsm)
  · obtain ⟨r, hr, hrm'⟩ := supplies_owner sup
    exact scope_kept hr (List.mem_singleton.mp hrm')

end L3.ModuleInput

/-- #1561. The reports are equal, not only both empty: the proof does not
use the restricted judgment's success. -/
theorem moduleRecursionSources : ModuleRecursionSources := by
  intro pr l3 p u checked m hm look _
  have fmt := checked.source
  have sp := L3.ModuleInput.supply fmt hm
  have target : (L3.ModuleInput.read p m).target = m := rfl
  -- Reduce the field by rewriting: unifying it with `faults` would unfold `faults`.
  simp only [L3.ModuleInput.Recursion, L3.ModuleInput.checks, L3.ModuleInput.original, moduleChecks,
    target]
  refine L3.WrittenGraph.restricted_faults (L3.ModuleInput.templates_onto look) ?_ ?_
  · intro t ht
    have ko := L3.ModuleInput.template_kept hm ht
    exact ⟨L3.ModuleInput.edgesOf_onto look fmt sp ko, L3.ModuleInput.calls_onto look fmt sp ko⟩
  · intro e he
    obtain ⟨ks, kr⟩ := L3.ModuleInput.dependency_kept hm he
    exact ⟨L3.ModuleInput.header_onto look ks, L3.ModuleInput.header_onto look kr⟩

end Kernel
