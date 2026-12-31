module

public import Whitefoot.TypeProof.ArgumentReaders
public import Whitefoot.TypeProof.ArgumentRoots
public import Whitefoot.TypeProof.ConstApplications
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.ModuleVerdicts

/-! # Children hidden by an atomic type-name expansion

The positive elaboration guard concerns the parent. Obtain the children
from the checks at their own positions before using FN-2 at the parent. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (TyW Site)
variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {ws : List TyW}

theorem Readers.parameter (r : Readers sc) {root head : Nat}
    (application : ConstApplication sc root head pt s .typeName q ws)
    (guard : ∃ t a, shapeTy sc pt s (.name q ws.length :: ws.flatten) = .ok t ∧
      (∀ id ts cs fs, t ≠ .named id ts cs fs) ∧ typePart a = some t) :
    ∃ xs, Expands sc pt s ws xs := by
  rcases locate_type_application r.shape application with rfl | role | ⟨src, each⟩
  · exact ⟨[], .nil ..⟩
  · obtain ⟨xs, tr⟩ := r.ordered role
    exact ⟨xs, tr.read⟩
  obtain ⟨_, _, _, _, pos, cut⟩ := src.name (sc := sc) each
  have children := r.children src each
  cases group : groupTarget sc pt s q with
  | none =>
    obtain ⟨t, a, ok, atom, part⟩ := guard
    exact ⟨[], (pos.atomic r.clean r.names r.encoding group cut children ok atom part).read⟩
  | some target =>
    cases target with
    | binding ref b =>
      have empty := List.length_eq_zero_iff.mp (pos.binding r.clean group)
      subst ws
      exact ⟨[], .nil ..⟩
    | iface ref d =>
      obtain ⟨_, _, introEq⟩ := pos.introduction r.clean group cut
      obtain ⟨xs, tr⟩ := children.binders (introduction_names introEq)
      exact ⟨xs, tr.read⟩

/-- The module-level composition only consumes the original report
and resolution facts. It does not use the downstream const-source proof. -/
theorem parameters_of_readers (resolution : ModuleResolutionSources)
    (readersAt : OnArgumentScopes fun sc =>
      ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p → Readers sc) :
    ParameterHeadExpansions := by
  intro pr l3 sel p u passed m hm f d hd
  have pass := argumentsPass_of_sources moduleReportSources resolution passed
  have r := readersAt pr l3 p m hm (pass m hm).1 f d hd pass passed.source.shape
  dsimp only
  intro root head pt s q items app guard
  exact r.parameter app guard

end Kernel.L3.ArgumentExpansion
