module

public import Whitefoot.ReadProgram.DeclarationLaws
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.DescribeProof.RootTypes.Roots

@[expose] public section


namespace Kernel.ReadProgram.Declarations

variable (g : Given) (p : SourceProgram)
local notation "B" => (builtOf g p)

open FormsProof ReadTrees in
theorem parameters : ∀ f ∈ (B).source.fns, ∀ x ∈ f.params, referentBinding x = none ∧ declaredInBody x = false := by
  intro f hf
  obtain ⟨d, hd, prod, rfl⟩ := functions g p f hf
  obtain ⟨ks, rfl⟩ := node_of_prod (by decide) prod
  have read := derived g p _ hd
  intro x hx
  obtain ⟨node, mem, eq⟩ := List.mem_filterMap.mp hx
  split at mem
  · rename_i pl found
    obtain ⟨mem, named⟩ := List.mem_filter.mp mem
    obtain ⟨pks, rfl⟩ := node_of_prod (p := "param_list") (by decide) (eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "param_list") found))
    obtain ⟨ns, rfl⟩ := node_of_prod (p := "param") (by decide) (eq_of_beq named)
    have inside := List.mem_of_find?_eq_some found
    obtain ⟨t, rest, rfl, ident⟩ := param_ident (shapes_kid (shapes_kid read.shapes inside) mem)
    have hx : t.text = x := Option.some.inj eq
    rw [← hx]
    have shaped := param_shaped (params_kid (params_kid read.params inside) mem) (t := t) List.mem_cons_self
    refine ⟨(ident_own shaped ident).1, ?_⟩
    unfold declaredInBody
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := DescribeProof.RootTypes.lower_bytes shaped (eq_of_beq (Bool.and_eq_true_iff.mp ident).1)
      _ (List.mem_map.mpr ⟨'@', List.contains_iff_mem.mp h, rfl⟩)
    exact absurd bad (by decide)
  · cases mem

end Kernel.ReadProgram.Declarations
