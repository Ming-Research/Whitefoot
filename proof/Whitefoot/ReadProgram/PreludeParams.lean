module

public import Whitefoot.ReadProgram.Distinct
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.TakeDrop

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project

def plainParam (x : String) : Bool :=
  (referentBinding x).isNone && !declaredInBody x && !isEntryName x && !machineName x

/-- A finite check of the literal PRE-1 headers, independent of any
program, specialization or inventory of types. -/
private theorem literal_headers : (Prelude.functions.all fun f =>
    let xs := f.header.params.map (·.name)
    (decide xs.Nodup && xs.all plainParam) &&
    (f.name != "shared_close" || f.header.params.all (·.kind != "&"))) = true := by
  decide +kernel

private theorem mapped {xs : List Modules.Param} {ys : List (BoundaryParam Ty)}
    {read : Modules.Param → Option (BoundaryParam Ty)}
    (result : xs.mapM read = some ys)
    (step : ∀ x y, read x = some y → y.name = x.name ∧ ((x.kind != "&") = true → y.mode = .owned)) :
    ys.map (·.name) = xs.map (·.name) ∧
    (xs.all (·.kind != "&") = true → ∀ y ∈ ys, y.mode = .owned) := by
  induction xs generalizing ys with
  | nil => cases result; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at result
    obtain ⟨y,hy,tail⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨zs,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨name,mode⟩ := step x y hy
    obtain ⟨names,modes⟩ := ih rest
    refine ⟨by rw [List.map_cons,List.map_cons,name,names],?_⟩
    intro all
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp all
    exact List.forall_mem_cons.mpr ⟨mode first,modes last⟩

theorem applied_params {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) :
    (s.fn.boundary.params.map (·.name)).Nodup ∧
    (s.fn.boundary.params.map (·.name)).all plainParam = true ∧
    (a.name = "shared_close" → ∀ y ∈ s.fn.boundary.params, y.mode = .owned) := by
  obtain ⟨_,_,_,_,_,read⟩ := applied
  obtain ⟨raw,found,rfl⟩ := (application_name read).2.2
  rw [← (application_name read).1] at found
  unfold Prelude.specializationOf at found
  obtain ⟨f,hf,found⟩ := Option.bind_eq_some_iff.mp found
  have name : f.name = a.name := by simpa using List.find?_some hf
  have all := List.all_eq_true.mp literal_headers f (List.mem_of_find?_eq_some hf)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at all
  unfold Prelude.Function.instantiate Prelude.Function.instantiateIn at found
  iterate 3 obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ps,hp,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨names,modes⟩ := mapped hp (by
    intro x y eq
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    refine ⟨rfl,?_⟩
    intro ne
    dsimp only
    split
    · rename_i eq; exact False.elim (by simp only [bne,eq] at ne; contradiction)
    · rfl)
  split at found
  · iterate 4 obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    change (ps.map (·.name)).Nodup ∧ (ps.map (·.name)).all plainParam = true ∧ _
    rw [names]
    exact ⟨all.1.1,all.1.2,fun h => modes (by simpa [name,h] using all.2)⟩
  · contradiction

end Kernel.ReadProgram
