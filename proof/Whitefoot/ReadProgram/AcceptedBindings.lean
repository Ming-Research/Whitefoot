module

public import Whitefoot.ReadProgram.AcceptedSignatures

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem unique_targets (ps : List (String × Ty × BindMode))
    (nd : (ps.map Prod.fst).Nodup) :
    ((ps.filter (·.2.2 == .ref)).map fun a => entryName a.1).Nodup := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.filter_cons]
    split
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd.2⟩
      intro mem
      obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
      apply nd.1
      refine List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,?_⟩
      change "$in" ++ r.1 = "$in" ++ q.1 at e
      simpa using e
    · exact ih nd.2

theorem body_parameters (ok : (reader g std).Accepts p) {b : Body Ty}
    (mem : b ∈ (project g p).calls.points.bodies.prog) :
    (b.params.map Prod.fst).Nodup ∧ (b.params.map Prod.fst).all plainParam = true := by
  let r := project g p
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have listed := List.mem_map_of_mem (f := r.mapping.name) (List.mem_range.mpr lt)
  rw [mapped_names ok] at listed
  obtain ⟨fn,hf,eq⟩ := List.mem_map.mp listed
  have hit := listed_find ((function_match ok).mp (functions_agree ok)) hf
  rw [eq] at hit
  rw [(signature_at ok get hit).1,Boundary.bodyParams,List.map_map]
  exact function_parameters ok hf

theorem bound_names (ok : (reader g std).Accepts p) {b : Body Ty}
    (mem : b ∈ (project g p).calls.points.bodies.prog) : b.boundNames.Nodup := by
  obtain ⟨nd,clean⟩ := body_parameters ok mem
  refine List.nodup_append.mpr ⟨nd,unique_targets _ nd,?_⟩
  intro x hx y hy eq
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
  have h := List.all_eq_true.mp clean x hx
  simp only [plainParam,Bool.and_eq_true,Bool.not_eq_true'] at h
  have no := h.1.2
  rw [eq] at no
  have yes : isEntryName (entryName q.1) = true := by
    change ("$in" ++ q.1).toList.take "$in".toList.length == "$in".toList
    simp
  exact Bool.false_ne_true (no.symm.trans yes)

end Kernel.ReadProgram
