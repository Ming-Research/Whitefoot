module

public import Whitefoot.ReadProgram.Plain

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance namedSigEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem function_parameters (ok : (reader g std).Accepts p)
    {f : Fn Ty RelClause} (mem : f ∈ (project g p).calls.functions) :
    (f.boundary.params.map (·.name)).Nodup ∧
    (f.boundary.params.map (·.name)).all plainParam = true := by
  rw [(functions_read (calls_read ok)).1] at mem
  rcases List.mem_append.mp mem with own | app
  · obtain ⟨c,listed,got⟩ := List.mem_filterMap.mp own
    have unique := callable_names ok listed
    have plain := callable_plain ok listed
    unfold Built.hostFn at got
    split at got <;> obtain ⟨_,bd,rfl⟩ := Option.map_eq_some_iff.mp got <;>
      rw [(boundary_parameters bd).1,List.map_map] at unique plain <;> exact ⟨unique,plain⟩
  · obtain ⟨⟨a,s⟩,used,rfl⟩ := List.mem_map.mp app
    rw [(parallelSource (projected ok).1).2.1] at used
    obtain ⟨names,plain,_⟩ := applied_params (outer_application used)
    exact ⟨names,plain⟩

theorem signatures_agree (ok : (reader g std).Accepts p) :
    let r := project g p
    signaturesAgree r.calls.points.bodies.prog r.calls.functions r.mapping = true := by
  apply List.all_eq_true.mpr
  intro i _
  dsimp only
  split
  · rename_i b f get fn
    obtain ⟨params,results⟩ := signature_at ok get fn
    have nd := (function_parameters ok (List.mem_of_find?_eq_some fn)).1
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true nd,decide_eq_true params⟩,decide_eq_true results.symm⟩
  · rfl

theorem target_names (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    (found : ((reader g std).params p).target caller off = some t) :
    (t.params.map Prod.fst).Nodup ∧ (t.params.map Prod.fst).all plainParam = true := by
  cases kind : t.kind with
  | supplied =>
    obtain ⟨_,_,_,_,_,params,applied⟩ := supplied_lookup ok found kind
    rw [params,List.map_map]
    exact ⟨(applied_params applied).1,(applied_params applied).2.1⟩
  | host =>
    obtain ⟨c,atName,_,_,_,_,_,bd,h,params,_⟩ := host_lookup ok found kind
    have plain := callable_plain ok (List.mem_of_find?_eq_some atName)
    rw [(boundary_parameters h).1,List.map_map] at plain
    refine ⟨host_names ok found kind,?_⟩
    rw [params,List.map_map]
    exact plain

theorem declaration_plain (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    (found : ((reader g std).params p).target caller off = some t) :
    ∀ x ∈ t.params.map (·.1), referentBinding x = none ∧ declaredInBody x = false ∧ isEntryName x = false := by
  intro x hx
  have h := List.all_eq_true.mp (target_names ok found).2 x hx
  simp only [plainParam,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem closes_by_value (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) (close : t.closes = true) :
    ∀ q ∈ sig.params, q.2.2 = false := by
  cases kind : t.kind with
  | host =>
    obtain ⟨_,_,_,_,_,_,no,_⟩ := host_lookup ok found kind
    rw [no] at close
    contradiction
  | supplied =>
    obtain ⟨a,s,_,_,which,params,applied⟩ := supplied_lookup ok found kind
    have all := (applied_params applied).2.2 (eq_of_beq (which.symm.trans close))
    intro q hq
    have mode := List.mem_map_of_mem (f := fun x => x.2.2) hq
    rw [(selected_modes ok found read).2,params,List.map_map] at mode
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp mode
    rw [← eq]
    change (x.mode != .owned) = false
    rw [all x mem]
    rfl

end Kernel.ReadProgram
