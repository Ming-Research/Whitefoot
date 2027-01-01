module

public import Whitefoot.ReadProgram.CallableNames

@[expose] public section


namespace Kernel.ReadProgram
open Modules (Program DeclRef Inst FileId ModId DeclView BoundUnit)
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

def parameterLocal (d : DeclView) (x : Modules.Param) : Modules.LocalName :=
  { name := x.name, domain := some .value, sort := .param, pos := .header, site := d.site }

private theorem parameters_sublist (d : DeclView) : (d.header.params.map (parameterLocal d)).Sublist d.localDecls := by
  unfold Modules.DeclView.localDecls
  dsimp only
  exact (((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)

theorem parameter_names {pr : Modules.Params} {l3 : L3Params} {ds : List DeclView} {d : DeclView}
    (clean : recordLocalFaults pr l3 ds d = []) :
    (d.header.params.map (·.name)).Nodup := by
  have pw : (localsOf d).Pairwise fun a b =>
      ¬ (a.name == b.name && a.scope == b.scope && competes a.cls b.cls false) = true := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    have cond := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2
      (j,(localsOf d)[j]) (L3.indexed_iff.mpr (List.getElem?_eq_getElem hj))
    have none := L3.redeclared_none (show localCondition pr l3 d.stmts ds (localsOf d) j (localsOf d)[j] = none
      from cond)
    have mem : (localsOf d)[i] ∈ (localsOf d).take j :=
      List.mem_iff_getElem?.mpr ⟨i,by rw [List.getElem?_take_of_lt lt]; exact List.getElem?_eq_getElem hi⟩
    exact List.find?_eq_none.mp none _ mem
  have pair := List.pairwise_map.mp (List.pairwise_map.mp
    (pw.sublist ((parameters_sublist d).map Modules.LocalName.decl)))
  apply List.pairwise_map.mpr
  refine pair.imp ?_
  intro x y h eq
  apply h
  change (x.name == y.name && true && true) = true
  rw [eq]; simp

theorem declaration_mem {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    {ms : List ModId} {q : Program} {r : DeclRef} (decl : Modules.FunctionDeclared q ms r)
    (get : declarationOf p r = some (m,f,d)) : m ∈ ms ∧ (f,d) ∈ moduleDecls p m := by
  cases r with
  | prel => cases get
  | decl n name =>
    unfold declarationOf at get
    dsimp only at get
    cases h : Modules.definitionOf p (.decl n name) with
    | some y =>
      rw [h] at get
      unfold Modules.definitionOf at h
      obtain ⟨file,hf,eq⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp eq
      cases get
      cases eq
      exact ⟨decl.1,List.mem_flatMap.mpr ⟨_,(List.mem_filter.mp hf).1,
        List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some hv,rfl⟩⟩⟩
    | none =>
      rw [h] at get
      obtain ⟨⟨file,v⟩,hv,eq⟩ := Option.map_eq_some_iff.mp get
      cases eq
      exact ⟨decl.1,List.mem_of_find?_eq_some hv⟩

theorem callable_params {b : Parts} {i : Inst} {m : ModId} {f : FileId}
    {d : DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    (read : callableAt b i m f d bodied tree = some c) :
    c.params.map Prod.fst = d.header.params.map (·.name) := by
  unfold callableAt at read
  split at read
  · cases read
    dsimp only
    rw [List.map_map]
    rfl
  · contradiction

theorem callable_names (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.callables) :
    (c.params.map Prod.fst).Nodup := by
  obtain ⟨u,pass,_⟩ := composition ok
  rw [(parallelSource (projected ok).1).1] at mem
  unfold builtOf assembledOf Built.binding calledOf at mem
  obtain ⟨i,inside,read⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m,f,d⟩,get,found⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨home,decl⟩ := declaration_mem (instance_declared pass inside) get
  rw [callable_params found]
  exact parameter_names (L3.local_faults_nil (checked_inventory pass home) decl)

theorem host_names (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    (found : ((reader g std).params p).target caller off = some t)
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends) :
    (t.params.map Prod.fst).Nodup := by
  obtain ⟨c,atName,_,_,_,_,_,bd,h,params,_⟩ := host_lookup ok found kind
  have unique := callable_names ok (List.mem_of_find?_eq_some atName)
  rw [(boundary_parameters h).1,List.map_map] at unique
  rw [params,List.map_map]
  exact unique

theorem declarations (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    (found : ((reader g std).params p).target caller off = some t) :
    ∃ sig ty written d, (reader g std).declaration p t.name = some (sig,ty,written) ∧
      ((reader g std).stateParams p).declared t.name = some d := by
  have read : ∃ sig ty written, (reader g std).declaration p t.name = some (sig,ty,written) := by
    cases kind : t.kind with
    | supplied => exact supplied_declaration ok found kind
    | host => exact host_declaration ok found kind (host_names ok found kind)
  obtain ⟨sig,ty,written,h⟩ := read
  obtain ⟨d,decl⟩ := state_declared ok found
  exact ⟨sig,ty,written,d,h,decl⟩

end Kernel.ReadProgram
