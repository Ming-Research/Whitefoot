module

public import Whitefoot.ReadProgram.WrittenTypes

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance lookupEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {p : SourceProgram} {std : Modules.DirId}
  {caller : String} {off : Nat} {t : CallTarget}

private theorem total {A B : Type} (f : A → B) (xs : List A) :
    xs.mapM (fun x => some (f x)) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,ih]; rfl

theorem applied_result {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) : ∃ t, s.fn.boundary.results = [t] := by
  obtain ⟨_,_,_,_,_,read⟩ := applied
  obtain ⟨raw,found,rfl⟩ := (application_name read).2.2
  unfold Prelude.specializationOf at found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  unfold Prelude.Function.instantiate Prelude.Function.instantiateIn at found
  iterate 4 obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · iterate 4 obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact ⟨_,rfl⟩
  · contradiction

theorem supplied_declared {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) (I : ChapterInput) :
    ∃ d, suppliedOf I.chapterSetting some a s = some d := by
  obtain ⟨u,eq⟩ := applied_result applied
  unfold suppliedOf Prelude.Specialization.declared
  apply Exists.intro
  apply Option.bind_eq_some_iff.mpr
  refine ⟨_,total suppliedParam s.fn.boundary.params,?_⟩
  dsimp only
  rw [eq]
  rfl

theorem host_declared {b : Built} {c : Callable} {bd : Boundary Ty RelClause}
    (h : b.boundary? c = some bd) (I : ChapterInput) (o : Outer) :
    ∃ d, declaredOf b o I.chapterSetting some c = some d := by
  unfold Built.boundary? Callable.boundary at h
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨block,hb,_⟩ := Option.bind_eq_some_iff.mp tail
  have ps : c.params.mapM (fun x => (some x.2).map (x.1, ·)) = some (c.params.map id) :=
    total id c.params
  unfold declaredOf Callable.contract
  dsimp only
  erw [hb,ps]
  exact ⟨_,rfl⟩

theorem state_declared (ok : (reader g std).Accepts p)
    (found : ((reader g std).params p).target caller off = some t) :
    ∃ d, ((reader g std).stateParams p).declared t.name = some d := by
  let r := project g p
  change ∃ d, (match r.built.callable? t.name with
    | some c => declaredOf r.built r.outer r.input.chapterSetting some c
    | none => (r.outer.app? t.name).bind fun (a,s) => suppliedOf r.input.chapterSetting some a s) = some d
  cases kind : t.kind with
  | supplied =>
    obtain ⟨a,s,app,miss,_,_,applied⟩ := supplied_lookup ok found kind
    rw [miss,app]
    exact supplied_declared applied r.input
  | host =>
    obtain ⟨c,atName,_,_,_,_,_,bd,h,_⟩ := host_lookup ok found kind
    rw [atName]
    exact host_declared h r.input r.outer

theorem external_row (ok : (reader g std).Accepts p)
    {f : Fn Ty RelClause} (mem : f ∈ (project g p).calls.functions) (empty : f.body = none) :
    letI := (project g p).built.typeSys
    eff1Check f.boundary.params f.boundary.row = none := by
  let r := project g p
  letI := r.built.typeSys
  have h : fnCheck r.calls.functions (r.calls.nodeStates f.name) f = none := ok.calls f mem
  simp only [fnCheck,empty,Option.map_eq_none_iff] at h
  exact h

theorem supplied_declaration (ok : (reader g std).Accepts p)
    (found : ((reader g std).params p).target caller off = some t)
    {entry : SourcePt} (kind : t.kind = .supplied entry) :
    ∃ sig ty written, (reader g std).declaration p t.name = some (sig,ty,written) := by
  let r := project g p
  obtain ⟨a,s,app,miss,_,_,applied⟩ := supplied_lookup ok found kind
  have mem : s.fn ∈ r.calls.functions := by
    rw [(functions_read (calls_read ok)).1]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,s),List.mem_of_find?_eq_some app,rfl⟩)
  obtain ⟨ts,hw⟩ := written_read r.built (external_row ok mem (applied_body applied))
    (fun x _ => all_referents _ x)
  obtain ⟨d,decl⟩ := supplied_declared applied r.input
  change ∃ sig ty written, declarationOf? r.built r.outer r.input.chapterSetting some t.name = some (sig,ty,written)
  unfold declarationOf? suppliedSignature
  rw [miss,app]
  dsimp only
  simp only [bind,Option.bind]
  erw [decl,hw]
  have types : ts.mapM (fun t => some (MT.owned t)) = some (ts.map MT.owned) := total MT.owned ts
  dsimp only [pure]

  erw [types]
  exact ⟨_,_,_,rfl⟩

private theorem reference_lookup (ps : List (BoundaryParam Ty))
    (unique : (ps.map (·.name)).Nodup) (x : String)
    (mem : x ∈ (ps.filter fun p => p.mode != .owned).map (·.name)) :
    ((ps.map boundaryType).filterMap fun (n,t) => (referentOf t).map (n,·)).lookup x =
      (ps.find? (·.name == x)).map (·.type) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.filterMap_cons]
    dsimp only
    rw [boundary_referent]
    by_cases same : x = p.name
    · subst x
      have ref : (p.mode == .owned) = false := by
        apply Classical.byContradiction
        intro h
        have yes : p.mode = .owned := eq_of_beq (by simpa using h)
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
        have ⟨hit,mode⟩ := List.mem_filter.mp hq
        rcases List.mem_cons.mp hit with rfl | rest
        · simp [yes] at mode
        · exact fresh (List.mem_map.mpr ⟨q,rest,eq⟩)
      simp [ref,boundaryType]
    · have tail : x ∈ (ps.filter fun p => p.mode != .owned).map (·.name) := by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
        obtain ⟨hit,mode⟩ := List.mem_filter.mp hq
        exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨(List.mem_cons.mp hit).resolve_left
          (fun eq => same (congrArg BoundaryParam.name eq)),mode⟩,rfl⟩
      have ne : (x == (boundaryType p).1) = false := by change (x == p.name) = false; simp [same]
      cases test : p.mode == .owned
      · simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,List.lookup_cons,ne]
        simpa [Ne.symm same] using ih nd tail
      · simpa [Ne.symm same] using ih nd tail

theorem host_declaration (ok : (reader g std).Accepts p)
    (found : ((reader g std).params p).target caller off = some t)
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends)
    (unique : (t.params.map Prod.fst).Nodup) :
    ∃ sig ty written, (reader g std).declaration p t.name = some (sig,ty,written) := by
  let r := project g p
  obtain ⟨c,atName,host,_,_,_,_,bd,h,params,_⟩ := host_lookup ok found kind
  let f : Fn Ty RelClause := { name := c.name, boundary := bd, body := none, host := true }
  have mem : f ∈ r.calls.functions := by
    rw [(functions_read (calls_read ok)).1]
    apply List.mem_append_left
    refine List.mem_filterMap.mpr ⟨c,List.mem_of_find?_eq_some atName,?_⟩
    simp only [host,Bool.false_eq_true,↓reduceIte,Built.hostFn,h]
    rfl
  rw [params,List.map_map] at unique
  obtain ⟨ts,hw⟩ := written_read r.built (external_row ok mem rfl) (reference_lookup bd.params unique)
  change writtenTypes r.built.inv _ bd.row = some ts at hw
  rw [← (boundary_parameters h).1,(boundary_parameters h).2.2.1] at hw
  obtain ⟨d,decl⟩ := host_declared h r.input r.outer
  change ∃ sig ty written, declarationOf? r.built r.outer r.input.chapterSetting some t.name = some (sig,ty,written)
  unfold declarationOf? signatureOf
  rw [atName]
  dsimp only
  rw [host]
  simp only [Bool.false_eq_true,↓reduceIte,bind,Option.bind]
  erw [decl,hw]
  dsimp only [pure]
  erw [total MT.owned ts]
  exact ⟨_,_,_,rfl⟩

end Kernel.ReadProgram
