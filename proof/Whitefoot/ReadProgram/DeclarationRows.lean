module

public import Whitefoot.ReadProgram.HostParameters
public import Whitefoot.ReadProgram.Parameters
public import Whitefoot.StateProof.Entry

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {p : SourceProgram} {std : Modules.DirId}
  {caller : String} {off : Nat} {t : CallTarget}
  {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
  {written : List ((reader g std).setting p).Ty}

private theorem written_root {inv : Inventory} {rs : List (String × Ty)} {row : EffRow}
    {ts : List Ty} (read : writtenTypes inv rs row = some ts)
    {x : String} (mem : x ∈ (row.filter (·.cat == .writes)).map (·.root)) :
    ∃ a, (x,a) ∈ rs := by
  unfold writtenTypes at read
  generalize row.filter (·.cat == .writes) = es at read mem
  induction es generalizing ts with
  | nil => contradiction
  | cons e es ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rest,_⟩ := Option.bind_eq_some_iff.mp tail
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨a,get,_⟩ := Option.bind_eq_some_iff.mp first
      exact ⟨a, ReadRecords.mem_of_lookup get⟩
    · exact ih rest tail

theorem declaration_rows (ok : (reader g std).Accepts p)
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    ∀ w ∈ ((reader g std).setting p).rowWrites t.name, w.1 ∈ t.referenceParams := by
  let r := project g p
  intro w mem
  unfold CallTarget.referenceParams referencesOf
  cases kind : t.kind with
  | supplied =>
    obtain ⟨a,s,app,miss,_,params,_,applied⟩ := supplied_lookup ok found kind
    rw [(rows g std p t.name).1,rowRegions,miss,app] at mem
    obtain ⟨e,he,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q,hq,valid⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (applied_boundary applied).2 e (List.mem_filter.mp he).1)
    rw [params]
    exact List.mem_map.mpr ⟨(q.name,q.mode),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,(Bool.and_eq_true_iff.mp valid).2⟩,
        eq_of_beq (Bool.and_eq_true_iff.mp valid).1⟩
  | host fn writes ends =>
    obtain ⟨c,atName,_,_,_,_,_,d,bd,params,_,hw,_⟩ := host_lookup ok found kind
    have names := List.mem_map_of_mem (f := Prod.fst) mem
    rw [← host_writes ok found kind,hw,(boundary_parameters bd).2.2.1] at names
    change declarationOf? r.built r.outer r.input.chapterSetting some t.name = _ at read
    unfold declarationOf? at read
    rw [atName] at read
    dsimp only at read
    split at read
    · contradiction
    · obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_,types,_⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨a,ha⟩ := written_root types names
      rw [(boundary_parameters bd).1] at ha
      obtain ⟨_,hm,ref⟩ := List.mem_filterMap.mp ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      change (referentOf (boundaryType q).2).map (q.name, ·) = some (w.1,a) at ref
      rw [boundary_referent] at ref
      split at ref
      · contradiction
      · rename_i ne
        have same := (Prod.mk.inj (Option.some.inj ref)).1
        rw [params]
        exact List.mem_map.mpr ⟨(q.name,q.mode),List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,by simpa using ne⟩,same⟩

private theorem declared_names {b : Built} {o : Outer} {I : ChapterInput} {c : Callable}
    {d : DeclaredFn I.chapterSetting} (read : declaredOf b o I.chapterSetting some c = some d) :
    d.params = c.params.map Prod.fst := by
  unfold declaredOf at read
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,contract,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  unfold Callable.contract at contract
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp contract
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  rfl

private theorem supplied_names {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    {I : ChapterInput} {d : DeclaredFn I.chapterSetting}
    (applied : Applied b a s) (read : suppliedOf I.chapterSetting some a s = some d) :
    d.params = s.fn.boundary.params.map (·.name) := by
  unfold suppliedOf Prelude.Specialization.declared at read
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at tail
  split at tail
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact applied_names applied
  · contradiction

theorem declaration_params (ok : (reader g std).Accepts p)
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {d : DeclaredFn ((reader g std).setting p)}
    (decl : ((reader g std).stateParams p).declared t.name = some d) :
    sig.params.map Prod.fst = t.params.map Prod.fst ∧ d.params = t.params.map Prod.fst := by
  refine ⟨(selected_modes ok found read).1, ?_⟩
  let r := project g p
  change (match r.built.callable? t.name with
    | some c => declaredOf r.built r.outer r.input.chapterSetting some c
    | none => (r.outer.app? t.name).bind fun (a,s) => suppliedOf r.input.chapterSetting some a s) = some d at decl
  cases kind : t.kind with
  | supplied =>
    obtain ⟨a,s,app,miss,_,params,_,applied⟩ := supplied_lookup ok found kind
    rw [miss,app] at decl
    rw [params,List.map_map]
    exact supplied_names (I := r.input) applied decl
  | host =>
    obtain ⟨c,atName,_,_,_,_,_,bd,h,params,_⟩ := host_lookup ok found kind
    rw [atName] at decl
    rw [declared_names (I := r.input) (c := c) (b := r.built) (o := r.outer) decl,
      (boundary_parameters h).1,params,List.map_map,List.map_map]
    rfl

end Kernel.ReadProgram
