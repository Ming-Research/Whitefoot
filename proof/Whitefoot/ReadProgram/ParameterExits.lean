module

public import Whitefoot.ReadProgram.EntryIndex
public import Whitefoot.ReadProgram.BodySignatures

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance parameterExitEq : DecidableEq Ty := Ty.decEq
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem nodes_part {bs : ReadBodies.ReadBodies Ty} {pt : SourcePt} {part : ReadBodies.ReadBody Ty}
    {js : List Nat} (nodes : bs.nodesOf pt = some (part,js)) :
    (pt.fn,some part) ∈ bs.parts := by
  unfold ReadBodies.ReadBodies.nodesOf at nodes
  obtain ⟨⟨n,opt⟩,found,nodes⟩ := Option.bind_eq_some_iff.mp nodes
  obtain ⟨_,someB,nodes⟩ := Option.bind_eq_some_iff.mp nodes
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp nodes
  cases eq
  have name : n = pt.fn := by simpa using List.find?_some found
  rw [someB,name] at found
  exact List.mem_of_find?_eq_some found

private theorem asked_part {bs : ReadBodies.ReadBodies Ty} {pt : SourcePt} {part : ReadBodies.ReadBody Ty}
    {js : List Nat} (nodes : bs.askedNodes pt = some (part,js)) :
    (pt.fn,some part) ∈ bs.parts := by
  unfold ReadBodies.ReadBodies.askedNodes at nodes
  split at nodes
  · cases first : bs.nodesOf { pt with phase := afterPartMove } with
    | none => rw [first] at nodes; exact nodes_part (pt := pt) nodes
    | some pair =>
      rw [first] at nodes
      have eq : pair = (part,js) := Option.some.inj nodes
      subst pair
      exact nodes_part (pt := {pt with phase := afterPartMove}) first
  · exact nodes_part nodes

theorem released_body (ok : (reader g std).Accepts p) {pt : SourcePt} {gone : List String} {x : String}
    (mem : x ∈ releasedRoots ((reader g std).params p) pt gone) :
    let r := project g p
    ∃ i b t, r.calls.points.bodies.prog[i]? = some b ∧ r.mapping.name i = pt.fn ∧
      b.decl? x = some (t,.own) := by
  let r := project g p
  obtain ⟨t,decl,_⟩ := released_owned ok mem
  unfold ReadBodies.ReadBodies.edge at decl
  split at decl
  · contradiction
  · rename_i b js nodes
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (asked_part nodes)
    refine ⟨i,b.body,t,part_body (functions_read (calls_read ok)).2.1 hit,?_,?_⟩
    · simp [Parallel.mapping,hit]
    · split at decl <;> exact decl

theorem source_modes (ok : (reader g std).Accepts p) {f : SourceFn}
    {sig : EntrySig ((reader g std).setting p)}
    (entry : ((reader g std).stateParams p).entry f = some sig)
    {i : Nat} {b : Body Ty}
    (get : (project g p).calls.points.bodies.prog[i]? = some b)
    (name : (project g p).mapping.name i = f.name) :
    b.params.map (fun a => (a.1,a.2.2 == .ref)) = sig.params.map (fun a => (a.1,a.2.2)) := by
  let r := project g p
  obtain ⟨c,found,hs,_⟩ := entry_signature entry
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have listed := List.mem_map_of_mem (f := r.mapping.name) (List.mem_range.mpr lt)
  rw [mapped_names ok] at listed
  obtain ⟨fn,mem,eq⟩ := List.mem_map.mp listed
  have nd := (function_match ok).mp (functions_agree ok)
  have hit := listed_find nd mem
  rw [eq] at hit
  have fields := (signature_at ok get hit).1
  rw [(functions_read (calls_read ok)).1] at mem
  rw [← name,← eq] at found
  have bd := boundary_lookup ok mem found
  rw [fields,(signature_params (I := r.input) hs).1,(boundary_parameters bd).1,
    Boundary.bodyParams,List.map_map,List.map_map]
  change _ = ((fn.boundary.params.map (marked ∘ boundaryType)).map fun a => (a.1,a.2.2))
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨_,m,t⟩ _
  cases m <;> cases t <;> rfl

/-- The entry's signature and the first ownership body name the same
parameters in the same order. -/
theorem entry_parameters (ok : (reader g std).Accepts p)
    {sig : EntrySig ((reader g std).setting p)} (entry : (reader g std).entrySig p = some sig) :
    ∃ b, ((reader g std).bodies p)[0]? = some b ∧ sig.params.map Prod.fst = b.params.map Prod.fst := by
  let r := project g p
  unfold Reader.entrySig at entry
  obtain ⟨f,found,entry⟩ := Option.bind_eq_some_iff.mp entry
  have main : r.mapping.name 0 = "main" := entry_index ok (by simp [found])
  have fn : f.name = "main" := by simpa using List.find?_some found
  obtain ⟨_,length⟩ := point_keys (functions_read (calls_read ok)).2.1
  cases part : (project g p).calls.points.bodies.parts[0]? with
  | none =>
    simp [r,Parallel.mapping,part] at main
  | some x =>
    have lt := (List.getElem?_eq_some_iff.mp part).choose
    have get := List.getElem?_eq_getElem (l := r.calls.points.bodies.prog) (i := 0) (length.symm ▸ lt)
    refine ⟨_,get,?_⟩
    have names := congrArg (List.map Prod.fst) (source_modes ok entry get (main.trans fn.symm))
    rw [List.map_map,List.map_map] at names
    exact names.symm

/-- Use only the declaration and entry fields of the source reading.
No assumption about the release walk is needed. -/
theorem released_parameter (ok : (reader g std).Accepts p) {f : SourceFn}
    (written : ∃ d, readFn d = f)
    {sig : EntrySig ((reader g std).setting p)}
    (entry : ((reader g std).stateParams p).entry f = some sig)
    (params : sig.params.map Prod.fst = f.params)
    (refs : ∀ q ∈ sig.params, q.2.2 = f.refParams.contains q.1)
    {pt : SourcePt} {gone : List String} {x : String}
    (same : pt.fn = f.name) (mem : x ∈ releasedRoots ((reader g std).params p) pt gone) :
    x ∉ f.refParams := by
  intro reference
  obtain ⟨i,b,t,get,name,decl⟩ := released_body ok mem
  have modes := source_modes ok entry get (name.trans same)
  have input : x ∈ f.params := by
    obtain ⟨d,rfl⟩ := written
    obtain ⟨p,hp,h⟩ := List.mem_filterMap.mp reference
    split at h
    · exact List.mem_filterMap.mpr ⟨p,hp,h⟩
    · cases h
  have names := congrArg (List.map Prod.fst) modes
  simp only [List.map_map,Function.comp_def] at names
  rw [← params,← names] at input
  unfold Body.decl? at decl
  rw [List.find?_append] at decl
  cases found : b.params.find? (·.1 == x) with
  | none =>
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp input
    exact List.find?_eq_none.mp found q hq (beq_iff_eq.mpr eq)
  | some q =>
    have eq : q.1 = x := by simpa using List.find?_some found
    have h : (q.1,q.2.2 == .ref) ∈ sig.params.map (fun a => (a.1,a.2.2)) := by
      rw [← modes]
      exact List.mem_map.mpr ⟨q,List.mem_of_find?_eq_some found,rfl⟩
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    have both := Prod.mk.inj e
    rw [found] at decl
    have own : q.2 = (t,BindMode.own) := Option.some.inj decl
    have wrong := (refs a ha).symm.trans both.2
    rw [both.1,eq,own,List.contains_iff_mem.mpr reference] at wrong
    contradiction

end Kernel.ReadProgram
