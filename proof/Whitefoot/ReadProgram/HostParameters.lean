module

public import Whitefoot.ReadProgram.Selected
public import Whitefoot.ReadProgram.BodySignatures

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

private theorem host_at {I : ChapterInput} {q : BoundaryParam Ty} {x : String} {u v : MT}
    (eq : marked (boundaryType q) = (x,u,true)) (ref : I.chapterSetting.referent u = some v) :
    ∃ a, (q.name,q.type,if q.mode == .owned then BindMode.own else .ref) = (x,a,.ref) ∧
      v = .owned a := by
  rcases q with ⟨n,m,t⟩
  cases m <;> cases t <;> cases eq <;> cases ref <;> exact ⟨_,rfl,rfl⟩

theorem host_parameters (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {i : Nat} {body : Body Ty} (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (name : (project g p).mapping.name i = t.name)
    {k : Nat} {x : String} {u v : ((reader g std).setting p).Ty}
    (param : sig.params[k]? = some (x,u,true))
    (ref : ((reader g std).setting p).referent u = some v) :
    ∃ a, body.params[k]? = some (x,a,.ref) ∧ (reader g std).ownType p v = some a := by
  let r := project g p
  obtain ⟨c,atName,host,_,eq,_,_,d,bd,_,_,_,listed,_⟩ := host_lookup ok found kind
  let f : Fn Ty RelClause := { name := c.name, boundary := d, body := none, host := true }
  have mem : f ∈ r.calls.functions := by
    rw [(functions_read (calls_read ok)).1]
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_filterMap.mpr ⟨c, listed, ?_⟩
    simp only [host, Bool.false_eq_true, ↓reduceIte, Built.hostFn,bd]
    rfl
  have nd := (function_match ok).mp (functions_agree ok)
  have hit : r.calls.functions.fn? (r.mapping.name i) = some f := by
    rw [name, ← eq]
    exact listed_find nd mem
  have params : body.params = d.bodyParams := (signature_at ok get hit).1
  change declarationOf? r.built r.outer r.input.chapterSetting some t.name = _ at read
  unfold declarationOf? at read
  rw [atName] at read
  dsimp only at read
  split at read
  · contradiction
  · obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [(signature_params (I := r.input) hs).1,(boundary_parameters bd).1,
      List.map_map] at param
    change (d.params.map (marked ∘ boundaryType))[k]? = some (x,(u : MT),true) at param
    rw [List.getElem?_map] at param
    obtain ⟨q,atK,hq⟩ := Option.map_eq_some_iff.mp param
    obtain ⟨a,same,value⟩ := host_at (I := r.input) (q := q) hq ref
    rw [params,Boundary.bodyParams,List.getElem?_map,atK]
    exact ⟨a,congrArg some same,by rw [value]; rfl⟩

end Kernel.ReadProgram
