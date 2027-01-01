module

public import Whitefoot.ReadProgram.AcceptedBindings

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem declaration_types (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    {d : DeclaredFn ((reader g std).setting p)}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    (decl : ((reader g std).stateParams p).declared t.name = some d) :
    sig.fn = t.name ∧ d.ctx.params = sig.params.map (fun x => (x.1,x.2.1)) ∧
      d.resultTy = ty ∧ sig.ctx = d.ctx := by
  obtain ⟨_,hit,ctx,_⟩ := declaration_clauses read
  rw [decl] at hit
  cases hit
  obtain ⟨_,hit,res,_⟩ := selected_contract ok found read
  rw [decl] at hit
  cases hit
  obtain ⟨name,_,_,types⟩ := declaration_supplied ok read
  exact ⟨name,ctx ▸ types,res,ctx⟩

variable {caller : String} {off : Nat} {t : CallTarget}
  {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
  {written : List ((reader g std).setting p).Ty}

theorem host_runs (ok : (reader g std).Accepts p) (w : Witness (reader g std))
    (found : ((reader g std).params p).target caller off = some t)
    {fn : String} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    {i : Nat} (name : (project g p).mapping.name i = t.name)
    {x : String} {u v : ((reader g std).setting p).Ty}
    (param : (x,u,true) ∈ sig.params) (ref : ((reader g std).setting p).referent u = some v) :
    (staticMaps p w).types.runs i x =
      if (sig.ranges.lookup x).isSome then some (((reader g std).setting p).entryElement v).isSome else none := by
  let r := project g p
  have nd : (sig.params.map Prod.fst).Nodup := by
    rw [(selected_modes ok found read).1]
    exact (target_names ok found).1
  have lookup := parameterLookup (List.pairwise_map.mp nd) param
  apply parameter_at r w.types.runs i x sig u v _ lookup ref
  obtain ⟨c,atName,_,_⟩ := host_lookup ok found kind
  rw [name,atName]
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
    exact hs

end Kernel.ReadProgram
