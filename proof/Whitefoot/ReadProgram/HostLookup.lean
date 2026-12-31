module

public import Whitefoot.ReadProgram.BoundaryProof
public import Whitefoot.ReadProgram.Table

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project

private theorem unit_host {b : Built} {u : Piece} {t : Option Tree} {call : OuterCall}
    (member : Sum.inl call ∈ unitCalls b u t) {h : Callable}
    (hit : call.called = .inr h) :
    h ∈ b.callables ∧ Modules.definitionOf b.parts.raw h.inst.fn = none := by
  unfold unitCalls at member
  split at member
  · contradiction
  · split at member
    · contradiction
    · obtain ⟨⟨pt,c⟩, _, got⟩ := List.mem_filterMap.mp member
      dsimp only at got
      split at got <;> try contradiction
      · split at got <;> cases got
        contradiction
      · split at got
        · contradiction
        · rename_i missing
          split at got
          · rename_i a unique
            cases got
            cases hit
            have kept := List.mem_filter.mp (unique.symm ▸ (show h ∈ [h] by simp))
            exact ⟨kept.1, by rw [eq_of_beq kept.2]; simpa using missing⟩
          · cases got
      all_goals cases got

private theorem outer_host {b : Built} {call : OuterCall}
    (mem : call ∈ (outerOf b).calls) {h : Callable} (hit : call.called = .inr h) :
    h ∈ b.callables ∧ Modules.definitionOf b.parts.raw h.inst.fn = none := by
  unfold outerOf at mem
  obtain ⟨x, mem, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨u,t⟩, _, inside⟩ := List.mem_flatMap.mp mem
  cases x <;> cases eq
  exact unit_host inside hit

variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

theorem host_lookup (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends) :
    let r := project g p
    ∃ h, r.built.callable? t.name = some h ∧ h.bodied = false ∧
      r.outer.app? t.name = none ∧ h.name = t.name ∧
      fn = t.name ∧ t.closes = false ∧
      ∃ d, r.built.boundary? h = some d ∧ t.params = d.params.map (fun p => (p.name,p.mode)) ∧
        t.waits = d.waits ∧ writes = (d.row.filter (·.cat == .writes)).map (·.root) := by
  have src := parallelSource (projected ok).1
  obtain ⟨c,mem,h,f,_,_,hit,hf,target,name,closes,written⟩ := host_target ok found kind
  rw [src.2.1] at mem
  obtain ⟨listed,missing⟩ := outer_host mem hit
  obtain ⟨_,_,body,_⟩ := callable_source ok listed
  rw [missing] at body
  obtain ⟨d,boundary,rfl⟩ := Option.map_eq_some_iff.mp hf
  have eq : h.name = t.name := by rw [target]; rfl
  refine ⟨h,?_,body,?_,eq,name,closes,d,boundary,by rw [target]; rfl,by rw [target]; rfl,written⟩
  · rw [← eq]
    have unique : ((project g p).built.callables.map Callable.name).Nodup := by
      rw [src.1]
      exact callable_unique g p
    exact listed_find unique listed
  · rw [← eq]
    exact List.find?_eq_none.mpr fun ⟨a,s⟩ ha bad => separate_names ok listed ha (eq_of_beq bad).symm

theorem host_no_row (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends) :
    ((reader g std).setting p).rowOp t.name = none := by
  obtain ⟨_,_,_,miss,_⟩ := host_lookup ok found kind
  let r := project g p
  change (r.outer.app? t.name).bind (fun (a,s) => operationOf r.built.relationInput.cells a s) = none
  rw [miss]
  rfl

theorem host_writes (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends) :
    writes = (((reader g std).setting p).rowWrites t.name).map Prod.fst := by
  obtain ⟨_,read,_,_,_,_,_,_,bd,_,_,written⟩ := host_lookup ok found kind
  exact written.trans (boundary_row (o := (project g p).outer) read bd).symm

end Kernel.ReadProgram
