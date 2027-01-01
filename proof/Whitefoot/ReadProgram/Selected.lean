module

public import Whitefoot.ReadProgram.HostLookup

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project

variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

private theorem host_signature {b : Built} {o : Outer} {I : ChapterInput}
    {name : String} {c : Callable} {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT}
    (atName : b.callable? name = some c)
    (read : declarationOf? b o I.chapterSetting some name = some (sig,ty,written)) :
    signatureOf b o I.chapterSetting some c = some sig ∧ ty = (c.result b.parts).2 := by
  unfold declarationOf? at read
  rw [atName] at read
  dsimp only at read
  split at read
  · contradiction
  · obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,eq,tail⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨hs,rfl⟩

private theorem applied_signature {b : Built} {o : Outer} {I : ChapterInput}
    {name : String} {a : Prelude.Application} {s : Prelude.Specialization}
    {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT}
    (app : o.app? name = some (a,s)) (missing : b.callable? name = none)
    (read : declarationOf? b o I.chapterSetting some name = some (sig,ty,written)) :
    suppliedSignature I.chapterSetting some a s = some sig ∧
      ∃ d, suppliedOf I.chapterSetting some a s = some d ∧ d.resultTy = ty ∧
        d.contract = sig.contract.promising
          (if a.name == "shared_close" then Prelude.closedInvariants I.chapterSetting ty else []) := by
  unfold declarationOf? at read
  rw [missing] at read
  obtain ⟨⟨_,_⟩,ha,tail⟩ := Option.bind_eq_some_iff.mp read
  rw [app] at ha
  cases ha
  obtain ⟨d,hd,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,hs,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  refine ⟨hs,d,hd,rfl,?_⟩
  unfold suppliedSignature at hs
  rw [hd] at hs
  cases hs
  exact (supplied_params (I := I) hd).2.2.2

def sameModes (sig : List (String × MT × Bool)) (ps : List (String × PassMode)) : Prop :=
  sig.map Prod.fst = ps.map Prod.fst ∧ sig.map (·.2.2) = ps.map (·.2 != .owned)

private theorem applied_modes (ps : List (BoundaryParam Ty)) :
    sameModes (ps.map tagged) (ps.map (fun p => (p.name,p.mode))) := by
  simp only [sameModes,List.map_map]
  exact ⟨rfl,rfl⟩

private theorem host_modes (ps : List (BoundaryParam Ty)) :
    sameModes ((ps.map boundaryType).map marked) (ps.map (fun p => (p.name,p.mode))) := by
  simp only [sameModes,List.map_map]
  have h := boundary_modes ps
  rw [List.map_map] at h
  exact ⟨rfl,h⟩

theorem selected_modes (ok : (reader g std).Accepts p) {fn : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target fn off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    sig.params.map Prod.fst = t.params.map Prod.fst ∧
      sig.params.map (·.2.2) = t.params.map (·.2 != .owned) := by
  let r := project g p
  cases kind : t.kind with
  | supplied e =>
    obtain ⟨a,s,app,miss,_,params,_⟩ := supplied_lookup ok found kind
    have hs := (applied_signature (I := r.input) app miss read).1
    rw [(supplied_signature (I := r.input) hs).2.1, params]
    exact applied_modes s.fn.boundary.params
  | host name writes ends =>
    obtain ⟨c,atName,_,_,_,_,_,d,bd,params,_⟩ := host_lookup ok found kind
    have hs := (host_signature (o := r.outer) (I := r.input) atName read).1
    rw [(signature_params (I := r.input) hs).1, (boundary_parameters bd).1, params]
    exact host_modes d.params

private theorem declared_lookup (name : String) :
    ((reader g std).stateParams p).declared name =
      match (project g p).built.callable? name with
      | some c => declaredOf (project g p).built (project g p).outer (project g p).input.chapterSetting some c
      | none => ((project g p).outer.app? name).bind fun (a,s) =>
          suppliedOf (project g p).input.chapterSetting some a s := rfl

private theorem own_contract {b : Built} {o : Outer} {I : ChapterInput} {name : String} {c : Callable}
    {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT} (atName : b.callable? name = some c)
    (read : declarationOf? b o I.chapterSetting some name = some (sig,ty,written))
    {closes : Bool} (no : closes = false) (more : List Ensures) :
    ∃ d, declaredOf b o I.chapterSetting some c = some d ∧ d.resultTy = ty ∧
      d.contract = sig.contract.promising (if closes then more else []) := by
  subst no
  obtain ⟨hs,result⟩ := host_signature atName read
  obtain ⟨d,hd,_,contract,_⟩ := signature_context hs
  refine ⟨d,hd,(declared_params (I := I) hd).2.2.2.1.trans result.symm,?_⟩
  simp [Contract.promising,contract]

theorem selected_contract (ok : (reader g std).Accepts p) {fn : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (found : ((reader g std).params p).target fn off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written)) :
    ∃ d, ((reader g std).stateParams p).declared t.name = some d ∧ d.resultTy = ty ∧
      d.contract = sig.contract.promising
        (if t.closes then Prelude.closedInvariants ((reader g std).setting p) ty else []) := by
  let r := project g p
  rw [declared_lookup]
  cases kind : t.kind with
  | supplied e =>
    obtain ⟨a,s,app,miss,closes,_⟩ := supplied_lookup ok found kind
    obtain ⟨d,hd,result,contract⟩ := (applied_signature (I := r.input) app miss read).2
    rw [miss,app,closes]
    exact ⟨d,hd,result,contract⟩
  | host name writes ends =>
    obtain ⟨c,atName,rest⟩ := host_lookup ok found kind
    rw [atName]
    exact own_contract (I := r.input) atName read rest.2.2.2.2.1 _

end Kernel.ReadProgram
