module

public import Whitefoot.ReadProgram.ReaderProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance : DecidableEq Ty := Ty.decEq

private theorem mapParams {α β : Type} (f : α → β) (xs : List α) :
    xs.mapM (fun x => some (f x)) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons, ih]; rfl

private theorem zipped {α β γ : Type} (xs : List α) (f : α → β) (g : α × β → γ) :
    (xs.zip (xs.map f)).map g = xs.map fun x => g (x, f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zip_cons_cons, ih]

def marked (p : String × MT) := (p.1, p.2, p.2.isRef)

theorem declared_params {b : Built} {o : Outer} {I : ChapterInput} {c : Callable}
    {d : DeclaredFn I.chapterSetting} (read : declaredOf b o I.chapterSetting some c = some d) :
    d.ctx.params = c.params ∧ d.ctx.supplied = c.supplied ∧
      d.ctx.written = (rowRegions b o .writes c.name).map Prod.fst ∧
      d.resultTy = (c.result b.parts).2 ∧ d.ctx.results = [(d.contract.result, d.resultTy)] := by
  unfold declaredOf at read
  obtain ⟨ps, hp, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, eq, tail⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  cases tail
  have same : c.params.mapM (fun x => some (id x)) = some ps := hp
  rw [mapParams, List.map_id] at same
  cases same
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem signature_params {b : Built} {o : Outer} {I : ChapterInput} {c : Callable}
    {sig : EntrySig I.chapterSetting} (read : signatureOf b o I.chapterSetting some c = some sig) :
    sig.params = c.params.map marked ∧ sig.ctx.params = c.params ∧ sig.ctx.supplied = c.supplied := by
  unfold signatureOf at read
  obtain ⟨d, hd, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  obtain ⟨params, supplied, _⟩ := declared_params (I := I) hd
  refine ⟨?_, params, supplied⟩
  change (c.params.zip d.ctx.params).map _ = _
  rw [params]
  generalize c.params = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons (marked p)) ih

def suppliedParam (p : BoundaryParam Ty) : String × MT :=
  (p.name, if p.mode == .owned then .owned p.type else .ref (RefKind.ofReferent p.type))

def tagged (p : BoundaryParam Ty) := (p.name, (suppliedParam p).2, p.mode != .owned)

theorem supplied_params {I : ChapterInput} {a : Prelude.Application} {s : Prelude.Specialization}
    {d : DeclaredFn I.chapterSetting} (read : suppliedOf I.chapterSetting some a s = some d) :
    d.ctx.params = s.fn.boundary.params.map suppliedParam ∧
      d.ctx.supplied = s.fn.boundary.supplied ∧ d.ctx.results = [(s.contract.result, d.resultTy)] ∧
      d.contract = s.contract.promising
        (if a.name == "shared_close" then Prelude.closedInvariants I.chapterSetting d.resultTy else []) := by
  unfold suppliedOf Prelude.Specialization.declared at read
  obtain ⟨ps, hp, tail⟩ := Option.bind_eq_some_iff.mp read
  have same : s.fn.boundary.params.mapM (fun p => some (suppliedParam p)) = some ps := hp
  rw [mapParams] at same
  cases same
  dsimp only at tail
  split at tail
  · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

theorem supplied_signature {I : ChapterInput} {a : Prelude.Application} {s : Prelude.Specialization}
    {sig : EntrySig I.chapterSetting} (read : suppliedSignature I.chapterSetting some a s = some sig) :
    sig.fn = a.id ∧ sig.params = s.fn.boundary.params.map tagged ∧
      sig.ctx.params = sig.params.map (fun p => (p.1,p.2.1)) ∧
      ∀ p ∈ sig.params, (I.chapterSetting.referent p.2.1).isSome = p.2.2 := by
  unfold suppliedSignature at read
  obtain ⟨d, hd, eq⟩ := Option.bind_eq_some_iff.mp read
  have params := (supplied_params (I := I) hd).1
  have pair := zipped s.fn.boundary.params suppliedParam
    (fun x => (x.2.1, x.2.2, x.1.mode != .owned))
  change (s.fn.boundary.params.zip (s.fn.boundary.params.map suppliedParam)).map
    (fun x => (x.2.1, x.2.2, x.1.mode != .owned)) = s.fn.boundary.params.map tagged at pair
  have value : sig.params = s.fn.boundary.params.map tagged := by
    cases eq
    dsimp only
    rw [params]
    exact pair
  rw [value]
  refine ⟨by cases eq; rfl, rfl, ?_, ?_⟩
  · cases eq
    dsimp only
    rw [params]
    change _ = (s.fn.boundary.params.map tagged).map (fun p => (p.1,p.2.1))
    rw [List.map_map]
    rfl
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    rcases q with ⟨n,m,t⟩
    cases m <;> cases t <;> rfl

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance : DecidableEq Ty := Ty.decEq

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem readable_callable {b : Parts} {i : Modules.Inst} {m : Modules.ModId}
    {f : Modules.FileId} {d : Modules.DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    (read : callableAt b i m f d bodied tree = some c) (clean : c.unread = []) :
    c.name = b.name i ∧ c.inst = i ∧ c.bodied = bodied ∧
      ∀ x flag, (x, MT.unread flag) ∉ c.params := by
  unfold callableAt at read
  split at read
  · cases read
    refine ⟨rfl,rfl,rfl,?_⟩
    intro x flag mem
    dsimp only at clean
    simp only [List.map_eq_nil_iff, List.append_eq_nil_iff] at clean
    have no := clean.1.1
    split at no
    · contradiction
    · rename_i bad
      exact bad (List.any_eq_true.mpr ⟨_, List.mem_append_left _ mem, rfl⟩)
  · contradiction

theorem callable_source (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.callables) :
    let b := (project g p).built
    c.inst ∈ b.parts.instances ∧ c.name = b.parts.name c.inst ∧
    c.bodied = (Modules.definitionOf b.parts.raw c.inst.fn).isSome ∧
    ∀ x flag, (x, MT.unread flag) ∉ c.params := by
  rw [(parallelSource (projected ok).1).1] at mem ⊢
  have clean := (no_unread ok).1
  simp only [unreadData, Built.unread, List.append_eq_nil_iff] at clean
  have empty : (builtOf g p).unreadCallables = [] := clean.2.1.1.1.1.1.1
  have clear : c.unread = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro bad listed
    have there : bad ∈ (builtOf g p).unreadCallables :=
      List.mem_flatMap.mpr ⟨c, List.mem_append_left _ mem, List.mem_append_left _ listed⟩
    rw [empty] at there
    contradiction
  unfold builtOf assembledOf Built.binding calledOf at mem
  obtain ⟨i, inside, read⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m,f,d⟩, _, found⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨name, inst, bodied, typed⟩ := readable_callable found clear
  rw [inst]
  exact ⟨inside,name,bodied,typed⟩

private theorem named_readable (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.named) (host : ¬ (!c.supplied) = true) :
    ∀ x flag, (x, MT.unread flag) ∉ c.params := by
  rw [(parallelSource (projected ok).1).1] at mem
  have clean := (no_unread ok).1
  simp only [unreadData, Built.unread, List.append_eq_nil_iff] at clean
  have empty : (builtOf g p).unreadCallables = [] := clean.2.1.1.1.1.1.1
  have clear : c.unread = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro bad listed
    have there : bad ∈ (builtOf g p).unreadCallables :=
      List.mem_flatMap.mpr ⟨c, mem, List.mem_append_left _ listed⟩
    rw [empty] at there
    contradiction
  rcases named_declaration mem with ⟨_,_,_,_,_,_,_,made⟩ | ⟨x,rfl⟩
  · exact (readable_callable made clear).2.2.2
  · exact False.elim (host rfl)

theorem callable_referents (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.named) (host : ¬ (!c.supplied) = true)
    {sig : EntrySig ((reader g std).setting p)}
    (read : signatureOf (project g p).built (project g p).outer (project g p).input.chapterSetting some c = some sig) :
    ∀ q ∈ sig.params, (((reader g std).setting p).referent q.2.1).isSome = q.2.2 := by
  rw [(signature_params (I := (project g p).input) read).1]
  intro q h
  obtain ⟨⟨x,t⟩, member, rfl⟩ := List.mem_map.mp h
  cases t with
  | owned => rfl
  | ref k => cases k <;> rfl
  | unread flag => exact False.elim (named_readable ok mem host x flag member)

theorem declaration_referents (ok : (reader g std).Accepts p) {name : String}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    (read : (reader g std).declaration p name = some (sig,ty,written)) :
    ∀ q ∈ sig.params, (((reader g std).setting p).referent q.2.1).isSome = q.2.2 := by
  let r := project g p
  change declarationOf? r.built r.outer r.input.chapterSetting some name = _ at read
  unfold declarationOf? at read
  cases found : r.built.callable? name with
  | some c =>
    rw [found] at read
    dsimp only at read
    split at read
    · contradiction
    · obtain ⟨_, hs, tail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact callable_referents ok (List.mem_of_find?_eq_some found) (by assumption) hs
  | none =>
    rw [found] at read
    obtain ⟨⟨a,s⟩, _, tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, hs, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact (supplied_signature (I := r.input) hs).2.2.2

end Kernel.ReadProgram
