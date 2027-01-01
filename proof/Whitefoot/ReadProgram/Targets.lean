module

public import Whitefoot.ReadProgram.Signatures

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance : DecidableEq Ty := Ty.decEq

private theorem name_mem {xs : List ((String × Nat) × Prelude.CallName)}
    {key : String × Nat} {v : Prelude.CallName} (h : xs.lookup key = some v) : (key,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      exact List.mem_cons.mpr (.inl (Prod.ext (eq_of_beq eq) rfl))
    · exact List.mem_cons_of_mem _ (ih h)

theorem application_name {b : Parts} {cx : TCtx} {i : Modules.Inst} {pt : Nat} {c : Modules.CallW}
    {n : String} {a : Prelude.Application} {s : Prelude.Specialization}
    (read : applicationOf b cx i pt c n = some (a,s)) :
    a.name = n ∧ s.fn.name = a.id ∧
      ∃ raw, Prelude.specializationOf n a.types a.consts b.inv = some raw ∧
        s = { raw with fn := { raw.fn with name := a.id } } := by
  unfold applicationOf at read
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_,_⟩, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨raw, h, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨rfl, rfl, raw, h, rfl⟩

def Applied (b : Built) (a : Prelude.Application) (s : Prelude.Specialization) : Prop :=
  (∃ fs, a.id = b.parts.name ⟨.prel a.name, a.types.map (Ty.toTyRef 0) ++
    a.consts.map (CArg.toTyRef 0), fs⟩) ∧
  ∃ raw, Prelude.specializationOf a.name a.types a.consts b.parts.inv = some raw ∧
    s = { raw with fn := { raw.fn with name := a.id } }

theorem Applied.name {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (h : Applied b a s) : s.fn.name = a.id := by
  obtain ⟨_, _, rfl⟩ := h.2
  rfl

private theorem supplied_applied {b : Built} {n : String} {args : ClosedArgs}
    {a : Prelude.Application} {s : Prelude.Specialization}
    (h : suppliedAt b.parts n args = some (a,s)) : Applied b a s := by
  unfold suppliedAt at h
  obtain ⟨fs, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨raw, found, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨⟨fs, rfl⟩, raw, found, rfl⟩

private theorem bound_applied {b : Built} {t : FnTy} {a : Prelude.Application} {s : Prelude.Specialization}
    (h : boundCallee b t = some (some (.inl (a,s)))) : Applied b a s := by
  unfold boundCallee at h
  split at h
  · cases h
  split at h
  · obtain ⟨_, supplied, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact supplied_applied supplied
  · split at h
    · cases h
    · split at h <;> cases h

private theorem unit_application {b : Built} {u : Piece} {t : Option Tree} {call : OuterCall}
    (member : Sum.inl call ∈ unitCalls b u t) {a : Prelude.Application} {s : Prelude.Specialization}
    (hit : call.called = .inl (a,s)) : Applied b a s := by
  unfold unitCalls at member
  split at member
  · contradiction
  · split at member
    · contradiction
    · obtain ⟨⟨pt,c⟩, _, got⟩ := List.mem_filterMap.mp member
      dsimp only at got
      split at got <;> try contradiction
      · split at got
        · rename_i app eq
          cases got
          cases hit
          unfold applicationOf at eq
          obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨_,_⟩, _, eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨_,_⟩, _, eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨fs, _, eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨raw, found, eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          exact ⟨⟨fs, rfl⟩, raw, found, rfl⟩
        · cases got
      · split at got
        · contradiction
        · split at got <;> cases got
          contradiction
      all_goals first
        | cases got
        | (split at got
           · cases got
           · rename_i k hk
             cases got
             obtain ⟨_, _, bound⟩ := Option.bind_eq_some_iff.mp hk
             exact bound_applied (bound.trans (congrArg (fun z => some (some z)) hit))
           · cases got)

private theorem kept {α : Type} (test : α → List α → Bool) (xs : List α) (x : α)
    (mem : x ∈ xs.foldr (fun a as => if test a as then as else a :: as) []) : x ∈ xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.foldr_cons] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · rcases List.mem_cons.mp mem with eq | tail
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (ih tail)

theorem outer_application {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (member : (a,s) ∈ (outerOf b).apps) : Applied b a s := by
  simp only [outerOf] at member
  have named := kept (α := Prelude.Application × Prelude.Specialization)
    (fun x xs => xs.any (·.1.id == x.1.id)) _ (a,s) member
  obtain ⟨call, mem, found⟩ := List.mem_filterMap.mp named
  obtain ⟨x, mem, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨u,t⟩, _, inside⟩ := List.mem_flatMap.mp mem
  cases x <;> cases eq
  cases hit : call.called with
  | inr => rw [hit] at found; contradiction
  | inl pair =>
    rw [hit] at found
    cases found
    exact unit_application inside hit

variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem target_read (ok : (reader g std).Accepts p) :
    let r := project g p
    ((reader g std).params p).target = (rowInputs r.built r.outer (selectedOf r.built)).target := by
  let r := project g p
  have eq : r.code.base.params = r.calls.points.bodies.params r.built.relationInput.cells
      (rowInputs r.built r.outer (selectedOf r.built)) :=
    point_params (functions_read (calls_read ok)).2.1
  have same := congrArg RowParams.target eq
  exact same

theorem supplied_target (ok : (reader g std).Accepts p) {fn : String} {off : Nat} {t : CallTarget}
    {e : SourcePt} (found : ((reader g std).params p).target fn off = some t)
    (kind : t.kind = .supplied e) :
    let r := project g p
    ∃ i a s, (r.outer.names r.built).lookup (fn,off) = some (.supplied i) ∧
      r.outer.apps[i]? = some (a,s) ∧ Applied r.built a s ∧ t.name = a.id ∧
      t = Prelude.suppliedTarget r.built.relationInput.cells a i s.fn ∧ e = Prelude.suppliedPt i := by
  rw [target_read ok] at found
  let r := project g p
  cases key : (r.outer.names r.built).lookup (fn,off) with
  | none =>
    unfold rowInputs Prelude.linkedParams at found
    dsimp only at found
    unfold r at key
    rw [key] at found
    change (none : Option CallTarget) = some t at found
    cases found
  | some k =>
    unfold rowInputs Prelude.linkedParams at found
    dsimp only at found
    unfold r at key
    rw [key] at found
    cases k with
    | host => cases found; cases kind
    | hostInstance => cases found; cases kind
    | supplied i =>
      obtain ⟨_, _, ha, hf, _, same⟩ := Prelude.targetAtIndex_origin found
      simp only [List.getElem?_map] at ha hf
      cases app : (project g p).outer.apps[i]? with
      | none => rw [app] at ha; cases ha
      | some pair =>
        obtain ⟨a,s⟩ := pair
        rw [app] at ha hf
        cases ha
        cases hf
        subst same
        cases kind
        have applied : Applied r.built a s := by
          apply outer_application
          rw [← (parallelSource (projected ok).1).2.1]
          exact List.mem_of_getElem? app
        exact ⟨i,a,s,key,app,applied,applied.name,rfl,rfl⟩

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance : DecidableEq Ty := Ty.decEq

private theorem host_origin {o : Outer} {b : Built} {fn : String} {off : Nat}
    {key : Prelude.CallName} (found : (o.names b).lookup (fn,off) = some key) :
    (∃ i, key = .supplied i) ∨
    ∃ c ∈ o.calls, ∃ h f, c.caller = fn ∧ c.offset = off ∧ c.called = .inr h ∧
      b.hostFn h = some f ∧ key = .host f (endsExecution b.parts.raw h.inst.fn) := by
  obtain ⟨c, mem, entry⟩ := List.mem_filterMap.mp (name_mem found)
  cases eq : c.called with
  | inl app =>
    rw [eq] at entry
    obtain ⟨i, _, same⟩ := Option.map_eq_some_iff.mp entry
    exact .inl ⟨i,(congrArg Prod.snd same).symm⟩
  | inr h =>
    rw [eq] at entry
    obtain ⟨f, hf, same⟩ := Option.map_eq_some_iff.mp entry
    obtain ⟨pair, k⟩ := Prod.mk.inj same
    exact .inr ⟨c,mem,h,f,(Prod.mk.inj pair).1,(Prod.mk.inj pair).2,eq,hf,k.symm⟩

theorem host_target {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) {caller : String} {off : Nat} {t : CallTarget}
    {fn : String} {writes : List String} {ends : Bool}
    (found : ((reader g std).params p).target caller off = some t)
    (kind : t.kind = .host fn writes ends) :
    let r := project g p
    ∃ c ∈ r.outer.calls, ∃ h f, c.caller = caller ∧ c.offset = off ∧ c.called = .inr h ∧
      r.built.hostFn h = some f ∧ t = Prelude.hostTarget r.built.relationInput.cells f ends ∧
      fn = t.name ∧ t.closes = false ∧ writes = (f.boundary.row.filter (·.cat == .writes)).map (·.root) := by
  rw [target_read ok] at found
  unfold rowInputs Prelude.linkedParams at found
  dsimp only at found
  cases key : ((project g p).outer.names (project g p).built).lookup (caller,off) with
  | none =>
    rw [key] at found
    change (none : Option CallTarget) = some t at found
    cases found
  | some k =>
    rw [key] at found
    rcases host_origin key with ⟨i,rfl⟩ | ⟨c,mem,h,f,caller',off',hit,hf,rfl⟩
    · obtain ⟨_, _, _, _, _, same⟩ := Prelude.targetAtIndex_origin found
      subst same
      cases kind
    · cases found
      cases kind
      exact ⟨c,mem,h,f,caller',off',hit,hf,rfl,rfl,rfl,rfl⟩

end Kernel.ReadProgram

namespace Kernel.ReadProgram
attribute [local irreducible] project

private theorem instantiated {a : Prelude.Application} {s : Prelude.Specialization} {inv : Inventory}
    (read : Prelude.specializationOf a.name a.types a.consts inv = some s) :
    s.fn.body = none ∧ s.contract.params = s.fn.boundary.params.map (·.name) ∧
    s.fn.boundary.supplied = true ∧
      s.fn.boundary.row.all (fun e => s.fn.boundary.params.any fun p =>
        p.name == e.root && p.mode != .owned) = true := by
  unfold Prelude.specializationOf at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  unfold Prelude.Function.instantiate Prelude.Function.instantiateIn at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  split at read
  · obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, valid, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    unfold guard at valid
    split at valid
    · exact ⟨rfl,rfl,rfl, by assumption⟩
    · contradiction
  · contradiction

theorem applied_boundary {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) :
    s.fn.boundary.supplied = true ∧
      s.fn.boundary.row.all (fun e => s.fn.boundary.params.any fun p =>
        p.name == e.root && p.mode != .owned) = true := by
  obtain ⟨raw, found, rfl⟩ := applied.2
  have same := instantiated (a := a) (s := raw) found
  exact same.2.2

theorem applied_body {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) : s.fn.body = none := by
  obtain ⟨raw, found, rfl⟩ := applied.2
  exact (instantiated (a := a) (s := raw) found).1

theorem applied_names {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (applied : Applied b a s) : s.contract.params = s.fn.boundary.params.map (·.name) := by
  obtain ⟨raw, found, rfl⟩ := applied.2
  exact (instantiated (a := a) (s := raw) found).2.1

private theorem own_supplied {b : Built} {o : Outer} {I : ChapterInput} {name : String} {c : Callable}
    {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT} (found : b.callable? name = some c)
    (read : declarationOf? b o I.chapterSetting some name = some (sig,ty,written)) :
    sig.fn = name ∧ sig.ctx.supplied = true ∧ sig.ctx.results.map Prod.snd = [ty] ∧
      sig.ctx.params = sig.params.map (fun p => (p.1,p.2.1)) := by
  unfold declarationOf? at read
  rw [found] at read
  dsimp only at read
  split at read
  · contradiction
  · rename_i host
    obtain ⟨sig, hs, tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, eq, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases tail
    have n : c.name = name := by simpa using List.find?_some found
    obtain ⟨d, hd, ctx, _⟩ := signature_context hs
    obtain ⟨params, supplied, _, result, results⟩ := declared_params (I := I) hd
    have sigparams := (signature_params (I := I) hs).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold signatureOf at hs
      rw [hd] at hs
      cases hs
      exact n
    · rw [ctx, supplied]; simpa using host
    · rw [ctx, results, result]; rfl
    · rw [ctx, params, sigparams]
      change c.params = (c.params.map marked).map (fun p => (p.1,p.2.1))
      rw [List.map_map]
      exact (List.map_id _).symm

private theorem applied_supplied {b : Built} {o : Outer} {I : ChapterInput} {name : String}
    {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT} (missing : b.callable? name = none)
    (used : ∀ a s, o.app? name = some (a,s) → Applied b a s)
    (read : declarationOf? b o I.chapterSetting some name = some (sig,ty,written)) :
    sig.fn = name ∧ sig.ctx.supplied = true ∧ sig.ctx.results.map Prod.snd = [ty] ∧
      sig.ctx.params = sig.params.map (fun p => (p.1,p.2.1)) := by
  unfold declarationOf? at read
  rw [missing] at read
  obtain ⟨⟨a,s⟩, app, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨d, hd, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, hs, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have n : a.id = name := by simpa using List.find?_some app
  have applied := used a s app
  obtain ⟨_, supplied, results, _⟩ := supplied_params (I := I) hd
  obtain ⟨fn, _, types, _⟩ := supplied_signature (I := I) hs
  refine ⟨fn.trans n, ?_, ?_, types⟩ <;> unfold suppliedSignature at hs <;>
    rw [hd] at hs <;> cases hs
  · exact supplied.trans (applied_boundary applied).1
  · exact congrArg (List.map Prod.snd) results

/-- An application that a call or a binding names is one of its function. -/
theorem accepted_application {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) {name : String} {a : Prelude.Application} {s : Prelude.Specialization}
    (app : (project g p).outer.app? name = some (a,s)) : Applied (project g p).built a s := by
  have src := parallelSource (projected ok).1
  have listed : (a,s) ∈ (project g p).outer.apps ++ (project g p).outer.bound := List.mem_of_find?_eq_some app
  rw [src.2.1] at listed
  rcases List.mem_append.mp listed with called | bound
  · exact outer_application called
  · rw [outerOf_bound, src.1, builtOf_supplied] at bound
    unfold suppliedBy at bound
    obtain ⟨⟨_,_⟩, _, got⟩ := List.mem_filterMap.mp (oneOfEach_mem bound)
    rw [src.1]
    exact supplied_applied got

theorem declaration_supplied {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) {name : String} {sig : EntrySig ((reader g std).setting p)}
    {ty : ((reader g std).setting p).Ty} {written : List ((reader g std).setting p).Ty}
    (read : (reader g std).declaration p name = some (sig,ty,written)) :
    sig.fn = name ∧ sig.ctx.supplied = true ∧ sig.ctx.results.map Prod.snd = [ty] ∧
      sig.ctx.params = sig.params.map (fun p => (p.1,p.2.1)) := by
  let r := project g p
  change declarationOf? r.built r.outer r.input.chapterSetting some name = _ at read
  cases found : r.built.callable? name with
  | some c => exact own_supplied (I := r.input) found read
  | none => exact applied_supplied (I := r.input) found (fun _ _ app => accepted_application ok app) read

end Kernel.ReadProgram
