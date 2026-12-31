module

public import Whitefoot.DescribeProof.CalleeEnds.Routes
public import Whitefoot.DescribeProof.CalleeEnds.ExitSources

/-!
# Availability of the reads of an exit (part L8, #2189)

A routed clause reads in a frame extended with the selected fields.
Its parameters still name the entries of the return frame, and the new
names all hold owned values. The same argument then gives availability
for each read of a parameter in either frame.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof ExitProof ClauseReads

variable {σ : StateSetting} {info : CallInfo σ} {o : Obligation}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {a : ArrivalAt σ}

/-- The frame in which the obligation is evaluated. -/
private theorem frame_roots {c : Contract} {f g : RelFrame σ.toRelSetting}
    (which : (exitRoute c o = none ∧ g = f) ∨
      ∃ i rt, exitRoute c o = some (i, rt) ∧ payloadFrame σ f c.result rt = some g) :
    g.entry = f.entry ∧ g.now = f.now ∧ g.history = f.history ∧ g.bound = f.bound ∧
    (∀ x e, f.lookup x = some e → g.lookup x = some e) ∧
    (∀ x e, g.lookup x = some e → e ∈ f.roots ∨ ∃ w, e.held = .owned w) ∧
    (∀ i rt, exitRoute c o = some (i, rt) → ∀ b ∈ rt.binds, ∃ e, g.lookup b.bound = some e) := by
  rcases which with ⟨none_, rfl⟩ | ⟨i, rt, routed, made⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl (List.mem_of_find?_eq_some h),
      fun _ _ h => by rw [none_] at h; cases h⟩
  obtain ⟨e, fields, _, _, rfl, all, each⟩ := payloadFrame_spec made
  refine ⟨rfl, rfl, rfl, rfl, fun x r look => ?_, fun x r look => ?_, fun j t h b hb => ?_⟩
  · refine (find?_append_none fields f.roots (·.name == x) ?_).trans look
    intro fe mem
    obtain ⟨b, _, name, _, _, _, _, _, _, _, free, _⟩ := each fe mem
    apply beq_eq_false_iff_ne.2
    intro eq
    rw [← name, eq, look] at free
    cases free
  · rcases List.mem_append.1 (List.mem_of_find?_eq_some look) with mem | mem
    · obtain ⟨_, _, _, _, _, w, _, _, held, _⟩ := each r mem
      exact .inr ⟨w, held⟩
    · exact .inl mem
  · rw [routed] at h
    cases h
    obtain ⟨fe, mem, name, _⟩ := all b hb
    change ∃ r, (fields ++ f.roots).find? (·.name == b.bound) = some r
    cases found : (fields ++ f.roots).find? (·.name == b.bound) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have off := List.find?_eq_none.1 found fe (List.mem_append_left _ mem)
      simp [name] at off

theorem OwedReads.available (laws : StateLaws σ) (owed : OwedReads info o)
    (names : params.map (fun e => (e.name, e.ty)) = info.ctx.params)
    (unique : (info.contract.result :: params.map (·.name)).Nodup)
    (named : result.name = info.contract.result) (value : ∃ w, result.held = .owned w)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (values : ∀ e ∈ params, σ.referent e.ty = none → ∃ w, e.held = .owned w)
    (there : ∀ e ∈ params, info.readsThrough e.name → (σ.referent e.ty).isSome = true →
      ∀ early, PassedThere σ a.entry a.store a.history early e)
    (g : RelFrame σ.toRelSetting)
    (which : (exitRoute info.contract o = none ∧ g = returnFrame σ params result a.entry a.store a.history) ∨
      ∃ i rt, exitRoute info.contract o = some (i, rt) ∧
        payloadFrame σ (returnFrame σ params result a.entry a.store a.history) info.contract.result rt = some g)
    (u : ReadUse) (hu : u ∈ o.readUses) : u.available σ g := by
  obtain ⟨entry, now, history, bound, keep, roots, binder⟩ := frame_roots (σ := σ) which
  have distinct : ((result :: params).map (·.name)).Nodup := by rwa [List.map_cons, named]
  have found : ∀ e ∈ result :: params, g.lookup e.name = some e :=
    fun e he => keep _ _ (FormsProof.lookup_named distinct he)
  have param : ∀ x ty, (x, ty) ∈ info.ctx.params → ∃ e ∈ params, e.name = x ∧ e.ty = ty := by
    intro x ty h
    rw [← names] at h
    obtain ⟨e, he, eq⟩ := List.mem_map.1 h
    exact ⟨e, he, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩
  obtain ⟨begins, through⟩ := owed.uses u hu
  cases sel : u.selection with
  | none =>
    unfold ReadUse.available
    rw [sel]
    refine ⟨holds_root (σ := σ) bound ?_, fun e he plain => ?_⟩
    · rcases begins with ⟨i, rt, route, b, hb, eq⟩ | eq | ⟨ty, mem⟩ | constant
      · rw [← eq]
        exact .inl (binder i rt route b hb)
      · rw [eq, ← named]
        exact .inl ⟨result, found result List.mem_cons_self⟩
      · obtain ⟨e, he, eq, _⟩ := param _ _ mem
        rw [← eq]
        exact .inl ⟨e, found e (List.mem_cons_of_mem _ he)⟩
      · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 constant
        exact .inr ⟨ty, k, hk, by rw [now]; exact stand _ constant⟩
    · rcases roots _ e he with mem | owned
      · rcases List.mem_cons.1 mem with rfl | hp
        · exact value
        · exact values e hp plain
      · exact owned
  | some early =>
    obtain ⟨⟨ty, hp, refers⟩, reads⟩ := through (by rw [sel]; rfl)
    obtain ⟨e, he, eq, rfl⟩ := param _ _ hp
    have look := found e (List.mem_cons_of_mem _ he)
    rw [eq] at look
    have passed : PassedThere σ g.entry g.now g.history early e := by
      rw [entry, now, history]
      exact there e he (eq.symm ▸ reads) refers early
    obtain ⟨valid, rty, hr, held⟩ := passed
    rcases held with ⟨p, ks, w, held, content, typed⟩ | ⟨b, es, ks, held, distinct, covered, elements, counted⟩
    · exact available_place laws sel look valid hr held content typed
    · exact available_range laws sel look valid hr held distinct covered elements counted

end Kernel.DescribeProof.CalleeEnds
