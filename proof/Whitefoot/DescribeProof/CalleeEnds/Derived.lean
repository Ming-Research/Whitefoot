module

public import Whitefoot.DescribeProof.CalleeEnds.Available
public import Whitefoot.StateProof.CarriedOwed
public import Whitefoot.StateProof.Exit

/-!
# The guarantees in the callee's return frame (part L8, #2189)

The call checks each clause in the context with its own result type.
Use that context for formation. Neither the exit state nor the return
frame depends on the context stored on the entry signature.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof FormsProof ClauseReads

variable {σ : StateSetting}

theorem signature_names {sig : EntrySig σ} (formed : sig.formed = true) :
    sig.contract.params = sig.params.map (·.1) ∧ (sig.contract.result :: sig.contract.params).Nodup := by
  unfold EntrySig.formed at formed
  simp only [Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, names⟩, unique⟩, apart⟩, _⟩, _⟩, _⟩ := formed
  have eq := beq_iff_eq.1 names
  refine ⟨eq.symm, ?_⟩
  rw [← eq, List.nodup_cons]
  exact ⟨by simpa using apart, (List.nodup_append.1 (of_decide_eq_true unique)).1⟩

theorem derived (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) {sig : EntrySig σ} (formed : sig.formed = true) {info : CallInfo σ}
    (shape : ReturnShape info) (contract : info.contract = sig.contract)
    (ctx : info.ctx.params = sig.params.map (fun p => (p.1, p.2.1)))
    (apart : RouteNamesApart σ info.contract)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    {st : State σ} {r : String} {a : ArrivalAt σ} {v : SValuation}
    (record : ExitRecord sig st) (read : st.readsVal r = true)
    (cover : CoversUnder σ st a v) (kept : EntryKept σ sig st a v) (fold : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true →
      (a.entry.get? ⟨.constant x, []⟩).isSome = true ∧ (a.store.get? ⟨.constant x, []⟩).isSome = true)
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {act : ActId}
    (frame : ExitReturnFrame σ sig st r a v params result) (atEntry : ParametersAtEntry act params)
    (ty : result.ty = info.resultTy) (value : ∃ w, result.held = .owned w)
    (values : ∀ e ∈ params, σ.referent e.ty = none → ∃ w, e.held = .owned w)
    (there : ∀ e ∈ params, info.readsThrough e.name → (σ.referent e.ty).isSome = true →
      ∀ early, PassedThere σ a.entry a.store a.history early e)
    {ex : ExitInfo} {number : Route → Option Nat}
    (numbers : ∀ rt, number rt = (σ.variants info.resultTy).bind (indexIn rt.variant))
    (tags : ∀ ns, ex.mayHold = some ns → ∃ w n, result.held = .owned w ∧ w.tag? = some n ∧ n ∈ ns)
    (proved : ExitDerived sig derives (exitState sig st r)
      (owedAtExit sig.contract ex false number ++ invariantsOwedAtExit info))
    (valid : ∀ o ∈ owedAtExit sig.contract ex false number ++ invariantsOwedAtExit info,
      ∀ t ∈ o.rootReads, ∀ x early, t.throughParameter? = some (x, early) → x ∈ sig.params.map (·.1) →
      (∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x) →
      info.readsThrough x → ∀ p held, a.place x = some p → a.entry.get? p = some held → (∀ w, held ≠ .owned w) →
        σ.refValid a.history (.binding act (entryName x)) = true ∧
          ∀ q formed, held = .ref q formed → ((if early then a.entry else a.store).get? q).isSome = true) :
    PostconditionsAtReturn σ info (returnFrame σ params result a.entry a.store a.history) ∧
      InvariantsAtReturn σ info (returnFrame σ params result a.entry a.store a.history) := by
  obtain ⟨names, unique⟩ := signature_names formed
  have keys : info.contract.params = info.ctx.params.map (·.1) := by
    rw [contract, names, ctx, List.map_map]
    rfl
  have types := frame.1.trans ctx.symm
  have distinct : (info.contract.result :: params.map (·.name)).Nodup := by
    have eq := congrArg (List.map Prod.fst) frame.1
    simp only [List.map_map] at eq
    rw [contract, show params.map (·.name) = sig.contract.params from eq.trans names.symm]
    exact unique
  have fits : ∀ o i rt, exitRoute sig.contract o = some (i, rt) → RouteFits σ sig.contract result.ty rt := by
    rw [← contract, ty]
    exact fun _ _ _ => exit_route_fits shape.clauses apart keys
  have both : ∀ o ∈ owedAtExit sig.contract ex false number ++ invariantsOwedAtExit info,
      exitReads σ sig.contract (returnFrame σ params result a.entry a.store a.history) o = true ∧
      ExitSources σ sig st r v (returnFrame σ params result a.entry a.store a.history) o := by
    intro o ho
    have owed : OwedReads info o := by
      rcases List.mem_append.1 ho with post | inv
      · rw [← contract] at post
        exact owed_reads laws plain shape post (route_fresh shape.clauses apart keys)
      · exact owed_invariant_reads laws plain shape inv
    have named := owed.exit_named laws keys (contract.symm ▸ (List.nodup_cons.1 unique).2) types frame.2.2.1 stand
    rw [contract] at named
    refine ⟨exitReads_of laws names unique frame atEntry named (fits o) (fun t ht x early sel =>
      valid o ho t ht x early sel (names ▸ (named.through t ht x early sel).1)),
      exitSources_of laws formed record read (names ▸ unique) frame.2.2.2.2.2.1 cover ?_ ?_ ?_ ?_⟩
    · intro i rt route
      obtain ⟨e, he, eq⟩ := route_of_exit route
      rw [← contract] at he
      refine ⟨ExitProof.route_distinct (route_formed shape.clauses he eq), fun b hb => ?_⟩
      obtain ⟨⟨n, t⟩, h⟩ := Option.isSome_iff_exists.1 ((fits o i rt route).fields b hb)
      exact ⟨n, t, h⟩
    · intro i rt route b hb
      rw [← names]
      exact ((fits o i rt route).fresh b hb).2.1
    · intro u hu sel
      obtain ⟨t, mem, ref⟩ := ((owed.uses u hu).2 sel).1
      rw [ctx] at mem
      obtain ⟨⟨x, t', flag⟩, hp, eq⟩ := List.mem_map.1 mem
      change (x, t') = (u.root, t) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have yes : flag = true := ((params_apart formed).2.2 _ hp).2.symm.trans ref
      exact ⟨_, yes ▸ hp⟩
    · rw [← contract]
      exact owed.available laws types distinct (frame.2.2.2.1.trans (congrArg Contract.result contract.symm))
        value (fun x h => (stand x h).2) values there
  refine ⟨exitDerivedGivesReturn σ derives { sig with ctx := info.returnCtx } info ex number st r a v params result
    sound laws record.wf read contract names unique ?_ proved
    (fun o h => (both o (List.mem_append_left _ h)).1) (fun o h => (both o (List.mem_append_left _ h)).2)
    fold cover kept frame ?_ ?_ tags,
    exitDerivedGivesInvariants σ derives sig info st r a v params result sound laws record.wf read names unique
      (fun o h => proved.ordinary (List.mem_append_right _ h) (by
        obtain ⟨⟨s, i⟩, _, rfl⟩ := List.mem_map.mp h
        intro _purpose
        rfl)) (fun o h => (both o (List.mem_append_right _ h)).1)
      (fun o h => (both o (List.mem_append_right _ h)).2) fold cover kept frame⟩
  · intro e he rt route
    change e ∈ sig.contract.ensures at he
    rw [← contract] at he
    have clauses := shape.clauses
    simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at clauses
    have h := clauses.1 e he
    simp only [Ensures.formedForMap, route, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h
  · intro e he rt route
    change e ∈ sig.contract.ensures at he
    rw [← contract] at he
    obtain ⟨vs, n, variants, index⟩ := (route_fits shape.clauses apart keys he route).variant
    rw [numbers, variants, Option.bind_some, index]
    rfl
  · intro rt n h
    rw [numbers] at h
    rw [ty]
    exact Option.bind_eq_some_iff.1 h

end Kernel.DescribeProof.CalleeEnds
