module

public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.ReadMap.Source
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Exit

/-!
# The type invariants a call and an exit owe hold where they are assumed

`CallDerivedGivesInvariants` and `ExitDerivedGivesInvariants`: what a call
derives for its callee's parameters holds in the callee's entry frame, and
what an exit derives for its result and its written references holds in the
frame of the return.

At a call the obligation is a clause over the invariant's binder with two
substitutions made, the parameter for the binder and the arguments for the
parameters. Part L7's `stated_call` undoes the second for a clause over the
parameters and the constants (`StatedOver`). Formation gives that form of the
clause over its binder, where its type declares it, and the first substitution
keeps it (`statedOver_subst`), whatever the size of the clause it makes. An
exit owes a type invariant as it owes an unrouted postcondition, in the exit's
view, which describes the frame of the return (`exitView_modelsUnder`), with the
counts its arguments kept.
-/

@[expose] public section


namespace Kernel
namespace CarriedOwed

open RelSubst ReadMapProof StateProof

/-! ## A substitution keeps a clause without an entry former -/

theorem over_pair {P P' : Prop} {l l' : List String} {Q : String → Prop} (h : P ∧ ∀ w ∈ l, Q w)
    (h' : P' ∧ ∀ w ∈ l', Q w) : (P ∧ P') ∧ ∀ w ∈ l ++ l', Q w :=
  ⟨⟨h.1, h'.1⟩, fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h'.2 w)⟩

mutual
theorem over_map {φ : String → Term} {Q : String → Prop} : ∀ t : Term, NoEntry t →
    (∀ y ∈ Frames.occ t, NoEntry (φ y) ∧ ∀ w ∈ Frames.occ (φ y), Q w) →
      NoEntry (mapT φ t) ∧ ∀ w ∈ Frames.occ (mapT φ t), Q w
  | .lit .., _, _ => ⟨trivial, fun w hw => by simp [mapT, Frames.occ] at hw⟩
  | .flt .., _, _ => ⟨trivial, fun w hw => by simp [mapT, Frames.occ] at hw⟩
  | .name y, _, h => h y (List.mem_singleton.2 rfl)
  | .entry _, hs, _ => False.elim hs
  | .field t _, hs, h => over_map t hs h
  | .payload t _ _, hs, h => over_map t hs h
  | .deref t, hs, h => over_map t hs h
  | .measure t _, hs, h => over_map t hs h
  | .row _ _ args, hs, h => over_maps args hs h
  | .index a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .add a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .sub a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .mul a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))

theorem over_maps {φ : String → Term} {Q : String → Prop} : ∀ ts : Terms, NoEntryTs ts →
    (∀ y ∈ Frames.occs ts, NoEntry (φ y) ∧ ∀ w ∈ Frames.occ (φ y), Q w) →
      NoEntryTs (mapTs φ ts) ∧ ∀ w ∈ Frames.occs (mapTs φ ts), Q w
  | .nil, _, _ => ⟨trivial, fun w hw => by simp [mapTs, Frames.occs] at hw⟩
  | .cons t r, hs, h => over_pair (over_map t hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_maps r hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
end

theorem relOver_map {φ : String → Term} {Q : String → Prop} : ∀ R : Rel, RelNoEntry R →
    (∀ y ∈ relNames R, NoEntry (φ y) ∧ ∀ w ∈ Frames.occ (φ y), Q w) →
      RelNoEntry (mapR φ R) ∧ ∀ w ∈ relNames (mapR φ R), Q w
  | .truth1 _ a, hs, h => relOver_map a hs h
  | .truth2 _ a b, hs, h => over_pair (relOver_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (relOver_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .paired a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .cmp _ a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .defined _ a b, hs, h => over_pair (over_map a hs.1 fun y hy => h y (List.mem_append.2 (Or.inl hy)))
      (over_map b hs.2 fun y hy => h y (List.mem_append.2 (Or.inr hy)))
  | .isV t _ _, hs, h => over_map t hs h
  | .unchanged _, hs, _ => False.elim hs
  | .bare t, hs, h => over_map t hs h

/-- What a substitution reads for a name of the clause, after the clause's own
bound variables `V` are renamed to `V'`. -/
theorem over_comp {m : List (String × Term)} {U V V' : List String} {ren : List (String × Term)}
    {used : List String} {Ok Ok' : String → Prop}
    (hm : ∀ y, Ok y → NoEntry (img m y) ∧ ∀ w ∈ Frames.occ (img m y), Ok' w)
    (h : Renamed (avoidOf m) U V V' ren used) {y : String} (hy : y ∈ V ∨ Ok y) :
    NoEntry (comp m ren y) ∧ ∀ w ∈ Frames.occ (comp m ren y), w ∈ V' ∨ Ok' w := by
  by_cases hyV : y ∈ V
  · obtain ⟨v, h1, h2, -⟩ := h.into y hyV
    have hv : comp m ren y = .name v := by
      simp only [comp, h1]
      exact img_none (lookup_none_of (fun hk => (h.apart v h2).1 (List.mem_append.2 (Or.inl hk))))
    rw [hv]
    exact ⟨trivial, fun w hw => Or.inl (by rw [List.mem_singleton.1 hw]; exact h2)⟩
  · have hc : comp m ren y = img m y := by
      simp only [comp, h.keep y hyV]
      rfl
    rw [hc]
    obtain ⟨h1, h2⟩ := hm y (hy.resolve_left hyV)
    exact ⟨h1, fun w hw => Or.inr (h2 w hw)⟩

theorem bounds_subst {m : List (String × Term)} {Ok Ok' : String → Prop}
    (hm : ∀ y, Ok y → NoEntry (img m y) ∧ ∀ w ∈ Frames.occ (img m y), Ok' w) (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String),
      (∀ b ∈ bs, b ∈ c.binders) → BoundsIn Ok NoEntry V bs →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used →
      BoundsIn Ok' NoEntry V' ((renameBinders (avoidOf m) ren used bs).1.map (substB m))
  | [], _, _, _, _, _, _, _ => trivial
  | b :: bs, V, V', ren, used, hsub, hs, h => by
    obtain ⟨h', -⟩ := h.step (fun w hw => used_avoid hw) (used_var (hsub b List.mem_cons_self))
    have h1 := bounds_subst hm c bs _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) hs.2 h'
    rw [renameBinders_cons]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · show NoEntry ((b.lo.substMany ren).substMany m) ∧
        ∀ y ∈ Frames.occ ((b.lo.substMany ren).substMany m), y ∈ V' ∨ Ok' y
      rw [subst_subst]
      exact over_map b.lo hs.1.1.1 (fun y hy => over_comp hm h (hs.1.1.2 y hy))
    · show NoEntry ((b.hi.substMany ren).substMany m) ∧
        ∀ y ∈ Frames.occ ((b.hi.substMany ren).substMany m), y ∈ V' ∨ Ok' y
      rw [subst_subst]
      exact over_map b.hi hs.1.2.1 (fun y hy => over_comp hm h (hs.1.2.2 y hy))

/-- A substitution that reads each name of a clause as a term without an entry
former, over names `Ok'` admits, gives a clause over those names. -/
theorem statedOver_subst {m : List (String × Term)} {Ok Ok' : String → Prop}
    (hm : ∀ y, Ok y → NoEntry (img m y) ∧ ∀ w ∈ Frames.occ (img m y), Ok' w) :
    ∀ s : Stated, StatedOver Ok s → StatedOver Ok' (s.substMany m)
  | .rel r, h => by
    show RelNoEntry (r.substMany m) ∧ ∀ y ∈ relNames (r.substMany m), Ok' y
    rw [substR_eq_map]
    exact relOver_map r h.1 (fun y hy => hm y (h.2 y hy))
  | .range c, h => by
    show BoundsIn Ok' NoEntry [] (callerClause m c).binders ∧
      ∀ g ∈ (callerClause m c).guards ++ (callerClause m c).concl,
        RelNoEntry g ∧ ∀ y ∈ relNames g, y ∈ (callerClause m c).binders.map (·.var) ∨ Ok' y
    have h1 := bounds_subst hm c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb) h.1
      (Renamed.start _ _)
    obtain ⟨used', h2⟩ := renamed_binders c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb)
      (Renamed.start (avoidOf m) _)
    rw [callerClause_binders, callerClause_guards, callerClause_concl, substB_var]
    refine ⟨h1, fun g hg => ?_⟩
    have h3 := h2.congr (W := c.binders.map (·.var))
      (W' := (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).1.map (·.var))
      (fun x => by simp) (fun x => by simp)
    rw [← List.map_append] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h4, h5⟩ := h.2 g0 hg0
    exact relOver_map g0 h4 (fun y hy => over_comp hm h3 (h5 y hy))

end CarriedOwed

open CarriedOwed RelSubst StateProof ExitProof

/-! ## The two theorems -/

theorem any_holds {A : Type} {p : A → Bool} : ∀ {o : Option A}, o.any p = true → ∃ a, p a = true
  | some a, h => ⟨a, h⟩
  | none, h => by simp at h

theorem callDerivedGivesInvariants : CallDerivedGivesInvariants := by
  intro σ D st sig args caller a hmeas hf hD hder hmod hargs x c hm ty isRef hp
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hB⟩, hN⟩, hnd⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hnames : sig.params.map (·.1) = sig.contract.params := beq_iff_eq.1 hN
  have hnd' : (sig.params.map (·.1)).Nodup := by
    have h' := hnd
    try simp only [decide_eq_true_eq] at h'
    exact (List.nodup_append.1 h').1
  have hc := hB (x, c, .requirement) hm
  simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at hc
  obtain ⟨⟨y, ty', r⟩, -, hc⟩ := hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨bt, hform⟩ := any_holds hc.2
  have hformed : statedFailure σ.toRelSetting
      { ({ sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) } : PlaceCtx σ.toRelSetting) with
        binder := some ((σ.carriedClause c).1, bt) } .typeInvariant (σ.carriedClause c).2 = none :=
    Option.isNone_iff_eq_none.1 hform
  have hin : (σ.carriedClause c).2.substMany
      [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)] ∈ entryInvariants σ sig := by
    refine List.mem_map.2 ⟨(x, c, .requirement), List.mem_filter.2 ⟨hm, rfl⟩, ?_⟩
    dsimp only
    rw [any_ref_eq sig.params x ty isRef hnd' hp]
    intro _ _ _
    rfl
  obtain ⟨i, hi⟩ := mem_zipIdx _ 0 _ hin
  have hown : Obligation.holds .typeInvariant i (((σ.carriedClause c).2.substMany
      [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)]).substMany
        (sig.contract.params.zip args)) none ∈ invariantsOwedAtCall σ sig args :=
    List.mem_map.2 ⟨_, hi, rfl⟩
  have hcaller : Holds σ.toRelSetting caller (((σ.carriedClause c).2.substMany
      [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)]).substMany
        (sig.contract.params.zip args)) := hD st _ caller (hder _ hown) hmod
  refine stated_call (.of_setting hmeas _) hargs _ ?_ hcaller
  refine statedOver_subst (Ok := fun y => y = (σ.carriedClause c).1 ∨ (σ.constant y).isSome = true) ?_ _
    (statedOver_of_formed inv_ne_post (fun B y h => rootTy_binder (q0 := ((σ.carriedClause c).1, bt)) rfl h) _ hformed)
  intro y hy
  have hx : x ∈ sig.contract.params := by
    rw [← hnames]
    exact List.mem_map.2 ⟨(x, ty, isRef), hp, rfl⟩
  by_cases hyb : y = (σ.carriedClause c).1
  · have himg : img [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)] y =
        if isRef then Term.deref (.name x) else .name x := by
      refine img_some ?_
      rw [hyb]
      exact lookup_cons_eq
    rw [himg]
    cases isRef with
    | false => exact ⟨trivial, fun w hw => Or.inl (by rw [List.mem_singleton.1 hw]; exact hx)⟩
    | true => exact ⟨trivial, fun w hw => Or.inl (by rw [List.mem_singleton.1 hw]; exact hx)⟩
  · have himg : img [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)] y = .name y := by
      refine img_none ?_
      rw [lookup_cons_ne hyb]
      rfl
    rw [himg]
    exact ⟨trivial, fun w hw => Or.inr (by rw [List.mem_singleton.1 hw]; exact Or.resolve_left hy hyb)⟩

theorem exitDerivedGivesInvariants : ExitDerivedGivesInvariants := by
  intro σ derives sig info st r a v params result hsound hl hw hrv hinfo hformed hcp hnd hder hsrc hfold hcov hkept hret
  have hnd' : (sig.contract.result :: sig.params.map (·.1)).Nodup := by
    rw [← hcp]
    exact hnd
  obtain ⟨V0, R0, hshape⟩ := exitView_shape sig st r hret.2.2.2.2.2.1 hnd'
  have hmod := exitView_modelsUnder hl hw hrv hcov hkept hret hshape
  have hkeep := view_keepsExit hw (view_inv hl hw hrv hshape "") v
  have sources : ∀ i s, Obligation.holds .typeInvariant i s none ∈ invariantsOwedAtExit info →
      ExitFrameSources σ sig.contract (exitView sig st r) (viewValuation st (exitView sig st r) v)
        (returnFrame σ params result a.entry a.store a.history) s.readUses := fun i s ho =>
    hsrc _ ho _ _ hkeep.1 hkeep.2.1 hkeep.2.2 hmod (Or.inl ⟨rfl, rfl⟩)
  -- Each clause holds under a history that has the counted arguments valid.
  have holds : ∀ h, CountHistory σ sig.contract (returnFrame σ params result a.entry a.store a.history) h →
      ∀ i s, Obligation.holds .typeInvariant i s none ∈ invariantsOwedAtExit info →
        Holds σ.toRelSetting { returnFrame σ params result a.entry a.store a.history with history := h } s :=
    fun h revalidated i s ho => hsound (exitView sig st r) _ _ _ (hder _ ho)
      (exitView_modelsUnder (a := { a with history := h }) hl hw hrv (covers_history hw hcov h) hkept hret hshape)
      (sources_counted hl revalidated (sources i s ho)) (constantsInStore_stores hfold rfl rfl)
  refine ⟨fun s hs => ?_, fun h revalidated o ho => ?_⟩
  · obtain ⟨i, hi⟩ := mem_zipIdx _ 0 _ hs
    have ho : Obligation.holds .typeInvariant i s none ∈ invariantsOwedAtExit info :=
      List.mem_map.2 ⟨_, hi, rfl⟩
    obtain ⟨h, revalidated⟩ := countHistory_exists hl sig.contract
      (returnFrame σ params result a.entry a.store a.history)
    rw [hinfo]
    have shaped := ReadMapProof.shaped_source hl (mapSource_of_mem_carriedPosts hformed hs)
    exact (ReadMapProof.contract_holds hl shaped revalidated
      fun u hu => ⟨_, _, ((sources i s ho).2 u hu).1⟩).2 (holds h revalidated i s ho)
  · obtain ⟨⟨s, i⟩, _, rfl⟩ := List.mem_map.1 ho
    exact holds h revalidated i s ho

end Kernel
