import Whitefoot.TypeProof.InputArgumentApplications

/-! # The argument reports of a module's input: function arguments (#1660)

A binding's entries and a raw function argument select a callable by
`fnArgTarget`, which `ExpansionReads` compares in a kept scope, and read its
parameters by one more lookup of the same path. For a path that names a member
(`T::f`) the record covers the group alone; `fnHead_name` shows that the
path's own lookup agrees and finds a kept declaration. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok)
open InputInventory (flatMap_congr')

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-- The parameters of the function a covered function argument names, read in
the scope of its declaration. -/
theorem functionParams_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Site) :
    functionParams (onto (read p m).program sc) (fnArgUse q pt s) = functionParams sc (fnArgUse q pt s) :=
  functionParams_eq P.C P.L P.E h (fnHead_name P.C P.L P.hm h cov) pt s

/-! ## Reports of a function argument's name -/

/-- Coverage of a function argument's name does not read the use's point or site. -/
theorem fnArgName_cov {f : FileId} {r : Modules.RecordView} {q : Modules.Path}
    (cov : SourceRecord.roleCovered f r (fnArgNameUse q none default) = true) (pt : Point) (s : Site) :
    SourceRecord.roleCovered f r (fnArgNameUse q pt s) = true := by
  cases hq : q.memberQualifier? <;> simp only [fnArgNameUse, hq] at cov ⊢ <;> exact cov

theorem fnArgNameFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (site qualifierSite : Site) (qualifier : List Modules.TyW) (miss : Miss) :
    fnArgNameFaults (onto (read p m).program sc) q pt site qualifierSite qualifier miss =
      fnArgNameFaults sc q pt site qualifierSite qualifier miss := by
  have fmt := P.C.source
  unfold fnArgNameFaults
  dsimp only
  rw [fnArgGroup_onto P.L h cov]
  cases hg : fnArgGroup sc q pt site with
  | none =>
    dsimp only
    rw [lookup_onto P.L h (fnArgName_cov cov pt (if qualifier.isEmpty then site else qualifierSite))]
  | some t =>
    cases t with
    | binding r b =>
      dsimp only
      rw [declared_onto P.L fmt h (fnArgGroup_reached P.L h cov hg)]
    | iface r i =>
      dsimp only
      have e : fnArgIntroduction (onto (read p m).program sc) r qualifier = fnArgIntroduction sc r qualifier := by
        simp only [fnArgIntroduction, introductions_onto P.L h, introductionOf_onto P.L h]
      rw [e]

/-! ## Bounds of a function argument's own list -/

/-- FN-2 condition 2 at a selected function reads alike in a kept scope, in
the inventory each program is judged with. -/
theorem actualBounds_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (target : FnArgTarget) (s : Site) (ps : List XParam) {xs : List XArg} (known : XKnown (key p m) xs) :
    actualBounds (onto (read p m).program sc) ((read p m).inventory pr l3) target s ps xs =
      actualBounds sc (Inventory.ofProgram pr l3 p) target s ps xs := by
  have R : InputTyping.Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  have hb : boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d = boundsOf sc sc.d :=
    R.bounds
  have bf : boundFaults (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)) s ps xs =
      boundFaults (boundCx sc (Inventory.ofProgram pr l3 p)) s ps xs := by
    have e : boundCx (onto (read p m).program sc) ((read p m).inventory pr l3) =
        InputTyping.lift (onto (read p m).program sc) ((read p m).inventory pr l3)
          (boundCx sc (Inventory.ofProgram pr l3 p)) := by
      simp only [boundCx, InputTyping.lift, hb]
    rw [e]
    exact InputTyping.boundFaultsEq R.inv known s ps
  simp only [boundCx] at bf
  unfold actualBounds
  rw [bf]

/-- The items a kept scope expands name only key identities. -/
theorem kept_expanded_known (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point}
    {site : Site} {items : List Modules.TyW}
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) {xs : List XArg}
    (hxs : (expandArgs sc pt site items).1 = some xs) : XKnown (key p m) xs := by
  have hpe : sc.p = p := h.p_eq
  obtain ⟨n, f, d, ret, rfl⟩ := h
  exact covered_expanded_known P.C P.L ret
    (fun w hw tok ht => tokCov_covered hpe (cov w hw tok ht)) xs hxs

/-! ## Binding entries -/

/-- Every entry of a kept declaration names its function in a covered record. -/
theorem kept_entries_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ e ∈ sc.d.entries,
      SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse e.fn none default) = true := by
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  exact fun e he => List.all_eq_true.mp hp.1.1.1.1.1.1.2 e he

/-- The written lists of an entry are covered. -/
theorem entry_items_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {e : Modules.BindEntry} (he : e ∈ sc.d.entries) :
    ∀ w ∈ e.qualifier ++ e.targs, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := fun w hw => by
  have mem : ((none : Point), w, e.site) ∈ rawItems sc.d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)))
  exact kept_items fmt h _ _ _ mem

theorem entryArgumentFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {e : Modules.BindEntry} (he : e ∈ sc.d.entries) :
    entryArgumentFaults (onto (read p m).program sc) ((read p m).inventory pr l3) e =
      entryArgumentFaults sc (Inventory.ofProgram pr l3 p) e := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have ecov := kept_entries_cov fmt h e he
  have tcov : ∀ w ∈ e.targs, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t :=
    fun w hw => entry_items_cov fmt h he w (List.mem_append_right _ hw)
  have hx := (args_agree P.L fmt sp h none e.site tcov).1
  unfold entryArgumentFaults
  dsimp only
  rw [fnArgTarget_onto P.L fmt sp h ecov none e.site e.qualifier]
  cases ht : fnArgTarget sc e.fn none e.site e.qualifier with
  | error miss =>
    exact fnArgNameFaults_onto P h ecov none e.site (e.qualifierSite.getD e.site) e.qualifier miss
  | ok target =>
    simp only [extraFnArgs, takes_onto, hx, functionParams_onto P h ecov none e.site, onto_l3, onto_d]
    have known : ∀ xs, (expandArgs sc none e.site e.targs).1 = some xs → XKnown (key p m) xs :=
      fun _ hxs => kept_expanded_known P h tcov hxs
    generalize (expandArgs sc none e.site e.targs).1 = o at known ⊢
    cases o with
    | none => rfl
    | some xs => simp only [actualBounds_onto P h target e.site _ (known xs rfl)] <;> rfl

/-! ## Raw function arguments -/

theorem rawIn_rest {pt0 : Point} {s0 : Site} {pt : Point} {s : Site} {q : Modules.Path} {k a : Nat}
    {rest : Modules.TyW} : ∀ {w : Modules.TyW},
    (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 w → ∀ t ∈ rest, t ∈ w
  | [], h => by simp [rawIn] at h
  | tok :: ws, h => by
    cases tok with
    | fnArg q' k' a' =>
      have h' : (pt, s, q, k, a, rest) ∈ (pt0, s0, q', k', a', ws) :: rawIn pt0 s0 ws := h
      rcases List.mem_cons.mp h' with e | h'
      · simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := e
        exact fun t ht => List.mem_cons_of_mem _ ht
      · exact fun t ht => List.mem_cons_of_mem _ (rawIn_rest h' t ht)
    | name q' k' =>
      have h' : (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 ws := h
      exact fun t ht => List.mem_cons_of_mem _ (rawIn_rest h' t ht)
    | _ =>
      have h' : (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 ws := h
      exact fun t ht => List.mem_cons_of_mem _ (rawIn_rest h' t ht)

/-- The tokens after a raw function argument are covered. -/
theorem raw_rest_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point}
    {s : Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, s, q, k, a, rest) ∈ rawTokens sc.d) : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := by
  unfold rawTokens at hx
  obtain ⟨⟨i, pt', s', q', k', a', rest'⟩, hi, e⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨⟨pt0, w, s0⟩, hw, hin⟩ := List.mem_flatMap.mp (List.of_mem_zip hi).2
  exact fun t ht => kept_items fmt h pt0 w s0 hw t (rawIn_rest hin t ht)

theorem rawArgFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point}
    {site : Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, site, q, k, a, rest) ∈ rawTokens sc.d) (qs : Option Site) :
    rawArgFaults (onto (read p m).program sc) ((read p m).inventory pr l3) pt site q k a rest qs =
      rawArgFaults sc (Inventory.ofProgram pr l3 p) pt site q k a rest qs := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have cov := raw_token_covered fmt h hx
  have restcov := raw_rest_cov fmt h hx
  have items_cov : ∀ w ∈ ((fnArgumentItems k a rest).getD ([], [], [])).2.1, ∀ t ∈ w,
      TokCov sc.f (p.view sc.f) t := by
    cases hf : fnArgumentItems k a rest with
    | none => intro w hw; simp at hw
    | some trip =>
      obtain ⟨q', its, tl⟩ := trip
      intro w hw t ht
      exact restcov t (fnArgument_sub hf w hw t ht)
  unfold rawArgFaults
  dsimp only
  generalize hg : (fnArgumentItems k a rest).getD ([], [], []) = trip at items_cov ⊢
  obtain ⟨qualifier, items, tail⟩ := trip
  dsimp only at items_cov ⊢
  have hxa := (args_agree P.L fmt sp h pt site items_cov).1
  rw [hxa, fnArgTarget_onto P.L fmt sp h cov pt site qualifier]
  cases ht : fnArgTarget sc q pt site qualifier with
  | error miss =>
    dsimp only
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    exact fnArgNameFaults_onto P h cov pt site (qs.getD site) qualifier miss
  | ok target =>
    simp only [extraFnArgs, takes_onto, functionParams_onto P h cov pt site, onto_l3, onto_d]
    have known : ∀ xs, (expandArgs sc pt site items).1 = some xs → XKnown (key p m) xs :=
      fun _ hxs => kept_expanded_known P h items_cov hxs
    generalize expandArgs sc pt site items = o at known ⊢
    obtain ⟨o, errors⟩ := o
    cases o with
    | none => cases target <;> rfl
    | some xs => cases target <;> simp only [actualBounds_onto P h _ site _ (known xs rfl)] <;> rfl

end Kernel.L3.ModuleInput
