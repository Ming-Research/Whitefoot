import Whitefoot.TypeProof.InputArgumentRoots

/-! # The argument reports of a module's input: function arguments (#1660)

A binding's entries and a raw function argument select a callable by
`fnArgTarget`, which `ExpansionReads` compares in a kept scope, and read its
parameters by one more lookup of the same path. A path that names a member
(`T::f`) is looked up by `resolvePath` from its last name alone when its
root is `here`, which no record's coverage lists; its found declaration is
reached by the lookup's own placement. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DirId RecordView DeclView BoundUnit ScopeView closureScope boundUnit isInterface
  DeclRef Site WTok)
open InputInventory (flatMap_congr')

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-! ## A member path's fallback lookup -/

theorem single_root {q : Modules.Path} {n : String} (h : q.single? = some n) : q.root = .here := by
  obtain ⟨root, comps⟩ := q
  cases root <;> simp_all [Modules.Path.single?]

/-- A member-qualified path that a lookup resolves is rooted at `here`: a
prefix naming a TYPEID is no registered module. -/
theorem member_root (fmt : SourceFormat p) {sc : NameScope} (hp : sc.p = p) {u : NameUse}
    {g : Modules.Path} (hg : u.path.memberQualifier? = some g) {t : Modules.Target} {c : DeclClass}
    (hl : lookup sc u = .ok (.target t c)) : u.path.root = .here := by
  have hr := lookupExtendsResolve sc u _ _ hl
  by_cases hroot : u.path.root = .here
  · exact hroot
  · exfalso
    have last : (u.path.comps.dropLast.getLast?.any Modules.isTypeId) = true := by
      unfold Modules.Path.memberQualifier? at hg
      split at hg
      · cases hg
      · split at hg
        · assumption
        · cases hg
    revert hr
    cases hs : u.path.single? with
    | some name => intro _; exact hroot (single_root hs)
    | none =>
      intro hr
      dsimp only at hr
      obtain ⟨md, _, hres⟩ := hr
      have hb : (u.path.root == Modules.Root.here) = false := by
        rcases hrt : u.path.root with _ | _ | _ | _ <;> first | rfl | exact absurd hrt hroot
      unfold Modules.resolvePath at hres
      rw [hb] at hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      cases hpm : Modules.prefixModule sc.p sc.m sc.f u.path.root u.path.comps.dropLast with
      | module x =>
        rw [hp] at hpm
        obtain ⟨reg, pre, hpath⟩ := prefix_ends hpm
        cases hl' : u.path.comps.dropLast.getLast? with
        | none => rw [hl'] at last; cases last
        | some s =>
          rw [hl'] at last
          have ts : Modules.isTypeId s = true := last
          obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl'
          have mem : s ∈ x.path := by
            rw [hpath, hys]
            simp
          unfold Modules.Program.isRegistered at reg
          rw [registered_ident fmt (List.contains_iff_mem.mp reg) s mem] at ts
          cases ts
      | unbound r => rw [hpm] at hres; cases hres
      | unregistered r => rw [hpm] at hres; cases hres

theorem bundle_found_here {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    {v : BoundUnit} (hu : boundUnit p = .ok v) (hm : m ∈ v.modules) {f : FileId}
    (hf : f ∈ p.recordsOf m) {d : DeclView} {u : NameUse} (hroot : u.path.root = .here) {k : ModId}
    {name : String} {d' : DeclView} {c : DeclClass}
    (hl : lookup (NameScope.of pr l3 p m f d) u = .ok (.target (.decl (.decl k name) d') c)) :
    k ∈ v.modules := by
  have hr := lookupExtendsResolve (NameScope.of pr l3 p m f d) u _ _ hl
  split at hr
  · obtain ⟨md, _, hp⟩ := hr
    exact Modules.path_selected hu hm hf (.inl hroot) hp
  · rcases hr with ⟨md, _, hn⟩ | ⟨_, e⟩
    · exact Modules.name_selected hu hm hf hn
    · cases e

/-- `found_reached` for a path rooted at `here`, whose record need not cover it. -/
theorem found_reached_here {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (hs : SourceFormat p) {m : ModId} (hm : m ∈ p.unitModules) (sp : Supply p m) :
    ∀ n f d, retained p m n f d → ∀ u : NameUse, u.path.root = .here →
      ∀ k name d' c, lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl k name) d') c) →
      k = m ∨ k ∈ (read p m).interfaces := by
  intro n f d hret u hroot k name d' c hl
  have hmay : p.mayName n k = true := WrittenCycles.lookup_decl lookupExtendsResolve hl
  by_cases hk : k = n
  · rcases hret with ⟨he, _⟩ | ⟨hn, _⟩
    · exact .inl (hk.trans he)
    · exact .inr (hk ▸ hn)
  · have hd : k ∈ p.deps n := dep_of hmay (beq_eq_false_iff_ne.mpr hk)
    rcases hret with ⟨he, hfd⟩ | ⟨hn, _⟩
    · rw [he] at hd hk hl
      right
      cases hb : p.isBundleModule m
      · exact req_plain hb (deps_reach p hd) hk
      · obtain ⟨v, hu, hv⟩ := unit_ok hm
        obtain ⟨_, _, _, hunit⟩ := bundle_of hm hb
        have hkv : k ∈ v.modules :=
          bundle_found_here hu (by rw [← hv]; exact hm) (mem_moduleDecls hfd).1 hroot hl
        rw [← hv, hunit] at hkv
        exact req_bundle hs hb ((List.mem_cons.mp hkv).resolve_left hk) (deps_reach p hd) hk
    · exact sp.near n hn k hd

/-- A member path's found declaration has the same source in both programs
and, where it has one, is itself retained. -/
theorem member_kept (hs : SourceFormat p) (hm : m ∈ p.unitModules) (sp : Supply p m) {n : ModId}
    {f : FileId} {d : DeclView} (hret : retained p m n f d) {u : NameUse} {g : Modules.Path}
    (hg : u.path.memberQualifier? = some g) {r : DeclRef} {d' : DeclView} {cls : DeclClass}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls)) :
    declSource (read p m).program r d' = declSource p r d' ∧
      ∀ n' f', declSource p r d' = some (n', f') → retained p m n' f' d' :=
  located_kept hs sp hret (found_located hl) fun k name e => by
    subst e
    exact found_reached_here hs hm sp n f d hret u (member_root hs rfl hg hl) k name d' cls hl

/-! ## A function argument's lookups -/

/-- A function argument's path looks up alike in a kept scope, whether it
names a member of a group or not. -/
theorem fnArg_lookup (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Site) :
    lookup (onto (read p m).program sc) (fnArgUse q pt s) = lookup sc (fnArgUse q pt s) := by
  have sp : Supply p m := supply P.C.source P.hm
  cases hq : q.memberQualifier? with
  | none =>
    have c0 : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true := by
      simpa only [fnArgNameUse, hq] using cov
    have c : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q pt s) = true := c0
    exact lookup_onto P.L h c
  | some g => exact member_onto P.C.source sp h (u := fnArgUse q pt s) hq

/-- The declaration a function argument's lookup finds is reached. -/
theorem fnArg_reached (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Site) {r : DeclRef} {d' : DeclView} {cls : DeclClass}
    (hl : lookup sc (fnArgUse q pt s) = .ok (.target (.decl r d') cls)) : Reached p m r d' := by
  have sp : Supply p m := supply P.C.source P.hm
  cases hq : q.memberQualifier? with
  | none =>
    have c0 : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true := by
      simpa only [fnArgNameUse, hq] using cov
    have c : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q pt s) = true := c0
    exact target_reached P.L h c hl
  | some g =>
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact member_kept P.C.source P.hm sp ret (u := fnArgUse q pt s) hq hl

/-- The parameters of the function a function argument names, read in the
scope of its declaration. -/
theorem functionParams_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Site) :
    functionParams (onto (read p m).program sc) (fnArgUse q pt s) = functionParams sc (fnArgUse q pt s) := by
  unfold functionParams
  rw [fnArg_lookup P h cov pt s]
  cases hl : lookup sc (fnArgUse q pt s) with
  | error _ => rfl
  | ok found =>
    cases found with
    | «local» _ => rfl
    | target t c =>
      cases t with
      | decl r cd =>
        have reach := fnArg_reached P h cov pt s hl
        dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : scopeOf sc r cd with
        | none => rfl
        | some dst =>
          have sd : dst.d = cd := scope_binding hs
          have key := expandParams_onto P (Reached.kept h.prog reach hs)
          rw [sd] at key
          simp only [Option.map_some, Option.getD_some]
          exact key
      | prelude n a => rfl
      | module _ => rfl
      | variant _ _ _ => rfl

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
    entryArgumentFaults (onto (read p m).program sc) e = entryArgumentFaults sc e := by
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
    all_goals rfl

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
    rawArgFaults (onto (read p m).program sc) pt site q k a rest qs = rawArgFaults sc pt site q k a rest qs := by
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
    all_goals rfl

end Kernel.L3.ModuleInput
