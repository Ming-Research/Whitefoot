import Whitefoot.TypeProof.InputArgumentRoots

/-! # The argument reports of a module's input: applications (#1660)

`applicationFaults` and `applicationBoundFaults` read every name token of
every root of a kept declaration (`InputArgumentRoots`): the group it names,
the introduction a forwarded group selects, and, where it is a nominal, its
lookup, its written arguments, its header and its parameters' bounds. Each
read is one `ExpansionSteps` or `ExpansionRuns` compares in a kept scope,
or a header the lookups' key identities share. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok)
open InputInventory (flatMap_congr')

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-! ## Headers at a key identity -/

/-- The parameters of a nominal at a key identity read alike in both programs. -/
theorem paramsOf_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {k : ModId} {nm : String} (hk : key p m (.program k nm))
    (n : ModId) (f : FileId) (d : DeclView) :
    L3.nominalParamsOf (NameScope.of pr l3 (read p m).program n f d) (.program k nm) =
      L3.nominalParamsOf (NameScope.of pr l3 p n f d) (.program k nm) := by
  have scope := scope_agree (nm := nm) (accept := fun k => k == .struct || k == .enum) C
    (key_module hm L hk)
    (fun x hx e => by rcases nominal_accept hx with h | h <;> rw [h] at e <;> cases e)
    (fun x y hx hy => by
      rcases nominal_accept hx with h | h <;> rcases nominal_accept hy with h' | h' <;>
        rw [h, h'] <;> rfl)
    (fun x hx t => (nominal_into C L hk hx (eq_of_beq (Bool.and_eq_true_iff.mp t).1)
      (nominal_accept (Bool.and_eq_true_iff.mp t).2)).1)
  show (L3.inventoryScope pr l3 (read p m).program k nm (fun k => k == .struct || k == .enum)).map _ =
    (L3.inventoryScope pr l3 p k nm (fun k => k == .struct || k == .enum)).map _
  rw [scope, Option.map_map]
  cases hs : L3.inventoryScope pr l3 p k nm (fun k => k == .struct || k == .enum) with
  | none => rfl
  | some s =>
    obtain ⟨g, d', rfl, hd, named, kind⟩ := scope_found hs
    have hret := (nominal_into C L hk hd named (nominal_accept kind)).2
    have params := params_eq C L E hret
    simp only [NameScope.of] at params
    simp only [Option.map, Function.comp_def, NameScope.of, params]

/-- A type name's identity is a key identity wherever its lookup is covered. -/
theorem named_key (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {u : NameUse}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) u = true)
    (dom : u.domain.moduleDomains = [.typeName]) {found : Found}
    (hl : lookup sc u = .ok found) {id : DeclId} {ts : List Ty} {cs : List CArg}
    (e : namedTy found [] sc = .named id ts cs) : key p m id := by
  cases id with
  | program k nm =>
    cases found with
    | «local» l => cases e
    | target t c =>
      cases t with
      | decl r d' =>
        have e' : DeclId.ofRef sc.p.stdRoot r = .program k nm := (Ty.named.inj e).1
        obtain ⟨n, f, d, ret, rfl⟩ := h
        have kk := found_key P.C P.L ret cov dom hl rfl
        rw [← e']
        exact kk
      | prelude nm' dm =>
        unfold namedTy at e
        split at e <;> cases e
      | _ => cases e
  | _ => trivial

/-- The header and the parameters of a type name's identity read alike in a
kept scope. -/
theorem named_agree (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {u : NameUse}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) u = true)
    (dom : u.domain.moduleDomains = [.typeName]) {found : Found}
    (hl : lookup sc u = .ok found) {id : DeclId} {ts : List Ty} {cs : List CArg}
    (e : namedTy found [] sc = .named id ts cs) :
    L3.nominalHeader (onto (read p m).program sc) id = L3.nominalHeader sc id ∧
      L3.nominalParamsOf (onto (read p m).program sc) id = L3.nominalParamsOf sc id := by
  have hk := named_key P h cov dom hl e
  obtain ⟨n, f, d, ret, rfl⟩ := h
  cases id with
  | program k nm =>
    refine ⟨?_, paramsOf_agree P.C P.L P.E P.hm hk n f d⟩
    unfold L3.nominalHeader
    rw [show L3.constructionHeader (onto (read p m).program (NameScope.of pr l3 p n f d)) (.program k nm) =
      L3.constructionHeader (NameScope.of pr l3 p n f d) (.program k nm) from
        header_any P.C P.L P.E P.hm hk n f d]
  | _ => exact ⟨rfl, rfl⟩

/-! ## Nominals' parameters and applications -/

/-- A nominal's parameters, read in the scope of its declaration, are the same
in both programs. -/
theorem nominalParams_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {q : Modules.Path} {pt : Point}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (typeNameUse q pt default) = true) :
    nominalParams (onto (read p m).program sc) q pt = nominalParams sc q pt := by
  have covi : SourceRecord.roleCovered sc.f (p.view sc.f)
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } = true :=
    nominal_covered rfl rfl rfl cov
  have e := lookup_onto P.L h covi
  unfold nominalParams
  dsimp only
  rw [e]
  cases hl : lookup sc
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } with
  | error _ => rfl
  | ok found =>
    cases found with
    | «local» _ => rfl
    | target t c =>
      cases t with
      | decl r d =>
        have reach := target_reached P.L h covi hl
        dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : scopeOf sc r d with
        | none => rfl
        | some dst =>
          have sd : dst.d = d := scope_binding hs
          have key := expandParams_onto P (Reached.kept h.prog reach hs)
          rw [sd] at key
          exact key
      | _ => rfl

theorem tokCov_covered {sc : NameScope} {t : WTok} (h : TokCov sc.f (p.view sc.f) t) : Covered sc t := by
  cases t with
  | name q k => exact List.all_eq_true.mp h _ List.mem_cons_self
  | _ => trivial

/-- A written application's tokens after its head stay inside the root's. -/
theorem take_cov {f : FileId} {r : Modules.RecordView} {rest : Modules.TyW}
    (hrest : ∀ t ∈ rest, TokCov f r t) {k : Nat} {items : List Modules.TyW} {r' : Modules.TyW}
    (htk : takeItems (rest.length + 1) k rest = some (items, r')) :
    ∀ w ∈ items, ∀ t ∈ w, TokCov f r t :=
  fun w hw t ht => hrest t ((take_sub _ _ _ htk).2 w hw t ht)

/-- FN-2 condition 1 at a written nominal reads alike in a kept scope. -/
theorem typeApplicationFault_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {site : Site} {q : Modules.Path} {k : Nat} {items : List Modules.TyW}
    (cq : TokCov sc.f (p.view sc.f) (.name q k))
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    typeApplicationFault (onto (read p m).program sc) pt site q items =
      typeApplicationFault sc pt site q items := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have cu := name_covered cq pt site
  have cu0 := name_covered cq pt default
  have hx := (args_agree P.L fmt sp h pt site cov).1
  unfold typeApplicationFault
  dsimp only
  rw [lookup_onto P.L h cu]
  cases hl : lookup sc (typeNameUse q pt site) with
  | error miss => rfl
  | ok found =>
    dsimp only
    rw [hx, namedTy_onto h.p_eq]
    cases hn : namedTy found [] sc with
    | named id ts cs =>
      obtain ⟨hh, _⟩ := named_agree P h cu rfl hl hn
      rw [hh, nominalParams_onto P h cu0]
    | _ => rfl

/-- FN-2 condition 2 at a written nominal reads alike in a kept scope. -/
theorem typeApplicationBounds_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {site : Site} {q : Modules.Path} {k : Nat} {items : List Modules.TyW}
    (cq : TokCov sc.f (p.view sc.f) (.name q k))
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    typeApplicationBounds
        { sc := onto (read p m).program sc, inv := (read p m).inventory pr l3,
          bounds := boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d } pt site q items =
      typeApplicationBounds
        { sc := sc, inv := Inventory.ofProgram pr l3 p, bounds := boundsOf sc sc.d } pt site q items := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have cu := name_covered cq pt site
  have cu0 := name_covered cq pt default
  have hx := (args_agree P.L fmt sp h pt site cov).1
  have R : InputTyping.Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  have hb : boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d = boundsOf sc sc.d :=
    R.bounds
  unfold typeApplicationBounds
  dsimp only
  rw [lookup_onto P.L h cu, hx]
  cases hl : lookup sc (typeNameUse q pt site) with
  | error miss => rfl
  | ok found =>
    cases hxs : (expandArgs sc pt site items).1 with
    | none => rfl
    | some xs =>
      dsimp only
      rw [namedTy_onto h.p_eq]
      cases hn : namedTy found [] sc with
      | named id ts cs =>
        obtain ⟨_, hp⟩ := named_agree P h cu rfl hl hn
        dsimp only
        rw [hp, nominalParams_onto P h cu0]
        have known : XKnown (key p m) xs := by
          obtain ⟨n, f, d, ret, rfl⟩ := h
          exact covered_expanded_known P.C P.L ret
            (fun w hw tok ht => tokCov_covered (cov w hw tok ht)) xs hxs
        have bf : ∀ ps, boundFaults
            { sc := onto (read p m).program sc, inv := (read p m).inventory pr l3,
              bounds := boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d }
            site ps xs =
          boundFaults { sc := sc, inv := Inventory.ofProgram pr l3 p, bounds := boundsOf sc sc.d } site ps xs := by
          intro ps
          have e : ({ sc := onto (read p m).program sc, inv := (read p m).inventory pr l3,
              bounds := boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d } : TCtx) =
              InputTyping.lift (onto (read p m).program sc) ((read p m).inventory pr l3)
                { sc := sc, inv := Inventory.ofProgram pr l3 p, bounds := boundsOf sc sc.d } := by
            show ({ sc := _, inv := _, bounds := boundsOf (onto (read p m).program sc)
              (onto (read p m).program sc).d, locals := [] } : TCtx) =
              { sc := _, inv := _, bounds := boundsOf sc sc.d, locals := [] }
            rw [hb]
          rw [e]
          exact InputTyping.boundFaultsEq R.inv known site ps
        exact if_congr Iff.rfl (bf _) rfl
      | _ => rfl

/-! ## Every root's heads -/

/-- FN-3 and FN-2 condition 1 at every head of every root agree in a kept scope. -/
theorem applicationFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    applicationFaults (onto (read p m).program sc) sc.d = applicationFaults sc sc.d := by
  have fmt := P.C.source
  have rc := roots_cov fmt h
  unfold applicationFaults
  dsimp only
  apply flatMap_congr'
  intro x hx
  obtain ⟨root, pt, t, site⟩ := x
  have hrow : (pt, t, site) ∈ sc.d.constRoots := (List.of_mem_zip hx).2
  have cov := rc _ hrow
  dsimp only
  apply filterMap_congr'
  intro j _
  cases hdj : t.drop j with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨hrest, hname⟩ := cov j _ rest hdj
      have cq : TokCov sc.f (p.view sc.f) (.name q k) := hname q k rfl
      dsimp only
      refine if_congr Iff.rfl rfl ?_
      rw [groupTarget_onto P.L h (group_tok cq pt site)]
      cases hg : groupTarget sc pt site q with
      | none =>
        dsimp only
        refine if_congr Iff.rfl rfl ?_
        cases htk : takeItems (rest.length + 1) k rest with
        | none => rfl
        | some y =>
          obtain ⟨items, r'⟩ := y
          exact typeApplicationFault_onto P h cq (take_cov hrest htk)
      | some g =>
        cases g with
        | binding r b => rfl
        | iface r i =>
          dsimp only
          simp only [introductionFault, introductionOf_onto P.L h]
    | _ => rfl

/-- FN-2 condition 2 at every head of every root agrees in a kept scope. -/
theorem applicationBoundFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    applicationBoundFaults (onto (read p m).program sc) ((read p m).inventory pr l3) sc.d =
      applicationBoundFaults sc (Inventory.ofProgram pr l3 p) sc.d := by
  have fmt := P.C.source
  have rc := roots_cov fmt h
  unfold applicationBoundFaults
  dsimp only
  congr 1
  apply flatMap_congr'
  intro x hx
  obtain ⟨root, pt, t, site⟩ := x
  have hrow : (pt, t, site) ∈ sc.d.constRoots := (List.of_mem_zip hx).2
  have cov := rc _ hrow
  dsimp only
  apply flatMap_congr'
  intro j _
  cases hdj : t.drop j with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨hrest, hname⟩ := cov j _ rest hdj
      have cq : TokCov sc.f (p.view sc.f) (.name q k) := hname q k rfl
      dsimp only
      refine if_congr Iff.rfl rfl ?_
      rw [groupTarget_onto P.L h (group_tok cq pt site)]
      cases hg : groupTarget sc pt site q with
      | none =>
        cases htk : takeItems (rest.length + 1) k rest with
        | none => rfl
        | some y =>
          obtain ⟨items, r'⟩ := y
          exact typeApplicationBounds_onto P h cq (take_cov hrest htk)
      | some g => rfl
    | _ => rfl

end Kernel.L3.ModuleInput
