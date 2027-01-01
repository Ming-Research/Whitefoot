module

public import Whitefoot.TypeProof.InputArgumentRoots

/-! # The argument reports of a module's input: applications (#1660)

`applicationFaults` and `applicationBoundFaults` read every name token of
every root of a kept declaration (`InputArgumentRoots`): the group it names,
the introduction a forwarded group selects, and, where it is a nominal, its
lookup, its written arguments, its header and its parameters' bounds. Each
read is one `ExpansionSteps` or `ExpansionRuns` compares in a kept scope,
or a header the lookups' key identities share. -/

@[expose] public section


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
  | none => simp only [Option.map_none]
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
    {fs : List FnTy} (e : namedTy found [] sc = .named id ts cs fs) : key p m id := by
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
        by_cases hr : nm' = "Run"
        · subst hr
          simp [namedTy] at e
        · simp [namedTy] at e
      | _ => cases e
  | _ => trivial

/-- The header and the parameters of a type name's identity read alike in a
kept scope. -/
theorem named_agree (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {u : NameUse}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) u = true)
    (dom : u.domain.moduleDomains = [.typeName]) {found : Found}
    (hl : lookup sc u = .ok found) {id : DeclId} {ts : List Ty} {cs : List CArg}
    {fs : List FnTy} (e : namedTy found [] sc = .named id ts cs fs) :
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

/-! ## Nominals' applications -/

theorem tokCov_covered {sc : NameScope} (hp : sc.p = p) {t : WTok} (h : TokCov sc.f (p.view sc.f) t) :
    Covered sc t := by
  cases t with
  | name q k =>
    have c := List.all_eq_true.mp h _ List.mem_cons_self
    show SourceRecord.roleCovered sc.f (sc.p.view sc.f) (typeNameUse q none default) = true
    rw [hp]
    exact c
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
  have cu := name_covered cq pt site
  have cg := group_tok cq none default
  unfold typeApplicationFault
  dsimp only
  rw [lookup_onto P.L h cu]
  cases hl : lookup sc (typeNameUse q pt site) with
  | error miss => rfl
  | ok found =>
    dsimp only
    rw [(args_agree P.L P.C.source (supply P.C.source P.hm) h pt site cov).2.2.2.1, namedTy_onto h.p_eq]
    cases hn : namedTy found [] sc
    case named id ts cs fs =>
      obtain ⟨hh, _⟩ := named_agree P h cu rfl hl hn
      dsimp only
      simp only [hh, nominalParams_eq P.C P.L P.E h cg]
    all_goals rfl

/-- The context `applicationBoundFaults` judges a scope's bounds in. -/
def boundCx (sc : NameScope) (inv : Inventory) : TCtx := { sc, inv, bounds := boundsOf sc sc.d }

/-- FN-2 condition 2 at the judged arguments of a written list reads alike in
a kept scope. -/
theorem boundFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {site : Site} {items : List Modules.TyW} {xs : List XArg}
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t)
    (hxs : judgedArgs sc pt site items = some xs) (ps : List XParam) :
    boundFaults (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)) site ps xs =
      boundFaults (boundCx sc (Inventory.ofProgram pr l3 p)) site ps xs := by
  have hpe : sc.p = p := h.p_eq
  have R : InputTyping.Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  have hb : boundsOf (onto (read p m).program sc) (onto (read p m).program sc).d = boundsOf sc sc.d :=
    R.bounds
  have known : XKnown (key p m) xs := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact judged_known P.C P.L ret
      (fun w hw tok ht => tokCov_covered hpe (cov w hw tok ht)) xs hxs
  have e : boundCx (onto (read p m).program sc) ((read p m).inventory pr l3) =
      InputTyping.lift (onto (read p m).program sc) ((read p m).inventory pr l3)
        (boundCx sc (Inventory.ofProgram pr l3 p)) := by
    simp only [boundCx, InputTyping.lift, hb]
  rw [e]
  exact InputTyping.boundFaultsEq R.inv known site ps

/-- FN-2 condition 2 at a written interface application reads alike in a kept
scope. -/
theorem interfaceApplicationBounds_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {site : Site} {q : Modules.Path} {k : Nat} {items : List Modules.TyW}
    (cq : TokCov sc.f (p.view sc.f) (.name q k))
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    interfaceApplicationBounds (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)) pt site q items =
      interfaceApplicationBounds (boundCx sc (Inventory.ofProgram pr l3 p)) pt site q items := by
  have hx := judgedArgs_onto P.L P.C.source (supply P.C.source P.hm) h pt site cov
  have hp := nominalParams_eq (pt := pt) P.C P.L P.E h (group_tok cq none default)
  have args : judgedArgs (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)).sc pt site items =
      judgedArgs sc pt site items := hx
  have args' : judgedArgs (boundCx sc (Inventory.ofProgram pr l3 p)).sc pt site items =
      judgedArgs sc pt site items := rfl
  have params : nominalParams (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)).sc q pt =
      nominalParams sc q pt := hp
  unfold interfaceApplicationBounds
  rw [args, args']
  cases hxs : judgedArgs sc pt site items with
  | none => rfl
  | some xs =>
    dsimp only
    rw [params]
    exact ite_congr rfl (fun _ => boundFaults_onto P h cov hxs _) (fun _ => rfl)

/-- FN-2 condition 2 at a written nominal reads alike in a kept scope. -/
theorem typeApplicationBounds_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {site : Site} {q : Modules.Path} {k : Nat} {items : List Modules.TyW}
    (cq : TokCov sc.f (p.view sc.f) (.name q k))
    (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    typeApplicationBounds (boundCx (onto (read p m).program sc) ((read p m).inventory pr l3)) pt site q items =
      typeApplicationBounds (boundCx sc (Inventory.ofProgram pr l3 p)) pt site q items := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have cu := name_covered cq pt site
  have cg := group_tok cq none default
  have hx := judgedArgs_onto P.L fmt sp h pt site cov
  have hpe : sc.p = p := h.p_eq
  unfold typeApplicationBounds boundCx
  dsimp only
  rw [lookup_onto P.L h cu, hx]
  cases hl : lookup sc (typeNameUse q pt site) with
  | error miss => rfl
  | ok found =>
    cases hxs : judgedArgs sc pt site items with
    | none => rfl
    | some xs =>
      dsimp only
      rw [namedTy_onto hpe]
      cases hn : namedTy found [] sc
      case named id ts cs fs =>
        obtain ⟨_, hp⟩ := named_agree P h cu rfl hl hn
        dsimp only
        rw [hp, nominalParams_eq P.C P.L P.E h cg]
        exact ite_congr rfl (fun _ => boundFaults_onto P h cov hxs _) (fun _ => rfl)
      all_goals rfl

/-! ## Every root's heads -/

/-- FN-3 and FN-2 condition 1 at every head of every root agree in a kept scope. -/
theorem applicationFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    applicationFaults (onto (read p m).program sc) sc.d = applicationFaults sc sc.d := by
  have fmt := P.C.source
  have rc := roots_cov P h
  unfold applicationFaults
  dsimp only
  apply flatMap_congr'
  intro x hx
  obtain ⟨root, pt, t, site⟩ := x
  have hrow : (pt, t, site) ∈ sc.d.constRoots := (List.of_mem_zip hx).2
  have cov := rc _ hrow
  dsimp only
  refine InputTyping.filterMap_congr_mem fun j _ => ?_
  cases hdj : t.drop j with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | name q k =>
      obtain ⟨hrest, hname⟩ := cov j _ rest hdj
      have cq : TokCov sc.f (p.view sc.f) (.name q k) := hname q k rfl
      dsimp only
      refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
      rw [groupTarget_onto P.L h (group_tok cq pt site)]
      cases hg : groupTarget sc pt site q with
      | none =>
        dsimp only
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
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
  have rc := roots_cov P h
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
      refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
      rw [groupTarget_onto P.L h (group_tok cq pt site)]
      cases htk : takeItems (rest.length + 1) k rest with
      | none =>
        cases groupTarget sc pt site q with
        | none => rfl
        | some g => cases g <;> rfl
      | some y =>
        obtain ⟨items, r'⟩ := y
        cases groupTarget sc pt site q with
        | none => exact ite_congr rfl (fun _ => rfl) (fun _ => typeApplicationBounds_onto P h cq (take_cov hrest htk))
        | some g =>
          cases g with
          | binding r b => rfl
          | iface r i => exact interfaceApplicationBounds_onto P h cq (take_cov hrest htk)
    | _ => rfl

end Kernel.L3.ModuleInput
