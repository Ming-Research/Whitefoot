import Whitefoot.TypeProof.InputArgumentApplications
import Whitefoot.TypeProof.InputArgumentEntries

/-! # The argument reports of a module's input: types (#1660)

`initializerArgumentFaults` resolves each constructor a `cvalue` writes and
compares its arguments' kinds with the constructor's header. TYPE-8's
`writtenType8Faults` elaborates the written types of a declaration and
judges each against the inventory, which agrees at every known type. Each
read is one the declaration's record covers. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok)
open InputInventory (flatMap_congr')
open InputTyping (Reads CallReads CalleeOK)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-! ## Constructor calls of a `cvalue` -/

theorem init_targs {d : DeclView} {c : Modules.CallW} (hc : c ∈ d.initializerCalls) : c.targs = [] := by
  obtain ⟨⟨_, a, xs, v⟩, mem, rfl⟩ := List.mem_map.mp hc
  rfl

theorem init_name_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {c : Modules.CallW} (hc : c ∈ sc.d.initializerCalls) :
    TokCov sc.f (p.view sc.f) (.name c.callee c.bare.length) := by
  have mem : ((none : Point), WTok.name c.callee c.bare.length :: c.bare.flatten, c.site) ∈ rawItems sc.d :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact kept_items fmt h _ _ _ mem _ List.mem_cons_self

/-- The reads of a constructor call a `cvalue` writes. -/
theorem init_reads (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {c : Modules.CallW}
    (hc : c ∈ sc.d.initializerCalls) :
    CallReads (key p m) (onto (read p m).program sc) sc none c := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have tk := init_name_cov fmt h hc
  have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (typeCalleeUse c.callee none c.member c.site) = true :=
    type_cov (group_tok tk none default)
  have hd : sc.d ∈ (p.view sc.f).decls := (mem_moduleDecls (retained_decl h.ret)).2
  have spelling : isTypeSpelling (c.callee.comps.getLast?.getD "") = true :=
    (Bool.and_eq_true_iff.mp (Resolution.call_shape (fmt.shape sc.f sc.d hd) hc).1).2
  have hty : InputTyping.typeNamed c = true := by
    simp [InputTyping.typeNamed, spelling]
  have targs := init_targs hc
  have icov := init_cov fmt h hc
  have bareAgree := (args_agree P.L fmt sp h none c.site icov).1
  have retained := h.ret
  refine
    { typeUse := fun _ => lookup_onto P.L h cov
      fnUse := fun hf => by rw [hty] at hf; cases hf
      source := fun hf => by rw [hty] at hf; cases hf
      typed := fun _ x hx => ?_
      callee := fun hf => by rw [hty] at hf; cases hf
      targs := by
        rw [targs]
        exact (args_agree P.L fmt sp h none c.site (items := []) fun w hw => nomatch hw).1
      bare := bareAgree
      targsKinds := by
        rw [targs]
        exact argumentKinds_onto P.L fmt sp h none c.site (items := []) fun w hw => nomatch hw
      bareKinds := argumentKinds_onto P.L fmt sp h none c.site icov
      targsJudged := by
        rw [targs]
        exact judgedArgs_onto P.L fmt sp h none c.site (items := []) fun w hw => nomatch hw
      targsJudgedKnown := by
        intro xs hx
        rw [targs] at hx
        obtain ⟨n, f, d, ret, rfl⟩ := h
        exact judged_known P.C P.L ret (items := []) (fun w hw => nomatch hw) xs hx
      targsKnown := ?_
      bareKnown := ?_
      targsRead := by
        rw [targs]
        exact read_onto P.L fmt sp h fun w hw => nomatch hw
      bareRead := read_onto P.L fmt sp h icov }
  · obtain ⟨n, f, d, ret, rfl⟩ := h
    exact typed_reads P.C P.L P.E P.hm ret cov hx
  · intro xs hx
    rw [targs] at hx
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact covered_expanded_known P.C P.L ret (items := []) (fun w hw => nomatch hw) xs hx
  · intro xs hx
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact covered_expanded_known P.C P.L ret
      (fun w hw tok ht => tokCov_covered rfl (icov w hw tok ht)) xs hx

theorem initializerArgumentFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    initializerArgumentFaults (onto (read p m).program sc) ((read p m).inventory pr l3) =
      initializerArgumentFaults sc (Inventory.ofProgram pr l3 p) := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  unfold initializerArgumentFaults
  dsimp only
  apply flatMap_congr'
  intro c hc
  have CR := init_reads P h hc
  have bareAgree := argumentKinds_onto P.L fmt sp h none c.site (init_cov fmt h hc)
  have e1 : resolveCallee (TCtx.of (onto (read p m).program sc) ((read p m).inventory pr l3)) none c =
      resolveCallee (InputTyping.lift (onto (read p m).program sc) ((read p m).inventory pr l3)
        (TCtx.of sc (Inventory.ofProgram pr l3 p))) none c := by
    first | rfl | (simp only [resolveCallee, TCtx.of, InputTyping.lift]; rfl)
  have e2 := InputTyping.resolveEq (cx := TCtx.of sc (Inventory.ofProgram pr l3 p)) R CR
  have ok : CalleeOK (key p m) (onto (read p m).program sc) sc
      (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram pr l3 p)) none c).run {})).1 :=
    (InputTyping.resolveOK (cx := TCtx.of sc (Inventory.ofProgram pr l3 p)) CR).run {}
  rw [e1, e2]
  generalize Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram pr l3 p)) none c).run {}) = r at ok ⊢
  obtain ⟨found, st⟩ := r
  dsimp only at ok ⊢
  cases found with
  | none => rfl
  | some x =>
    cases x
    case construct id v =>
      dsimp only
      rw [bareAgree]
      rw [ok.2, InputTyping.variantFault_eq R.inv ok.1]
    all_goals rfl

/-! ## TYPE-8 -/

theorem form_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) (s : Site)
    {w : Modules.TyW} (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    formTy (onto (read p m).program sc) pt s w = formTy sc pt s w := by
  simp only [formTy, ty_onto P.L P.C.source (supply P.C.source P.hm) h pt s cov,
    shape_onto P.L P.C.source h pt s cov]

theorem covered_form_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {pt : Point} {w : Modules.TyW} {s : Site}
    (cov : ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) {t : Ty}
    (ok : formTy (NameScope.of pr l3 p n f d) pt s w = .ok t) : ModuleTables.Known (key p m) t := by
  unfold formTy at ok
  cases e : elabTy (NameScope.of pr l3 p n f d) pt s w with
  | ok u =>
    rw [e] at ok
    cases ok
    exact covered_written_known C L h cov e
  | error r =>
    rw [e] at ok
    cases r with
    | none => exact covered_shape_known C L h cov ok
    | some => cases ok

/-- One written item's TYPE-8 reports. -/
def judge8 (sc : NameScope) (inv : Inventory) (position : Option String)
    (item : Point × Modules.TyW × Site) : List Staged :=
  match formTy sc item.1 item.2.2 item.2.1 with
  | .ok t => (type8Faults inv position item.2.2 t).map fun r => (Modules.Stage.semantic, r)
  | .error _ => []

theorem covered_args_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {pt : Point} {s : Site} {inside : Bool} {k : Nat}
    {w : Modules.TyW} (cov : ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) {xs : List TArg}
    {rest : Modules.TyW} (ok : shapeArgs (NameScope.of pr l3 p n f d) pt s inside k w = .ok (xs, rest)) :
    ArgsKnown (key p m) xs := by
  unfold shapeArgs at ok
  obtain ⟨⟨⟨xs', rest'⟩, memo'⟩, hr, e⟩ := map_ok ok
  cases e
  exact (covered_items_known C L h (w.length + 1) inside k w cov [] (fun _ h => nomatch h) _ _ _ hr).1

theorem judge8_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (position : Option String) {pt : Point} {w : Modules.TyW} {site : Site}
    (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    judge8 (onto (read p m).program sc) ((read p m).inventory pr l3) position (pt, w, site) =
      judge8 sc (Inventory.ofProgram pr l3 p) position (pt, w, site) := by
  have fmt := P.C.source
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  unfold judge8
  dsimp only
  rw [form_onto P h pt site cov]
  cases he : formTy sc pt site w with
  | error _ => rfl
  | ok t =>
    have known : ModuleTables.Known (key p m) t := by
      obtain ⟨n, f, d, ret, rfl⟩ := h
      exact covered_form_known P.C P.L ret (fun tok ht => tokCov_covered rfl (cov tok ht)) he
    dsimp only
    rw [InputInventory.type8Faults_eq R.inv known position site]

/-- The items a list of written types judges alike. -/
theorem judges_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (position : Option String) (items : List (Point × Modules.TyW × Site))
    (cov : ∀ x ∈ items, ∀ t ∈ x.2.1, TokCov sc.f (p.view sc.f) t) :
    items.flatMap (judge8 (onto (read p m).program sc) ((read p m).inventory pr l3) position) =
      items.flatMap (judge8 sc (Inventory.ofProgram pr l3 p) position) :=
  flatMap_congr' fun x hx => by
    obtain ⟨pt, w, s⟩ := x
    exact judge8_onto P h position (cov _ hx)

/-! ## Nested signature types -/

theorem fault8_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (root : Nat)
    (parent : Site) (tok : Nat) (w : Modules.TyW) (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    (do
      let (items, _) ← takeItems (w.length + 1) 1 w
      let item ← items.head?
      let site := ((onto (read p m).program sc).d.sitesAt root tok parent).argument
      let .ok t := formTy (onto (read p m).program sc) none site item | none
      type8Fault ((read p m).inventory pr l3) "type argument" site t : Option Modules.Rejection) =
    (do
      let (items, _) ← takeItems (w.length + 1) 1 w
      let item ← items.head?
      let site := (sc.d.sitesAt root tok parent).argument
      let .ok t := formTy sc none site item | none
      type8Fault (Inventory.ofProgram pr l3 p) "type argument" site t : Option Modules.Rejection) := by
  have fmt := P.C.source
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  -- Abstract inventories keep the kernel from unfolding them to compare.
  generalize (read p m).inventory pr l3 = ia at R ⊢
  generalize Inventory.ofProgram pr l3 p = ib at R ⊢
  simp only [onto_d]
  cases htk : takeItems (w.length + 1) 1 w with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some y =>
    obtain ⟨items, tl⟩ := y
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hh : items.head? with
    | none => simp only [Option.bind_none]
    | some item =>
      simp only [Option.bind_some]
      have icov : ∀ t ∈ item, TokCov sc.f (p.view sc.f) t := fun t ht =>
        cov t ((take_sub _ _ _ htk).2 item (List.mem_of_mem_head? hh) t ht)
      rw [form_onto P h none _ icov]
      cases he : formTy sc none (sc.d.sitesAt root tok parent).argument item with
      | error _ => dsimp only
      | ok t =>
        have known : ModuleTables.Known (key p m) t := by
          obtain ⟨n, f, d, ret, rfl⟩ := h
          exact covered_form_known P.C P.L ret (fun tok ht => tokCov_covered rfl (icov tok ht)) he
        simp only [InputInventory.type8Fault_eq R.inv known]

theorem nested8_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (root : Nat)
    (parent : Site) :
    ∀ (n tok : Nat) (w : Modules.TyW), (∀ t ∈ w, TokCov sc.f (p.view sc.f) t) →
      signatureType8Faults.nested (onto (read p m).program sc) ((read p m).inventory pr l3) root parent tok w n =
        signatureType8Faults.nested sc (Inventory.ofProgram pr l3 p) root parent tok w n := by
  intro n
  induction n with
  | zero => intro tok w _; simp only [signatureType8Faults.nested]
  | succ n ih =>
    intro tok w cov
    cases w with
    | nil => simp only [signatureType8Faults.nested]
    | cons head rest =>
      have covr : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := fun t ht => cov t (List.mem_cons_of_mem _ ht)
      have covw : ∀ t ∈ head :: rest, TokCov sc.f (p.view sc.f) t := cov
      cases head
      case fnArg q' k a =>
        simp only [signatureType8Faults.nested]
        cases htk : takeItems (rest.length + 1) (a + k) rest with
        | none => rfl
        | some y =>
          obtain ⟨its, tail⟩ := y
          dsimp only
          exact ih _ tail (fun t ht => covr t ((take_sub _ _ _ htk).1 t ht))
      all_goals
        simp only [signatureType8Faults.nested]
        rw [ih (tok + 1) rest covr]
        congr 1
        congr 1
        exact fault8_onto P h root parent tok _ covw

/-- A nested signature type's TYPE-8 reports. -/
theorem signatureType8Faults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (root : Nat) (parent : Site) (position : Option String) {w : Modules.TyW}
    (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    signatureType8Faults (onto (read p m).program sc) ((read p m).inventory pr l3) root parent position w =
      signatureType8Faults sc (Inventory.ofProgram pr l3 p) root parent position w := by
  have fmt := P.C.source
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  have tailcov : ∀ x ∈ w.tail, TokCov sc.f (p.view sc.f) x := fun x hx => cov x (List.mem_of_mem_tail hx)
  have nested := nested8_onto P h root parent w.tail.length 1 w.tail tailcov
  generalize (read p m).inventory pr l3 = ia at R nested ⊢
  generalize Inventory.ofProgram pr l3 p = ib at R nested ⊢
  unfold signatureType8Faults
  dsimp only
  rw [form_onto P h none parent cov]
  cases he : formTy sc none parent w with
  | error _ => dsimp only
  | ok t =>
    have known : ModuleTables.Known (key p m) t := by
      obtain ⟨n, f, d, ret, rfl⟩ := h
      exact covered_form_known P.C P.L ret (fun tok ht => tokCov_covered rfl (cov tok ht)) he
    dsimp only
    have outer : (position.bind fun pos => type8Fault ia pos
        ((onto (read p m).program sc).d.sitesAt root 0 parent).argument t).toList =
        (position.bind fun pos => type8Fault ib pos (sc.d.sitesAt root 0 parent).argument t).toList := by
      cases position with
      | none => simp only [Option.bind_none]
      | some pos => simp only [Option.bind_some, onto_d, InputInventory.type8Fault_eq R.inv known]
    have forms : argumentForms ia t = argumentForms ib t := InputInventory.argumentForms_eq R.inv known
    simp only [outer, forms]
    rw [nested]

/-! ## Const parameters' types -/

theorem constType8At_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (tok : Nat)
    (site : Site) {w : Modules.TyW} (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    constType8At (onto (read p m).program sc) ((read p m).inventory pr l3) tok site w =
      constType8At sc (Inventory.ofProgram pr l3 p) tok site w := by
  have fmt := P.C.source
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  generalize (read p m).inventory pr l3 = ia at R ⊢
  generalize Inventory.ofProgram pr l3 p = ib at R ⊢
  unfold constType8At
  rw [args_onto P.L fmt h none site false 1 cov]
  cases he : shapeArgs sc none site false 1 w with
  | error _ => dsimp only
  | ok r =>
    obtain ⟨xs, tail⟩ := r
    cases xs with
    | nil => rfl
    | cons a as =>
      cases as with
      | cons b bs => cases a <;> rfl
      | nil =>
        cases a with
        | ty t =>
          have known : ModuleTables.Known (key p m) t := by
            obtain ⟨n, f, d, ret, rfl⟩ := h
            exact covered_args_known P.C P.L ret (fun tok ht => tokCov_covered rfl (cov tok ht)) he t
              List.mem_cons_self
          dsimp only
          rw [InputInventory.type8Fault_eq R.inv known]
        | c b => rfl

theorem constVisit_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (root rawStart : Nat) :
    ∀ (w : Modules.TyW) (tok : Nat) (spans : List (Nat × Nat × Site)) (seen : ConstType8),
      (∀ t ∈ w, TokCov sc.f (p.view sc.f) t) →
      constType8Faults.visit (onto (read p m).program sc) ((read p m).inventory pr l3) root rawStart
          tok spans seen w =
        constType8Faults.visit sc (Inventory.ofProgram pr l3 p) root rawStart tok spans seen w := by
  intro w
  induction w with
  | nil => intro tok spans seen _; simp only [constType8Faults.visit]
  | cons head rest ih =>
    intro tok spans seen cov
    have covr : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := fun t ht => cov t (List.mem_cons_of_mem _ ht)
    cases head
    case fnArg q k a =>
      simp only [constType8Faults.visit, onto_d]
      exact ih _ _ _ covr
    all_goals
      simp only [constType8Faults.visit, onto_d]
      rw [constType8At_onto P h _ _ cov]
      exact ih _ _ _ covr

theorem constType8Faults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (root rawStart : Nat) {w : Modules.TyW} (cov : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t)
    (acc : ConstType8) :
    constType8Faults (onto (read p m).program sc) ((read p m).inventory pr l3) root rawStart w acc =
      constType8Faults sc (Inventory.ofProgram pr l3 p) root rawStart w acc := by
  unfold constType8Faults
  exact constVisit_onto P h root rawStart w 0 [] acc cov

/-- The const parameters' walk. -/
def checked8 (sc : NameScope) (inv : Inventory) (cs rs : Nat) (formals : List Modules.Generic) :
    ConstType8 :=
  (Modules.indexed formals).foldl (fun acc (i, g) => constType8Faults sc inv (cs + i) rs g.ty acc) {}

theorem checked8_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (cs rs : Nat)
    {formals : List Modules.Generic}
    (cov : ∀ g ∈ formals, ∀ t ∈ g.ty, TokCov sc.f (p.view sc.f) t) :
    checked8 (onto (read p m).program sc) ((read p m).inventory pr l3) cs rs formals =
      checked8 sc (Inventory.ofProgram pr l3 p) cs rs formals := by
  unfold checked8
  refine ModuleTables.foldl_congr _ fun acc x hx => ?_
  obtain ⟨i, g⟩ := x
  exact constType8Faults_onto P h _ _ (cov g (List.of_mem_zip hx).2) acc

/-! ## The written types of a declaration -/

/-- The items judged whole. -/
def wholeItems (d : DeclView) : List (Point × Modules.TyW × Site) :=
  d.writtenCalls.flatMap (fun (i, c) => (c.bare ++ c.targs).map fun w => (some i, w, c.site)) ++
  (Modules.indexed d.stmts).flatMap (fun (i, s) =>
    match s.kind with
    | .letDestr _ bare _ _ _ _ => bare.map fun w => (some i, w, s.site)
    | _ => []) ++
  ((d.bindsTo.map Prod.snd).getD []).map (fun w => (none, w, d.site)) ++
  d.entries.flatMap (fun e => e.targs.map fun w => (none, w, e.site)) ++
  d.initializerCalls.flatMap (fun c => c.bare.map fun w => (none, w, c.site))

/-- The arguments of raw function actuals. -/
def rawJudge (sc : NameScope) (inv : Inventory)
    (tokens : List (Point × Site × Modules.Path × Nat × Nat × Modules.TyW)) : List Staged :=
  tokens.flatMap fun (pt, site, _, k, a, rest) =>
    ((((fnArgumentItems k a rest).map fun (_, items, _) => items).getD []).map fun w =>
      (pt, w, site)).flatMap (judge8 sc inv (some "type argument"))

/-- The signature types' reports. -/
def sigFaults (sc : NameScope) (inv : Inventory) (start : Nat) : List Staged :=
  (Modules.indexed sc.d.signatureTypeRoots).flatMap fun (i, site, p, isResult) =>
    (signatureType8Faults sc inv (start + i) site
      (if isResult then some "result" else type8ParameterPosition p) p.ty).map fun r =>
        (Modules.Stage.semantic, r)

theorem writtenType8_shape (sc : NameScope) (inv : Inventory) :
    writtenType8Faults sc inv =
      (let d := sc.d
       let rawStart := if (d.header.generics.filter (·.kind == "const")).isEmpty then 0 else
         ((d.header.params ++ d.header.results).flatMap fun p => L3.rawIn none d.site p.ty).length
       let checked := checked8 sc inv (d.constHeader.length + d.applicationRoots.length) rawStart
         (d.header.generics.filter (·.kind == "const"))
       (wholeItems d).flatMap (judge8 sc inv (some "type argument")) ++
         rawJudge sc inv ((L3.rawTokens d).take rawStart) ++
         (checked.raw.toList.flatMap List.reverse).map (fun r => (Modules.Stage.semantic, r)) ++
         rawJudge sc inv ((L3.rawTokens d).drop (rawStart + checked.raw.size)) ++
         sigFaults sc inv d.constHeaderPrefix.length ++
         checked.types.reverse.map (fun r => (Modules.Stage.semantic, r)) ++
         (if d.constTy.isEmpty then [] else judge8 sc inv none (none, d.constTy, d.site))) := by
  rfl

theorem rawJudge_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    (tokens : List (Point × Site × Modules.Path × Nat × Nat × Modules.TyW))
    (sub : ∀ x ∈ tokens, x ∈ L3.rawTokens sc.d) :
    rawJudge (onto (read p m).program sc) ((read p m).inventory pr l3) tokens =
      rawJudge sc (Inventory.ofProgram pr l3 p) tokens := by
  have fmt := P.C.source
  unfold rawJudge
  refine flatMap_congr' fun x hx => ?_
  obtain ⟨pt, site, q, k, a, rest⟩ := x
  have restcov := raw_rest_cov fmt h (sub _ hx)
  dsimp only
  refine judges_onto P h _ _ fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
  cases hf : fnArgumentItems k a rest with
  | none =>
    rw [hf] at hw
    exact absurd hw List.not_mem_nil
  | some trip =>
    obtain ⟨qualifier, items, tail⟩ := trip
    rw [hf] at hw
    exact fun t ht => restcov t (fnArgument_sub hf w hw t ht)

theorem signature_root_item {d : DeclView} {site : Site} {par : Modules.Param} {isResult : Bool}
    (h : (site, par, isResult) ∈ d.signatureTypeRoots) :
    ∃ s, ((none : Point), par.ty, s) ∈ rawItems d := by
  unfold Modules.DeclView.signatureTypeRoots at h
  dsimp only at h
  have inSig : ∀ (s : Site) (sig : Modules.FnSigW),
      (site, par, isResult) ∈ (sig.params.map fun p => (s, p, false)) ++
        (sig.results.map fun p => (s, p, true)) → par ∈ sig.params ++ sig.results := by
    intro s sig hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      cases e
      exact List.mem_append_left _ hx
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      cases e
      exact List.mem_append_right _ hx
  rcases List.mem_append.mp h with h | h
  · obtain ⟨sig, hsig, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, hs⟩ := List.mem_filterMap.mp hsig
    exact ⟨_, InputTyping.formalMem hg hs (inSig _ _ hm)⟩
  · obtain ⟨mm, hmm, hm⟩ := List.mem_flatMap.mp h
    exact ⟨_, InputTyping.memberMem hmm (inSig _ _ hm)⟩

theorem sigFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) (start : Nat) :
    sigFaults (onto (read p m).program sc) ((read p m).inventory pr l3) start =
      sigFaults sc (Inventory.ofProgram pr l3 p) start := by
  have fmt := P.C.source
  unfold sigFaults
  rw [onto_d]
  refine flatMap_congr' fun x hx => ?_
  obtain ⟨i, site, par, isResult⟩ := x
  obtain ⟨s, mem⟩ := signature_root_item (List.of_mem_zip hx).2
  dsimp only
  rw [signatureType8Faults_onto P h _ _ _ (kept_items fmt h _ _ _ mem)]

theorem writtenType8Faults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    writtenType8Faults (onto (read p m).program sc) ((read p m).inventory pr l3) =
      writtenType8Faults sc (Inventory.ofProgram pr l3 p) := by
  have fmt := P.C.source
  have wcov : ∀ x ∈ wholeItems sc.d, ∀ t ∈ x.2.1, TokCov sc.f (p.view sc.f) t := by
    intro x hx
    obtain ⟨pt, w, s⟩ := x
    simp only [wholeItems, List.mem_append] at hx
    rcases hx with (((ha | hb) | hc) | hd) | he
    · obtain ⟨⟨i, c⟩, hc, hm⟩ := List.mem_flatMap.mp ha
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
      cases e
      exact written_call_cov fmt h hc _ hv
    · obtain ⟨⟨i, st⟩, hi, hm⟩ := List.mem_flatMap.mp hb
      have listed : (pt, w, s) ∈ sc.d.writtenTypes := by
        simp only [Modules.DeclView.writtenTypes]
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, st), hi, ?_⟩))
        refine List.mem_append_right _ ?_
        exact hm
      exact kept_items fmt h pt w s (InputTyping.writtenMem listed)
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp hc
      cases e
      cases hb : sc.d.bindsTo with
      | none =>
        rw [hb] at hv
        exact absurd hv List.not_mem_nil
      | some y =>
        obtain ⟨target, args⟩ := y
        rw [hb] at hv
        exact tokCov_of ((kept_args fmt h hb).1 _ hv)
    · obtain ⟨en, hen, hm⟩ := List.mem_flatMap.mp hd
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
      cases e
      exact entry_items_cov fmt h hen _ (List.mem_append_right _ hv)
    · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp he
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
      cases e
      exact init_cov fmt h hc _ hv
  have fcov : ∀ g ∈ sc.d.header.generics.filter (·.kind == "const"), ∀ t ∈ g.ty,
      TokCov sc.f (p.view sc.f) t := by
    intro g hg
    obtain ⟨hg', hk⟩ := List.mem_filter.mp hg
    exact kept_items fmt h _ _ _ (InputTyping.constGenericMem hg' hk)
  have ccov : sc.d.constTy.isEmpty = false → ∀ t ∈ sc.d.constTy, TokCov sc.f (p.view sc.f) t := by
    intro ne
    have listed : ((none : Point), sc.d.constTy, sc.d.site) ∈ sc.d.writtenTypes := by
      simp only [Modules.DeclView.writtenTypes]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      simp [ne]
    exact kept_items fmt h _ _ _ (InputTyping.writtenMem listed)
  rw [writtenType8_shape, writtenType8_shape]
  dsimp only [onto_d]
  simp only [checked8_onto P h _ _ fcov]
  refine append_eq (append_eq (append_eq (append_eq (append_eq (append_eq ?_ ?_) rfl) ?_) ?_) rfl) ?_
  · exact judges_onto P h _ _ wcov
  · exact rawJudge_onto P h _ (fun x hx => List.mem_of_mem_take hx)
  · exact rawJudge_onto P h _ (fun x hx => List.mem_of_mem_drop hx)
  · exact sigFaults_onto P h _
  · exact ite_congr rfl (fun _ => rfl) (fun ne => judge8_onto P h none (ccov (Bool.eq_false_iff.mpr ne)))

end Kernel.L3.ModuleInput
