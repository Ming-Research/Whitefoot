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
      targs := ?_
      bare := bareAgree
      targsKnown := ?_
      bareKnown := ?_ }
  · obtain ⟨n, f, d, ret, rfl⟩ := h
    exact typed_reads P.C P.L P.E P.hm ret cov hx
  · rw [targs]
    exact (args_agree P.L fmt sp h none c.site (items := []) fun w hw => nomatch hw).1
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
  have bareAgree := (args_agree P.L fmt sp h none c.site (init_cov fmt h hc)).1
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
      rw [ok.2]
    all_goals rfl

/-! ## TYPE-8 -/

/-- One written item's TYPE-8 reports. -/
def judge8 (sc : NameScope) (inv : Inventory) (position : Option String)
    (item : Point × Modules.TyW × Site) : List Staged :=
  match elabTy sc item.1 item.2.2 item.2.1 with
  | .ok t => (type8Faults inv position item.2.2 t).map fun r => (Modules.Stage.semantic, r)
  | .error _ => []

theorem covered_args_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {pt : Point} {s : Site} {inside : Bool} {k : Nat}
    {w : Modules.TyW} (cov : ∀ tok ∈ w, Covered (NameScope.of pr l3 p n f d) tok) {xs : List TArg}
    {rest : Modules.TyW} (ok : elabArgs (NameScope.of pr l3 p n f d) pt s inside k w = .ok (xs, rest)) :
    ArgsKnown (key p m) xs := by
  unfold elabArgs at ok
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
  rw [ty_onto P.L fmt h pt site cov]
  cases he : elabTy sc pt site w with
  | error _ => rfl
  | ok t =>
    have known : ModuleTables.Known (key p m) t := by
      obtain ⟨n, f, d, ret, rfl⟩ := h
      exact covered_written_known P.C P.L ret (fun tok ht => tokCov_covered rfl (cov tok ht)) he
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
      let .ok t := elabTy (onto (read p m).program sc) none site item | none
      type8Fault ((read p m).inventory pr l3) "type argument" site t : Option Modules.Rejection) =
    (do
      let (items, _) ← takeItems (w.length + 1) 1 w
      let item ← items.head?
      let site := (sc.d.sitesAt root tok parent).argument
      let .ok t := elabTy sc none site item | none
      type8Fault (Inventory.ofProgram pr l3 p) "type argument" site t : Option Modules.Rejection) := by
  have fmt := P.C.source
  have R : Reads (key p m) (onto (read p m).program sc) sc ((read p m).inventory pr l3)
      (Inventory.ofProgram pr l3 p) := by
    obtain ⟨n, f, d, ret, rfl⟩ := h
    exact P.reads ret
  cases htk : takeItems (w.length + 1) 1 w with
  | none => simp only [Option.bind_none]
  | some y =>
    obtain ⟨items, tl⟩ := y
    simp only [Option.bind_some]
    cases hh : items.head? with
    | none => simp only [Option.bind_none]
    | some item =>
      simp only [Option.bind_some]
      have icov : ∀ t ∈ item, TokCov sc.f (p.view sc.f) t := fun t ht =>
        cov t ((take_sub _ _ _ htk).2 item (List.mem_of_mem_head? hh) t ht)
      rw [ty_onto P.L fmt h none _ icov]
      cases he : elabTy sc none (sc.d.sitesAt root tok parent).argument item with
      | error _ => rfl
      | ok t =>
        have known : ModuleTables.Known (key p m) t := by
          obtain ⟨n, f, d, ret, rfl⟩ := h
          exact covered_written_known P.C P.L ret (fun tok ht => tokCov_covered rfl (icov tok ht)) he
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
  unfold signatureType8Faults
  dsimp only
  rw [ty_onto P.L fmt h none parent cov]
  cases he : elabTy sc none parent w with
  | error _ => rfl
  | ok t =>
    have known : ModuleTables.Known (key p m) t := by
      obtain ⟨n, f, d, ret, rfl⟩ := h
      exact covered_written_known P.C P.L ret (fun tok ht => tokCov_covered rfl (cov tok ht)) he
    dsimp only
    have outer : (position.bind fun pos => type8Fault ((read p m).inventory pr l3) pos
        ((onto (read p m).program sc).d.sitesAt root 0 parent).argument t).toList =
        (position.bind fun pos => type8Fault (Inventory.ofProgram pr l3 p) pos
        (sc.d.sitesAt root 0 parent).argument t).toList := by
      cases position with
      | none => rfl
      | some pos => simp only [Option.bind_some, InputInventory.type8Fault_eq R.inv known]; rfl
    have forms : argumentForms ((read p m).inventory pr l3) t =
        argumentForms (Inventory.ofProgram pr l3 p) t := InputInventory.argumentForms_eq R.inv known
    simp only [outer, forms]
    have tailcov : ∀ x ∈ w.tail, TokCov sc.f (p.view sc.f) x := fun x hx => cov x (List.mem_of_mem_tail hx)
    rw [nested8_onto P h root parent _ 1 w.tail tailcov]

end Kernel.L3.ModuleInput
