import Whitefoot.TypeProof.InputConstants
import Whitefoot.TypeProof.InputGroups
import Whitefoot.TypeProof.InputCalls
import Whitefoot.TypeProof.ExpansionReads
import Whitefoot.TypeProof.ArgumentRoots

/-! # The const slot reports on a module's restricted input (#1661)

`ConstSlot.faults` of every slot a kept declaration writes reads the same in
the restricted program and in the original. A slot reader looks up the
callee of a written application, the interface or binding a group names and
the const a term names. Every such lookup is covered in the declaration's
record, except the callee of a call that carries type arguments, which the
record covers as a group when it is spelt as a type. That callee's lookup in
the function role still agrees in both programs and finds only kept
declarations (`FnHead`), because a path the record lists reads nothing beyond
the record and a request's interface (`PathReads`). -/

namespace Kernel.L3.ModuleInput

open EntryChange (reading)
open Modules (ModId FileId DeclRef DeclView Generic)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

/-! ## Lookups in a role the record does not cover -/

theorem lookup_reached_ref (hs : SourceFormat p) (hm : m ∈ p.unitModules) (sp : Supply p m)
    {n : ModId} {f : FileId} {d : DeclView} (hret : retained p m n f d) {u : NameUse}
    (hq : u.path.root = .here ∨ u.path ∈ (p.view f).references n) {r : DeclRef} {d' : DeclView}
    {cls : DeclClass} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls)) :
    Reached p m r d' :=
  located_kept hs sp hret (found_located hl) fun k name e => by
    subst e
    exact found_reached_ref hs hm sp hret hq hl

/-- A member path's prefix names no module. -/
theorem member_prefix (fmt : SourceFormat p) {n : ModId} {f : FileId} {q g : Modules.Path}
    (hg : q.memberQualifier? = some g) :
    ∀ x, Modules.prefixModule p n f q.root q.comps.dropLast ≠ .module x := by
  intro x hx
  obtain ⟨reg, pre, hpath⟩ := prefix_ends hx
  have last : (q.comps.dropLast.getLast?.any Modules.isTypeId) = true := by
    unfold Modules.Path.memberQualifier? at hg
    split at hg
    · cases hg
    · split at hg
      · assumption
      · cases hg
  cases hl : q.comps.dropLast.getLast? with
  | none =>
    rw [hl] at last
    cases last
  | some s =>
    rw [hl] at last
    have ts : Modules.isTypeId s = true := last
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    have mem : s ∈ x.path := by
      rw [hpath, hys]
      simp
    unfold Modules.Program.isRegistered at reg
    rw [registered_ident fmt (List.contains_iff_mem.mp reg) s mem] at ts
    cases ts

theorem member_single {q g : Modules.Path} (hg : q.memberQualifier? = some g) : q.single? = none := by
  rcases q with ⟨root, comps⟩
  unfold Modules.Path.single?
  split
  · rename_i n _ hc
    change comps = [n] at hc
    subst hc
    simp [Modules.Path.memberQualifier?] at hg
  · rfl

/-- A member path resolves to nothing: it is no name written alone, and its
prefix names no module. -/
theorem member_unresolved (fmt : SourceFormat p) {n : ModId} {f : FileId} {q g : Modules.Path}
    (hg : q.memberQualifier? = some g) (pr : Modules.Params) (dom : Modules.Domain) :
    Modules.resolvePath pr p n f dom q = none := by
  unfold Modules.resolvePath
  rw [member_single hg]
  split
  · rfl
  · cases hx : Modules.prefixModule p n f q.root q.comps.dropLast with
    | module x => exact absurd hx (member_prefix fmt hg x)
    | unbound _ => rfl
    | unregistered _ => rfl

/-- The lookup of a member path finds no declaration. -/
theorem member_no_target (fmt : SourceFormat p) {sc : NameScope} (hp : sc.p = p) {u : NameUse}
    {g : Modules.Path} (hg : u.path.memberQualifier? = some g) {r : DeclRef} {d : DeclView}
    {cls : DeclClass} : lookup sc u ≠ .ok (.target (.decl r d) cls) := by
  intro hl
  have e := lookupExtendsResolve sc u _ _ hl
  split at e
  · obtain ⟨md, _, hres⟩ := e
    rw [hp, member_unresolved fmt hg] at hres
    cases hres
  · rename_i name heq
    rw [member_single hg] at heq
    cases heq

/-! ## The callee of a function argument -/

/-- A function argument's callee: its lookup in the function role agrees in
both programs, and what it finds is kept. -/
def FnHead (p : Modules.Program) (m : ModId) (sc : NameScope) (q : Modules.Path) : Prop :=
  ∀ pt s, Kernel.lookup (reading (read p m).program sc) (fnArgUse q pt s) = Kernel.lookup sc (fnArgUse q pt s) ∧
    ∀ r cd cls, Kernel.lookup sc (fnArgUse q pt s) = .ok (.target (.decl r cd) cls) → Reached p m r cd

theorem fnHead_cov (L : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true) :
    FnHead p m sc q := by
  intro pt s
  have c : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q pt s) = true := cov
  exact ⟨lookup_onto L h c, fun r cd cls hl => target_reached L h c hl⟩

theorem fnHead_ref (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules) {sc : NameScope}
    (h : Kept pr l3 p m sc) {q : Modules.Path}
    (hq : q.root = .here ∨ q ∈ (p.view sc.f).references sc.m)
    (hr : EntryChange.PathReads (read p m).program p sc.m sc.f q) : FnHead p m sc q := by
  have sp := supply C.source hm
  intro pt s
  obtain ⟨n, f, d, ret, rfl⟩ := h
  exact ⟨EntryChange.RecordReads.lookupEq (NameScope.of pr l3 p n f d)
      (retained_path_reads C.source sp ret) (u := fnArgUse q pt s) hr,
    fun r cd cls hl => lookup_reached_ref C.source hm sp ret (u := fnArgUse q pt s) hq hl⟩

/-- A callee the record covers as a group, though the function argument names
it in the function role. -/
theorem fnHead_group (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules) {sc : NameScope}
    (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none default) = true) :
    FnHead p m sc q := by
  have sp := supply C.source hm
  obtain ⟨n, f, d, ret, rfl⟩ := h
  have hq : q.root = .here ∨ q ∈ (p.view f).references n := by
    by_cases hr : q.root = .here
    · exact .inl hr
    · exact .inr (covered_ref cov hr (group_qualified q none default))
  exact fnHead_ref C hm ⟨n, f, d, ret, rfl⟩ hq (group_reads C.source sp ret cov)

theorem fnHead_member (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules) {sc : NameScope}
    (h : Kept pr l3 p m sc) {q g : Modules.Path} (hg : q.memberQualifier? = some g) :
    FnHead p m sc q := by
  have sp := supply C.source hm
  intro pt s
  exact ⟨member_onto C.source sp h (u := fnArgUse q pt s) hg, fun r cd cls hl =>
    absurd hl (member_no_target C.source h.p_eq (u := fnArgUse q pt s) hg)⟩

theorem fnHead_name (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true) :
    FnHead p m sc q := by
  cases hq : q.memberQualifier? with
  | none =>
    have c0 : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true := by
      simpa only [fnArgNameUse, hq] using cov
    exact fnHead_cov L h c0
  | some g => exact fnHead_member C hm h hq

/-! ## The tokens a slot reader reads -/

/-- A token whose lookups the slot readers make alike in both programs. -/
def TokOK (p : Modules.Program) (m : ModId) (sc : NameScope) : Modules.WTok → Prop
  | .name q _ => SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none default) = true
  | .fnArg q _ _ => FnHead p m sc q
  | _ => True

theorem tokOK_of_cov (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {sc : NameScope} (h : Kept pr l3 p m sc) {t : Modules.WTok}
    (hc : TokCov sc.f (p.view sc.f) t) : TokOK p m sc t := by
  cases t with
  | name q k => exact group_tok hc none default
  | fnArg q k a => exact fnHead_name C L hm h (fnArg_tok hc)
  | _ => trivial

/-- A root's head is read in a kept scope and the tokens after it are covered. -/
def RowOK (p : Modules.Program) (m : ModId) (sc : NameScope) (row : Point × Modules.TyW × Modules.Site) : Prop :=
  ∀ tok rest, row.2.1 = tok :: rest → TokOK p m sc tok ∧ ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t

theorem rowOK_cons {sc : NameScope} {pt : Point} {s : Modules.Site} {t : Modules.WTok} {ts : Modules.TyW}
    (hh : TokOK p m sc t) (ht : ∀ x ∈ ts, TokCov sc.f (p.view sc.f) x) :
    RowOK p m sc (pt, t :: ts, s) := by
  intro tok rest he
  have he' : t :: ts = tok :: rest := he
  cases he'
  exact ⟨hh, ht⟩

theorem rowOK_raw (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {sc : NameScope} (h : Kept pr l3 p m sc) {row : Point × Modules.TyW × Modules.Site}
    (hr : row ∈ rawItems sc.d) : RowOK p m sc row := by
  obtain ⟨pt, w, s⟩ := row
  have cov := kept_items C.source h pt w s hr
  intro tok rest he
  have he' : w = tok :: rest := he
  subst he'
  exact ⟨tokOK_of_cov C L hm h (cov _ List.mem_cons_self), fun t ht => cov t (List.mem_cons_of_mem _ ht)⟩

theorem cov_of_all {f : FileId} {r : Modules.RecordView} {w : Modules.TyW}
    (h : ∀ t ∈ w, TokCov f r t) : SourceRecord.tokensCovered f r w = true := by
  unfold SourceRecord.tokensCovered
  apply List.all_eq_true.mpr
  intro t ht
  have := h t ht
  unfold TokCov SourceRecord.tokensCovered at this
  simpa using this

theorem entryMem {d : DeclView} {e : Modules.BindEntry} (he : e ∈ d.entries) {w : Modules.TyW}
    (hw : w ∈ e.qualifier ++ e.targs) : (none, w, e.site) ∈ rawItems d := by
  simp only [rawItems, nonInitializerItems]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, hw, rfl⟩⟩

/-- A call that writes bare arguments names a type. -/
theorem bare_named {d : DeclView} (shape : SourceRecord.shape d = true) {j : Nat} {c : Modules.CallW}
    (hc : (j, c) ∈ d.writtenCalls) (hb : c.bare ≠ []) : InputTyping.typeNamed c = true := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have call := List.all_eq_true.mp shape.2.2.2.2.2.2.2.2.1 (j, c) hc
  try dsimp only at call
  simp only [Bool.and_eq_true] at call
  have ha := call.1.1.1
  split at ha
  · rename_i he
    exfalso
    simp only [List.isEmpty_iff] at he
    exact hb he.1
  · have tp : (SourceRecord.pathShape c.callee && Modules.isTypeId (c.callee.comps.getLast?.getD "")) = true := ha
    have it := (Bool.and_eq_true_iff.mp tp).2
    have e : isTypeSpelling ((c.callee.comps.getLast?).getD "") = true := it
    unfold InputTyping.typeNamed
    rw [e]
    exact Bool.or_true _

/-- A destructuring writes no type arguments and its type is covered as a group. -/
theorem destr_facts (C : Checked pr l3 p u0) {sc : NameScope} (h : Kept pr l3 p m sc)
    {s : Modules.StmtW} (hs : s ∈ sc.d.stmts) {q : Modules.Path} {args : List Modules.TyW}
    {a b c e : _} (hk : s.kind = .letDestr q args a b c e) :
    SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none default) = true ∧ args = [] := by
  have hd := (mem_moduleDecls (retained_decl h.ret)).2
  have all := C.source.paths sc.f sc.d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  have c1 := List.all_eq_true.mp all.2.2.2.2.2.2.2.2 s hs
  rw [hk] at c1
  have fmt := C.source.shape sc.f sc.d hd
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
  have c2 := List.all_eq_true.mp fmt.2.2.2.2.2.2.2.2.2 s hs
  rw [hk] at c2
  simp only [Bool.and_eq_true] at c2
  exact ⟨c1, List.isEmpty_iff.mp c2.2.2⟩

/-- Every root of a kept declaration is read alike in both programs. -/
theorem constRoots_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {sc : NameScope} (h : Kept pr l3 p m sc) : ∀ row ∈ sc.d.constRoots, RowOK p m sc row := by
  have fmt := C.source
  have hd := (mem_moduleDecls (retained_decl h.ret)).2
  have raw : ∀ {row}, row ∈ rawItems sc.d → RowOK p m sc row := fun hr => rowOK_raw C L hm h hr
  intro row hrow
  simp only [Modules.DeclView.constRoots, List.mem_append] at hrow
  rcases hrow with ((hhead | happ) | hgen) | hsuf
  · -- the header roots
    rw [ArgumentExpansion.header_eq] at hhead
    rcases List.mem_append.mp hhead with hb | ht
    · obtain ⟨⟨q, args⟩, hx, rfl⟩ := List.mem_map.mp hb
      cases hbi : sc.d.bindsTo with
      | none => rw [hbi] at hx; simp at hx
      | some y =>
        rw [hbi] at hx
        have e : (q, args) = y := by simpa using hx
        subst e
        obtain ⟨cov, gcov⟩ := kept_args fmt h hbi
        refine rowOK_cons (t := Modules.WTok.name q args.length) gcov fun t ht => ?_
        obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
        exact tokCov_of (cov w hw) t htw
    · unfold ArgumentExpansion.headerTypes at ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
            exact raw (InputTyping.paramMem hx)
          · obtain ⟨⟨site, x, b⟩, hx, rfl⟩ := List.mem_map.mp ht
            refine raw (InputTyping.rootMem (root := (site, x.ty)) ?_)
            exact List.mem_append_right _ (List.mem_map.mpr ⟨(site, x, b), hx, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
          exact raw (InputTyping.fieldMem hx)
      · split at ht
        · cases ht
        · rename_i hne
          rw [List.mem_singleton] at ht
          subst ht
          exact raw (const_mem (by simpa using hne))
  · -- the applications
    simp only [Modules.DeclView.applicationRoots, List.mem_append] at happ
    rcases happ with ((hinit | hcall) | hdestr) | hentry
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hinit
      apply raw
      simp only [rawItems]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · obtain ⟨⟨j, c⟩, hc, hrow⟩ := List.mem_flatMap.mp hcall
      try dsimp only at hrow
      have call := call_cov fmt hd hc
      have items : ∀ w ∈ c.bare ++ c.targs, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t :=
        fun w hw => kept_items fmt h _ w _ (call_mem hc hw)
      rcases List.mem_append.mp hrow with h1 | h2
      · split at h1
        · cases h1
        · rw [List.mem_singleton] at h1
          subst h1
          refine rowOK_cons (t := Modules.WTok.fnArg c.callee c.targs.length) ?_ fun t ht => ?_
          · cases hty : InputTyping.typeNamed c
            · exact fnHead_cov L h (call.2 hty)
            · exact fnHead_group C hm h (call.1 hty)
          · obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
            exact items w (List.mem_append_right _ hw) t htw
      · split at h2
        · cases h2
        · rename_i hne
          rw [List.mem_singleton] at h2
          subst h2
          have named : InputTyping.typeNamed c = true :=
            bare_named (fmt.shape sc.f sc.d hd) hc (fun e => hne (List.isEmpty_iff.mpr e))
          refine rowOK_cons (t := Modules.WTok.name c.callee c.bare.length) (call.1 named) fun t ht => ?_
          obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
          exact items w (List.mem_append_left _ hw) t htw
    · obtain ⟨⟨i, s⟩, hs, hrow⟩ := List.mem_flatMap.mp hdestr
      try dsimp only at hrow
      split at hrow
      · rename_i q args a b c e hk
        rw [List.mem_singleton] at hrow
        subst hrow
        obtain ⟨gc, nil⟩ := destr_facts C h (BindingProjection.mem_of_indexed hs) hk
        subst nil
        exact rowOK_cons (t := Modules.WTok.name q 0) gc (fun t ht => by simp at ht)
      · cases hrow
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hentry
      have all := fmt.paths sc.f sc.d hd
      simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
      have ecov := List.all_eq_true.mp all.2.2.1 e he
      refine rowOK_cons (t := Modules.WTok.fnArg e.fn e.targs.length e.qualifier.length)
        (fnHead_name C L hm h ecov) fun t ht => ?_
      obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
      exact kept_items fmt h _ w _ (entryMem he hw) t htw
  · -- the const generics' types
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgen
    obtain ⟨hg, hk⟩ := List.mem_filter.mp hg
    exact raw (InputTyping.constGenericMem hg hk)
  · -- the literal suffixes
    obtain ⟨⟨i, s⟩, hs, hrow⟩ := List.mem_flatMap.mp hsuf
    try dsimp only at hrow
    apply raw
    apply InputTyping.writtenMem
    simp only [Modules.DeclView.writtenTypes]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(i, s), hs, List.mem_append_left _ hrow⟩))

/-! ## Parameters read through a function or a type -/

theorem expand_at (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef} {cd : DeclView} (reach : Reached p m r cd)
    {csc : NameScope} (loc : Kernel.scopeOf sc r cd = some csc) :
    expandParams (reading (read p m).program csc) cd.header.generics = expandParams csc cd.header.generics := by
  have nd : csc.d = cd := (FullArguments.source_key loc).1
  have nk := reach.kept h.prog loc
  obtain ⟨n', f', d', ret', rfl⟩ := nk
  have nd' : d' = cd := nd
  subst nd'
  exact params_eq C L E ret'

theorem nominalParams_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path} {pt : Point}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none default) = true) :
    nominalParams (reading (read p m).program sc) q pt = nominalParams sc q pt := by
  have cov' : SourceRecord.roleCovered sc.f (p.view sc.f)
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } = true :=
    nominal_covered rfl rfl rfl cov
  unfold nominalParams
  simp only [lookup_onto L h cov']
  cases hl : Kernel.lookup sc
      { typeNameUse q pt default with admits := .interface :: (typeNameUse q pt default).admits } with
  | error => rfl
  | ok x =>
    cases x with
    | «local» => rfl
    | target t cls =>
      cases t with
      | decl r d =>
        have reach := target_reached L h cov' hl
        try dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : Kernel.scopeOf sc r d with
        | none => rfl
        | some nsc => exact expand_at C L E h reach hs
      | _ => rfl

theorem functionParams_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path} (hd : FnHead p m sc q)
    (pt : Point) (s : Modules.Site) :
    functionParams (reading (read p m).program sc) (fnArgUse q pt s) = functionParams sc (fnArgUse q pt s) := by
  obtain ⟨hl, hr⟩ := hd pt s
  unfold functionParams
  rw [hl]
  cases hx : Kernel.lookup sc (fnArgUse q pt s) with
  | error => rfl
  | ok x =>
    cases x with
    | «local» => rfl
    | target t cls =>
      cases t with
      | decl r cd =>
        have reach := hr r cd cls hx
        try dsimp only
        rw [scopeOf_onto h.p_eq reach]
        cases hs : Kernel.scopeOf sc r cd with
        | none => rfl
        | some csc => exact expand_at C L E h reach hs
      | _ => rfl

/-! ## Const positions at another fuel -/

theorem position_bound (L : Lookups pr l3 p m) (fmt : SourceFormat p) {sc : NameScope}
    (h : Kept pr l3 p m sc) (j : Nat) :
    bindingConst (FullArguments.bound (read p m).program) (reading (read p m).program sc) j =
      (bindingConst (FullArguments.bound p) sc j).map fun x => (reading (read p m).program x.1, x.2) := by
  obtain ⟨n, f, d, ret, rfl⟩ := h
  have kb : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, ret, rfl⟩
  obtain ⟨hf, hd⟩ := mem_moduleDecls (retained_decl ret)
  have memP := FullArguments.decl_key hf hd pr l3
  obtain ⟨hfQ, hdQ⟩ := mem_moduleDecls (restricted_decl L ret)
  have memQ := FullArguments.decl_key hfQ hdQ pr l3
  let N := max (FullArguments.bound (read p m).program) (FullArguments.bound p)
  have sa : bindingConst N (NameScope.of pr l3 (read p m).program n f d) j =
      bindingConst (FullArguments.bound (read p m).program) (NameScope.of pr l3 (read p m).program n f d) j :=
    ExpansionFuel.position_settled memQ (Nat.le_max_left _ _) j
  have sb : bindingConst N (NameScope.of pr l3 p n f d) j =
      bindingConst (FullArguments.bound p) (NameScope.of pr l3 p n f d) j :=
    ExpansionFuel.position_settled memP (Nat.le_max_right _ _) j
  show bindingConst (FullArguments.bound (read p m).program)
      (NameScope.of pr l3 (read p m).program n f d) j = _
  rw [← sa, ← sb]
  exact position_onto L fmt N [] j kb

/-- The scope a const position ends in is kept. -/
theorem position_kept (L : Lookups pr l3 p m) (fmt : SourceFormat p) :
    ∀ (n : Nat) (seen : List FullArguments.Key) {src : NameScope} (j : Nat) {s : NameScope} {k : Nat}
      {c : Modules.ConstW}, Kept pr l3 p m src → bindingConstFrom n seen src j = some (s, k, c) →
      Kept pr l3 p m s := by
  intro n
  induction n with
  | zero => intro seen src j s k c _ e; simp [bindingConstFrom] at e
  | succ n ih =>
    intro seen src j s k c h e
    simp only [bindingConstFrom] at e
    by_cases old : FullArguments.key src ∈ seen
    · simp [old] at e
    · simp only [old, ↓reduceIte] at e
      cases hb : src.d.bindsTo with
      | none => simp [hb] at e
      | some y =>
        obtain ⟨target, args⟩ := y
        simp only [hb, Option.bind_eq_bind, Option.bind_some] at e
        have cov := (kept_args fmt h hb).1
        cases hs : (Kernel.constSteps src none 1 args)[j]? with
        | none => simp [hs] at e
        | some st =>
          cases st with
          | direct tok c' =>
            simp only [hs] at e
            cases e
            exact h
          | other => simp [hs] at e
          | binding t nxt k' =>
            simp only [hs] at e
            exact ih _ k' (constSteps_kept L h cov (List.mem_of_getElem? hs)) e

/-! ## Slots -/

/-- A slot read in another program. -/
def ontoSlot (q : Modules.Program) (s : ConstSlot) : ConstSlot := { s with source := reading q s.source }

/-- The restricted program's slots are the original's read in it, each from a
kept scope. -/
def SlotsOf (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (a b : List ConstSlot) : Prop :=
  a = b.map (ontoSlot (read p m).program) ∧ ∀ s ∈ b, Kept pr l3 p m s.source

theorem SlotsOf.nil : SlotsOf pr l3 p m [] [] := ⟨rfl, fun _ h => by cases h⟩

theorem SlotsOf.append {a b c d : List ConstSlot} (h1 : SlotsOf pr l3 p m a b)
    (h2 : SlotsOf pr l3 p m c d) : SlotsOf pr l3 p m (a ++ c) (b ++ d) :=
  ⟨by rw [List.map_append, h1.1, h2.1], fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact h1.2 s hs
    · exact h2.2 s hs⟩

theorem SlotsOf.flatMap {ι : Type} (l : List ι) (F G : ι → List ConstSlot)
    (h : ∀ x ∈ l, SlotsOf pr l3 p m (F x) (G x)) : SlotsOf pr l3 p m (l.flatMap F) (l.flatMap G) := by
  induction l with
  | nil => exact SlotsOf.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact SlotsOf.append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem stepSlot_onto (L : Lookups pr l3 p m) (fmt : SourceFormat p) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (parent : Modules.Site) (root head : Nat) (ps : List XParam)
    (j : Nat) {step : ConstStep} (hk : ∀ t src k, step = .binding t src k → Kept pr l3 p m src) :
    stepSlot (reading (read p m).program sc) pt parent root head ps j (stepOnto (read p m).program step) =
      (stepSlot sc pt parent root head ps j step).map (ontoSlot (read p m).program) := by
  cases step with
  | direct tok c => rfl
  | other => rfl
  | binding tok src k =>
    have hs := hk tok src k rfl
    have e : bindingConst (FullArguments.bound (reading (read p m).program sc).p) (reading (read p m).program src) k =
        (bindingConst (FullArguments.bound sc.p) src k).map fun x => (reading (read p m).program x.1, x.2) := by
      rw [h.p_eq]
      exact position_bound L fmt hs k
    simp only [stepOnto, stepSlot, e]
    cases hb : bindingConst (FullArguments.bound sc.p) src k with
    | none => rfl
    | some x =>
      obtain ⟨owner, atTok, c⟩ := x
      rfl

theorem stepSlot_kept (L : Lookups pr l3 p m) (fmt : SourceFormat p) {sc : NameScope}
    (h : Kept pr l3 p m sc) {pt : Point} {parent : Modules.Site} {root head : Nat} {ps : List XParam}
    {j : Nat} {step : ConstStep} (hk : ∀ t src k, step = .binding t src k → Kept pr l3 p m src)
    {s : ConstSlot} (hs : stepSlot sc pt parent root head ps j step = some s) :
    Kept pr l3 p m s.source := by
  cases step with
  | direct tok c =>
    simp only [stepSlot] at hs
    cases hs
    exact h
  | other => simp [stepSlot] at hs
  | binding tok src k =>
    simp only [stepSlot] at hs
    obtain ⟨⟨owner, atTok, c⟩, hb, e⟩ := Option.map_eq_some_iff.mp hs
    cases e
    exact position_kept L fmt _ _ k (hk tok src k rfl) hb

theorem applicationSlots_ok (L : Lookups pr l3 p m) (fmt : SourceFormat p) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (parent : Modules.Site) (root head : Nat) (ps : List XParam)
    (items : List Modules.TyW)
    (cov : ∀ w ∈ items, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true) :
    SlotsOf pr l3 p m (applicationSlots (reading (read p m).program sc) pt parent root head ps items)
      (applicationSlots sc pt parent root head ps items) := by
  have kept : ∀ (j : Nat) (step : ConstStep),
      (j, step) ∈ Modules.indexed (Kernel.constSteps sc pt (head + 1) items) →
      ∀ t src k, step = .binding t src k → Kept pr l3 p m src := by
    intro j step hx t src k e
    subst e
    exact constSteps_kept L h cov (BindingProjection.mem_of_indexed hx)
  refine ⟨?_, ?_⟩
  · unfold applicationSlots
    rw [constSteps_onto L fmt h pt items (head + 1) cov, EntryChange.indexedMap, List.filterMap_map,
      List.map_filterMap]
    refine EntryChange.filterMap_agree fun x hx => ?_
    obtain ⟨j, step⟩ := x
    exact stepSlot_onto L fmt h pt parent root head ps j (kept j step hx)
  · intro s hs
    unfold applicationSlots at hs
    obtain ⟨⟨j, step⟩, hx, hst⟩ := List.mem_filterMap.mp hs
    exact stepSlot_kept L fmt h (kept j step hx) hst

theorem slotsAt_name (sc : NameScope) (pt : Point) (site : Modules.Site) (root head : Nat)
    (q : Modules.Path) (k : Nat) (rest : Modules.TyW) :
    slotsAt sc pt site root head (.name q k) rest =
      if k == 0 then [] else
      match takeItems (rest.length + 1) k rest with
      | none => []
      | some (items, _) =>
        if head != 0 && (groupTarget sc pt site q).isSome then []
        else applicationSlots sc pt site root head (nominalParams sc q pt) items := rfl

theorem slotsAt_fnArg (sc : NameScope) (pt : Point) (site : Modules.Site) (root head : Nat)
    (q : Modules.Path) (k : Nat) (rest : Modules.TyW) :
    slotsAt sc pt site root head (.fnArg q k 0) rest =
      if k == 0 then [] else
      match takeItems (rest.length + 1) k rest with
      | none => []
      | some (items, _) =>
        applicationSlots sc pt site root head (functionParams sc (fnArgUse q pt site)) items := by
  first | rfl | simp [slotsAt]

theorem slotsAt_fnArg_ne (sc : NameScope) (pt : Point) (site : Modules.Site) (root head : Nat)
    (q : Modules.Path) (k a : Nat) (rest : Modules.TyW) (h : a ≠ 0) :
    slotsAt sc pt site root head (.fnArg q k a) rest = [] := by
  cases a with
  | zero => exact absurd rfl h
  | succ a => first | rfl | simp [slotsAt]

theorem slotsAt_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site) (root head : Nat)
    {tok : Modules.WTok} {rest : Modules.TyW} (ho : TokOK p m sc tok)
    (hc : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t) :
    SlotsOf pr l3 p m (slotsAt (reading (read p m).program sc) pt site root head tok rest)
      (slotsAt sc pt site root head tok rest) := by
  have items_cov : ∀ k items r, takeItems (rest.length + 1) k rest = some (items, r) →
      ∀ w ∈ items, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true := by
    intro k items r ht w hw
    obtain ⟨_, sub⟩ := take_sub (rest.length + 1) k rest ht
    exact cov_of_all fun t htw => hc t (sub w hw t htw)
  cases tok with
  | name q k =>
    have gc : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q pt site) = true := ho
    rw [slotsAt_name, slotsAt_name]
    by_cases hk : (k == 0) = true
    · simp only [hk, ↓reduceIte]
      exact SlotsOf.nil
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases ht : takeItems (rest.length + 1) k rest with
      | none => exact SlotsOf.nil
      | some x =>
        obtain ⟨items, r⟩ := x
        try dsimp only
        rw [groupTarget_onto L h gc, nominalParams_eq C L E h ho]
        by_cases hg : (head != 0 && (groupTarget sc pt site q).isSome) = true
        · simp only [hg, ↓reduceIte]
          exact SlotsOf.nil
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
          exact applicationSlots_ok L C.source h pt site root head _ items (items_cov k items r ht)
  | fnArg q k a =>
    by_cases ha : a = 0
    · subst ha
      rw [slotsAt_fnArg, slotsAt_fnArg]
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte]
        exact SlotsOf.nil
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        cases ht : takeItems (rest.length + 1) k rest with
        | none => exact SlotsOf.nil
        | some x =>
          obtain ⟨items, r⟩ := x
          try dsimp only
          rw [functionParams_eq C L E h ho pt site]
          exact applicationSlots_ok L C.source h pt site root head _ items (items_cov k items r ht)
    · rw [slotsAt_fnArg_ne _ _ _ _ _ _ _ _ _ ha, slotsAt_fnArg_ne _ _ _ _ _ _ _ _ _ ha]
      exact SlotsOf.nil
  | prim _ => exact SlotsOf.nil
  | const _ => exact SlotsOf.nil
  | run => exact SlotsOf.nil

theorem slotsIn_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    (site : Modules.Site) (root : Nat) :
    ∀ (rest : Modules.TyW) (tok : Modules.WTok) (head : Nat), TokOK p m sc tok →
      (∀ t ∈ rest, TokCov sc.f (p.view sc.f) t) →
      SlotsOf pr l3 p m (slotsIn (reading (read p m).program sc) pt site root head (tok :: rest))
        (slotsIn sc pt site root head (tok :: rest))
  | [], tok, head, ho, hc => by
    show SlotsOf pr l3 p m (slotsAt (reading (read p m).program sc) pt site root head tok [] ++ [])
      (slotsAt sc pt site root head tok [] ++ [])
    exact SlotsOf.append (slotsAt_ok C L E h pt site root head ho hc) SlotsOf.nil
  | x :: rest, tok, head, ho, hc => by
    show SlotsOf pr l3 p m
      (slotsAt (reading (read p m).program sc) pt site root head tok (x :: rest) ++
        slotsIn (reading (read p m).program sc) pt site root (head + 1) (x :: rest))
      (slotsAt sc pt site root head tok (x :: rest) ++ slotsIn sc pt site root (head + 1) (x :: rest))
    exact SlotsOf.append (slotsAt_ok C L E h pt site root head ho hc)
      (slotsIn_ok C L E hm h pt site root rest x (head + 1)
        (tokOK_of_cov C L hm h (hc x List.mem_cons_self))
        (fun t ht => hc t (List.mem_cons_of_mem _ ht)))

/-- The slots of a kept declaration in the restricted program are the original's
read there. -/
theorem constSlots_ok (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {sc : NameScope} (h : Kept pr l3 p m sc) :
    SlotsOf pr l3 p m (sc.d.constSlots (reading (read p m).program sc)) (sc.d.constSlots sc) := by
  have rows := constRoots_ok C L hm h
  unfold Modules.DeclView.constSlots
  refine SlotsOf.flatMap _ _ _ fun x hx => ?_
  obtain ⟨root, pt, w, s⟩ := x
  have ok := rows (pt, w, s) (BindingProjection.mem_of_indexed hx)
  cases w with
  | nil => exact SlotsOf.nil
  | cons tok rest =>
    obtain ⟨ho, hc⟩ := ok tok rest rfl
    exact slotsIn_ok C L E hm h pt s root rest tok 0 ho hc

/-! ## What a slot reports -/

theorem ctermSymbolic_onto (L : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    (pt : Point) (site : Modules.Site) (t : Modules.CTerm) :
    ctermSymbolic (reading (read p m).program sc) pt site t = ctermSymbolic sc pt site t := by
  cases t with
  | num _ => rfl
  | name s =>
    have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (constNameUse s pt site) = true :=
      PartTypes.single_covered _ _ _ rfl
    simp only [ctermSymbolic, lookup_onto L h cov]

theorem constNameInt_onto (L : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    (pt : Point) (site : Modules.Site) :
    constNameInt (reading (read p m).program sc) pt site = constNameInt sc pt site := by
  funext s
  have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (constNameUse s pt site) = true :=
    PartTypes.single_covered _ _ _ rfl
  unfold constNameInt
  rw [lookup_onto L h cov]
  cases hl : Kernel.lookup sc (constNameUse s pt site) with
  | error => rfl
  | ok x =>
    cases x with
    | «local» => rfl
    | target t cls =>
      cases t with
      | decl r d => exact constInt_onto L h.prog (target_reached L h cov hl)
      | _ => rfl

theorem const4Fault_onto (L : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    (pt : Point) (site : Modules.Site) (ty : Option Ty) (c : Modules.ConstW) (a : CArg) :
    const4Fault (reading (read p m).program sc) pt site ty c a = const4Fault sc pt site ty c a := by
  unfold const4Fault
  rw [constNameInt_onto L h pt site]

theorem constTermFault_onto (L : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    (pt : Point) (site : Modules.Site) (c : Modules.ConstW) :
    constTermFault (reading (read p m).program sc) pt site c = constTermFault sc pt site c := by
  have term : ctermFault (reading (read p m).program sc) pt site = ctermFault sc pt site := by
    funext t
    cases t with
    | num _ => rfl
    | name s => simp only [ctermFault, ctermInt, constNameInt_onto L h pt site]
  unfold constTermFault
  rw [term]

theorem constParamTy_onto (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (ret : retained p m n f d) (name : String) :
    constParamTy (NameScope.of pr l3 (read p m).program n f d) name =
      constParamTy (NameScope.of pr l3 p n f d) name := by
  have e1 : (NameScope.of pr l3 (read p m).program n f d).d = d := rfl
  have e2 : (NameScope.of pr l3 p n f d).d = d := rfl
  unfold constParamTy
  rw [e1, e2, params_eq C L E ret]

theorem ctermTy_onto (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    (site : Modules.Site) (t : Modules.CTerm) :
    ctermTy (reading (read p m).program sc) pt site t = ctermTy sc pt site t := by
  cases t with
  | num _ => rfl
  | name s =>
    have cov : SourceRecord.roleCovered sc.f (p.view sc.f) (constNameUse s pt site) = true :=
      PartTypes.single_covered _ _ _ rfl
    have hl0 := lookup_onto L h cov
    obtain ⟨n, f, d, ret, rfl⟩ := h
    simp only [ctermTy]
    rw [hl0]
    cases hl : Kernel.lookup (NameScope.of pr l3 p n f d) (constNameUse s pt site) with
    | error => rfl
    | ok x =>
      cases x with
      | «local» l => exact constParamTy_onto C L E ret l.name
      | target t cls =>
        cases t with
        | decl r dv =>
          cases r with
          | decl mm nn =>
            cases cls <;> first | exact named_const_type C L E hm ret cov hl | rfl
          | prel _ => rfl
        | _ => rfl

theorem constSemantics_onto (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {sc : NameScope} (h : Kept pr l3 p m sc) (c : Modules.ConstW)
    (ty : Option Ty) (pt : Point) (sites : Modules.ArgumentSites) :
    constSemantics (reading (read p m).program sc) c ty pt sites = constSemantics sc c ty pt sites := by
  have tyEq : ∀ site t, ctermTy (reading (read p m).program sc) pt site t = ctermTy sc pt site t :=
    fun site t => ctermTy_onto C L E hm h pt site t
  have symEq : ∀ site t, ctermSymbolic (reading (read p m).program sc) pt site t = ctermSymbolic sc pt site t :=
    fun site t => ctermSymbolic_onto L h pt site t
  have faultEq : ∀ site (ty' : Option Ty) (a : CArg),
      const4Fault (reading (read p m).program sc) pt site ty' c a = const4Fault sc pt site ty' c a :=
    fun site ty' a => const4Fault_onto L h pt site ty' c a
  have symFn : ∀ site, ctermSymbolic (reading (read p m).program sc) pt site = ctermSymbolic sc pt site :=
    fun site => funext (symEq site)
  simp only [constSemantics, tyEq, symFn, const_onto L h, faultEq, constTermFault_onto L h]

/-- The const slot reports of a declaration the input keeps. -/
theorem slots_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) (f : FileId) (d : DeclView) (hd : (f, d) ∈ moduleDecls p m) :
    ((NameScope.of pr l3 (read p m).program m f d).d.constSlots
        (NameScope.of pr l3 (read p m).program m f d)).flatMap ConstSlot.faults =
      ((NameScope.of pr l3 p m f d).d.constSlots (NameScope.of pr l3 p m f d)).flatMap ConstSlot.faults := by
  have ret : retained p m m f d := Or.inl ⟨rfl, hd⟩
  have h : Kept pr l3 p m (NameScope.of pr l3 p m f d) := ⟨m, f, d, ret, rfl⟩
  obtain ⟨e1, e2⟩ := constSlots_ok C L E hm h
  refine (congrArg (List.flatMap ConstSlot.faults) e1).trans ?_
  exact flatMap_map_ext _ _ _ _ fun s hs => constSemantics_onto C L E hm (e2 s hs) s.value s.receiver s.point s.sites

theorem rawIn_rest {pt0 : Point} {s0 : Modules.Site} {pt : Point} {s : Modules.Site} {q : Modules.Path} {k a : Nat}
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
    {s : Modules.Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, s, q, k, a, rest) ∈ rawTokens sc.d) : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := by
  unfold rawTokens at hx
  obtain ⟨⟨i, pt', s', q', k', a', rest'⟩, hi, e⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨⟨pt0, w, s0⟩, hw, hin⟩ := List.mem_flatMap.mp (List.of_mem_zip hi).2
  exact fun t ht => kept_items fmt h pt0 w s0 hw t (rawIn_rest hin t ht)

end Kernel.L3.ModuleInput

namespace Kernel

/-- A module's restricted input has the original's const slot reports, and its
CONST-2 passing carries to the original program. -/
theorem moduleConstantReports : ModuleConstantReports :=
  fun _ _ _ _ C _ hm L E T _ O =>
    ⟨fun f d hd => L3.ModuleInput.slots_agree C L E hm f d hd,
      L3.ModuleInput.constants_transport C L E T O hm⟩

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.L3.ModuleInput.idx_mem :
    type_of% @Kernel.L3.BindingProjection.mem_of_indexed := @Kernel.L3.BindingProjection.mem_of_indexed

theorem Kernel.L3.ModuleInput.indexed_map :
    type_of% @Kernel.EntryChange.indexedMap := @Kernel.EntryChange.indexedMap

section
namespace Kernel.L3.ModuleInput
open Modules (ModId FileId DeclRef DeclView Generic)
theorem zip_map_right' {α β : Type} (g : α → β) :
    ∀ (ns : List Nat) (l : List α), ns.zip (l.map g) = (ns.zip l).map fun x => (x.1, g x.2) := by
  intros; exact List.zip_map_right ..
end Kernel.L3.ModuleInput
end
