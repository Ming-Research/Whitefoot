module

import all Init.Data.Repr
public import Whitefoot.TypeProof.PartTypes
public import Whitefoot.TypeProof.ElaboratedShapes
public import Whitefoot.TypeProof.TypingState
public import Whitefoot.TypeProof.Sources

/-! # Field types from module verdicts

Fields enter the inventory from the fixed declarations or from a written
struct or enum. Their types must already be applied and scoped before
the inventory can be used as a well-formed one. -/

@[expose] public section


namespace Kernel.L3.ModuleFields

open Modules (DeclView Generic LocalName Site TyW FieldView)
open PartTypes

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

/-! ## The fixed declarations -/

theorem fixed_find {id : DeclId} {d : Decl}
    (found : (Inventory.of []).find? id = some d) :
    (Inventory.ofProgram pr l3 p).find? id = some d := by
  unfold Inventory.find? Inventory.of at found
  simp only [List.map_nil, List.append_nil] at found
  obtain ⟨pair, h, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold Inventory.find? Inventory.ofProgram Inventory.ofNominals
  rw [List.find?_append, h]
  rfl

/-- The fixed rows use type parameters, u64 and applications of fixed
declarations with no const arguments. Check every nested application
against the same prefix, including those inside the host fields. -/
def fixedHead (n : Nat) : Ty → Bool
  | .param j => decide (j < n)
  | .int b s => b == 64 && !s
  | .named id ts cs fs =>
    (cs.isEmpty && fs.isEmpty) && ((Inventory.of []).find? id).any fun d =>
      ts.length == d.tparams.length && (d.cparams == 0 && d.fparams == 0)
  | _ => false

private theorem fixed_type {n c : Nat} (t : Ty)
    (ok : ∀ x ∈ t.withArgs, fixedHead n x = true) :
    Applied (Inventory.ofProgram pr l3 p) t ∧ Scoped n c t ∧ t.fnParams = [] := by
  induction t using tyInduction with
  | float | unit | run => exact (Bool.false_ne_true (ok _ List.mem_cons_self)).elim
  | param j =>
    have lt : j < n := of_decide_eq_true (ok _ List.mem_cons_self)
    simp [Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, Ty.fnArgs, Ty.fnParams, lt]
  | int b s =>
    have head := ok _ List.mem_cons_self
    simp [fixedHead] at head
    obtain ⟨rfl, rfl⟩ := head
    have prim : primTy (Ty.int 64 false).text = some (.int 64 false) := by rfl
    simp [Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, Ty.fnArgs, Ty.fnParams, prim]
  | named id ts cs fs ih =>
    have head := ok _ List.mem_cons_self
    simp only [fixedHead, Bool.and_eq_true, List.isEmpty_iff] at head
    obtain ⟨⟨rfl, rfl⟩, h⟩ := head
    cases get : (Inventory.of []).find? id with
    | none => rw [get] at h; contradiction
    | some d =>
      rw [get] at h
      change (ts.length == d.tparams.length && (d.cparams == 0 && d.fparams == 0)) = true at h
      have children (u : Ty) (hu : u ∈ ts) : ∀ x ∈ u.withArgs, fixedHead n x = true := by
        intro x hx
        apply ok
        rw [Ty.withArgs, withArgsList_eq]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hx⟩)
      have parts (u : Ty) (hu : u ∈ ts) :=
        ih u hu (children u hu)
      simp only [Bool.and_eq_true] at h
      obtain ⟨ht, hc, hf⟩ := h
      rw [applied_named, scoped_named]
      refine ⟨⟨⟨d, fixed_find get, eq_of_beq ht, .inl (eq_of_beq hc).symm, (eq_of_beq hf).symm⟩,
        fun u hu => (parts u hu).1, by simp⟩, ⟨fun u hu => (parts u hu).2.1, by simp, by simp⟩, ?_⟩
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      rcases mem_fnParams_named.mp hk with ⟨u, hu, inside⟩ | ⟨_, no, _⟩
      · rw [(parts u hu).2.2] at inside
        cases inside
      · cases no

theorem fixed_field {id : DeclId} {d : Decl} {f : Field}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) :
    Applied (Inventory.ofProgram pr l3 p) f.ty ∧ Scoped d.tparams.length d.cparams f.ty ∧
      ∀ k ∈ f.ty.fnParams, k < d.fparams := by
  have table : (Prelude.decls ++ Host.decls).all (fun row =>
      row.2.allFields.all fun x => x.ty.withArgs.all (fixedHead row.2.tparams.length)) = true := by
    rfl
  obtain ⟨app, scope, none⟩ := fixed_type (pr := pr) (l3 := l3) (p := p) (c := d.cparams) f.ty
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table _ hd) _ hf))
  exact ⟨app, scope, fun k hk => by rw [none] at hk; cases hk⟩

/-! ## Local type parameters -/

private theorem generic_kind {g : Generic} (valid : SourceRecord.genericParam g = true)
    (group : (g.kind == "interface") = false) (c : (g.kind == "const") = false)
    (fn : (g.kind == "fn") = false) : g.kind = "" := by
  unfold SourceRecord.genericParam at valid
  split at valid <;> simp_all

/-- The index used by namedTy counts type names alone. Interface
introductions insert one position per type binder, even when other
positions of the same introduction are const or function parameters. -/
theorem type_count (sc : NameScope)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true) :
    (header sc).count .ty = (typeBinders sc.d.header.generics).length := by
  unfold header paramHeads typeBinders
  apply count_indexed
  intro i g hg
  dsimp only
  cases group : g.kind == "interface" with
  | true =>
    simp only [↓reduceIte]
    cases scope : groupScope sc g with
    | none =>
      refine (binder_count (b := fun s => s) (List.map_id _) ?_).2
      intro b
      split <;> rfl
    | some pair =>
      obtain ⟨r, dst⟩ := pair
      rw [List.map_append, List.count_append]
      refine (congr (congrArg Nat.add ?_) ?_).trans (Nat.add_zero _)
      · refine (binder_count (indexed_snd _) ?_).2
        rintro ⟨j, b⟩
        dsimp only
        repeat' split
        all_goals rfl
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map, ParamHead.kind]
  | false =>
    cases c : g.kind == "const" with
    | true => simp only [eq_of_beq c]; rfl
    | false =>
      cases fn : g.kind == "fn" with
      | true => simp only [eq_of_beq fn]; rfl
      | false => simp only [generic_kind (valid g hg) group c fn]; rfl

/-- Only the generic list contributes type parameters to localDecls. -/
theorem local_binder {d : DeclView} {x : LocalName}
    (valid : ∀ g ∈ d.header.generics, SourceRecord.genericParam g = true)
    (mem : x ∈ d.localDecls) (sort : x.sort = .typeParam) :
    x.name ∈ typeBinders d.header.generics := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  change k = .typeParam at sort
  subst k
  simp only [DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp gens
    refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
    dsimp only
    cases group : g.kind == "interface" with
    | true =>
      simp only [group, ↓reduceIte] at h
      obtain ⟨b, hb, e⟩ := List.mem_map.mp h
      cases ty : Modules.isTypeId b <;> simp [Modules.groupBinder, ty] at e
      simp [← e.1, hb, ty]
    | false =>
      cases c : g.kind == "const" with
      | true => simp [group, c] at h
      | false =>
        cases fn : g.kind == "fn" with
        | true => simp [group, c, fn] at h
        | false =>
          simp [group, c, fn] at h
          simp [generic_kind (valid g hg) group c fn, h.1]
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    cases sig : g.fnSig <;> simp [sig] at h
  · simp at ps
  · simp at rs
  · simp at defs
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    generalize stmt.kind = k at h
    cases k <;> simp at h
    case loop label _ => cases label <;> simp at h
    case forLoop label _ _ _ _ => cases label <;> simp at h
    case matchS =>
      obtain ⟨arm, _, h⟩ := h
      cases eq : arm.head <;> simp [eq] at h

theorem local_index {sc : NameScope} {q : Modules.Path} {s : Site} {l : LocalDecl}
    (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (get : lookup sc (typeNameUse q none s) = .ok (.local l)) :
    typeParamIndex sc.d l.name < (boundsOf sc sc.d).length := by
  have cand : Found.local l ∈ sc.candidates (typeNameUse q none s) := by
    cases hs : q.single? with
    | none =>
      unfold lookup at get
      simp only [typeNameUse, hs] at get
      split at get <;> cases get
      rename_i eq
      have here : Found.local l ∈ [Found.local l] := List.mem_cons_self
      rw [← eq] at here
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp here
      obtain ⟨_, _, e⟩ := List.mem_map.mp h
      cases e
    | some n =>
      rw [single_nominal (u := typeNameUse q none s) rfl hs get]
      exact List.mem_cons_self
  unfold NameScope.candidates at cand
  split at cand
  · contradiction
  obtain ⟨mem, cls⟩ := List.mem_filter.mp cand
  have allowed : l.cls ∈ [DeclClass.genericType, .nominalType] := by
    simpa [typeNameUse, Found.cls] using cls
  rcases List.mem_append.mp mem with loc | mod
  · obtain ⟨a, ha, e⟩ := List.mem_map.mp loc
    have same := Found.local.inj e
    subst a
    have src := (List.mem_filter.mp ha).1
    rw [locals, localsOf] at src
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp src
    have sort : x.sort = .typeParam := by
      have c : localClass x.sort ∈ [DeclClass.genericType, .nominalType] := by
        cases hp : x.pos <;> simpa [Modules.LocalName.decl, hp] using allowed
      cases h : x.sort <;> simp [h, localClass] at c <;> rfl
    have name : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
    change typeParamIndex sc.d x.decl.name < (elaborate sc sc.d).tparams.length
    rw [name, ← header_types, type_count sc valid]
    simpa [typeParamIndex] using local_binder valid hx sort
  · simp only [typeNameUse, moduleCandidates, List.append_nil] at mod
    have orig := (candidate_mem _ _ [] mod).resolve_left (by simp)
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp orig
    obtain ⟨_, _, e⟩ := List.mem_map.mp h
    cases e

/-! ## Written fields -/

/-- A header has a function parameter at each index its kinds admit. -/
theorem fn_bound {ks : List Kind} {k : Nat} (h : (ordinal? ks .fn k).isSome = true) :
    k < ks.count .fn := by
  unfold ordinal? at h
  rw [Option.isSome_map] at h
  obtain ⟨p, hit⟩ := Option.isSome_iff_exists.mp h
  have test := List.find?_some hit
  obtain ⟨⟨kind, i⟩, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨rfl, rfl⟩ := test
  have get := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨lt, at_i⟩ := List.getElem?_eq_some_iff.mp get
  have split := List.take_append_drop i ks
  have rest : ks.drop i = .fn :: ks.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons lt]
    exact congrArg (· :: _) at_i
  have count := congrArg (List.count Kind.fn) split
  rw [rest, List.count_append, List.count_cons_self] at count
  omega

/-- A projected type names only function parameters of the header. -/
theorem fnParams_bound {sc : NameScope} {a : Argument} {t : Ty} (full : Projectable sc a)
    (part : typePart a = some t) : ∀ k ∈ t.fnParams, k < (header sc).count .fn := fun k hk =>
  fn_bound (by
    have ok : fullArgument sc (header sc) (.fnParam k) = true := full _ ((PartTypes.part_fnParam a k).1 t part hk)
    rwa [fullArgument] at ok)

/-- At a field's head elaboration reads a type, even when its spelling
can also be read as a group in argument position. Handle a local binder
directly. For a module target the two lookups cannot both succeed. -/
private theorem field_item {sc : NameScope} {w : TyW} {s : Site} {t : Ty}
    (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (shape : SourceRecord.typeTokens w = true)
    (read : elabTy sc none s w = .ok t)
    (value : ∀ b e, t ≠ .run b e) :
    (∃ j, t = .param j ∧ j < (boundsOf sc sc.d).length) ∨
    (referentItems sc none s w = [w] ∧
      expandItemAt (FullArguments.bound sc.p + 1) sc none s w = pure (.ok [.ty t])) := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> try contradiction
    case prim kw =>
      refine .inr ⟨rfl, ?_⟩
      simp [expandItemAt, expandItemWith, read]
      all_goals rfl
    case name q k =>
      obtain ⟨found, args, get, head⟩ := elabTy_name read
      cases found with
      | «local» l =>
        have eq := Except.ok.inj (head.symm.trans (elab_strip read))
        exact .inl ⟨_, strip_param eq.symm, local_index locals valid get⟩
      | target dst cls =>
        refine .inr ⟨?_, ?_⟩
        · rw [referentItems, get]
          split <;> try rfl
          rename_i eq
          cases eq
          obtain ⟨u, rfl⟩ := elab_paged_run get read
          exact (value _ _ rfl).elim
        · simp [expandItemAt, expandItemWith, ordinary_target get, read]
          all_goals rfl

private theorem written_type {sc : NameScope} {enc : Encoding} (faithful : EncodingFaithful enc)
    (_lr : LookupByRoleOnly) (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (typed : DeclarationReports sc) (checks : ApplicationChecks sc)
    (source : SourceFormat sc.p) (args : ArgumentsPass sc.pr sc.l3 sc.p) {x : FieldView} (hx : x ∈ sc.d.fields)
    (item : WrittenItem sc none x.site x.ty) (shape : SourceRecord.typeTokens x.ty = true) :
    ArgumentType (Inventory.ofProgram sc.pr sc.l3 sc.p) (boundsOf sc sc.d)
      (elaborate sc sc.d).cparams (elabTy! sc none x.ty) ∧
      ∀ k ∈ (elabTy! sc none x.ty).fnParams, k < (elaborate sc sc.d).fparams := by
  unfold elabTy!
  cases e : elabTy sc none default x.ty with
  | error =>
    simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, Ty.fnArgs, Ty.fnParams]
  | ok t =>
    have read : elabTy sc none x.site x.ty = .ok t := by
      have eq := type_site sc none default x.site x.ty
      rw [e] at eq
      cases h : elabTy sc none x.site x.ty <;> rw [h] at eq <;> cases eq
      rfl
    have value : ∀ b u, t ≠ .run b u := by
      rintro b u rfl
      exact noReferenceStored sc _ typed.typing x hx _ read _ List.mem_cons_self b u (same_type _)
    rcases field_item locals valid shape read value with ⟨j, rfl, lt⟩ | ⟨body, single⟩
    · simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, Ty.fnArgs, Ty.fnParams, lt]
    obtain ⟨ys, exp, _⟩ := (checks.complete args source.shape).1 none x.site x.ty item
    have whole := exp
    rw [body] at whole
    obtain ⟨a, ha, part⟩ := expanded_type faithful whole single
    have use : Use sc x.site a := .inr (.inr (.inl ⟨none, x.ty, item, ys, exp, ha⟩))
    rw [← header_consts]
    have uses := (checks.kinds args).uses
    have bindings := source.useBindings (sc := sc) valid x.site a
    refine ⟨uses.projectedType _ _ use bindings _ (.self _) t part, fun k hk => ?_⟩
    exact fn_bound (uses.projection _ _ (.inr (.inl ⟨none, x.ty, item, ys, exp, ha⟩)) bindings _ ((part_fnParam a k).1 t part hk))

private theorem source_field {enc : Encoding} (faithful : EncodingFaithful enc)
    (lr : LookupByRoleOnly) (source : SourceFormat p)
    (args : ArgumentsPass pr l3 p) {m : Modules.ModId} {file : Modules.FileId}
    {d : DeclView} (mem : (file, d) ∈ moduleDecls p m)
    (kind : d.kind = .struct ∨ d.kind = .enum)
    (typed : DeclarationReports (NameScope.of pr l3 p m file d))
    (checks : ApplicationChecks (NameScope.of pr l3 p m file d)) :
    let sc := NameScope.of pr l3 p m file d
    let decl := elaborate sc d
    ∀ f ∈ decl.allFields, Applied (Inventory.ofProgram pr l3 p) f.ty ∧
      Scoped decl.tparams.length decl.cparams f.ty ∧ ∀ k ∈ f.ty.fnParams, k < decl.fparams := by
  intro sc decl f hf
  have hd : d ∈ (p.view file).decls := by
    obtain ⟨f', _, h⟩ := List.mem_flatMap.mp mem
    obtain ⟨d', h', eq⟩ := List.mem_map.mp h
    cases eq
    exact h'
  have shape := source.shape file d hd
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have generic : SourceRecord.genericHeader d = true := shape.1
  have valid : ∀ g ∈ d.header.generics, SourceRecord.genericParam g = true := by
    apply List.all_eq_true.mp
    rcases kind with k | k <;> simpa only [SourceRecord.genericHeader, k] using generic
  obtain ⟨x, hx, item, eq⟩ := written_field (sc := sc) hf
  have tokens : SourceRecord.typeTokens x.ty = true :=
    List.all_eq_true.mp shape.2.2.2.1 x hx
  rw [eq]
  obtain ⟨⟨app, scope⟩, fns⟩ :=
    written_type (sc := sc) faithful lr rfl valid typed checks source args hx item tokens
  exact ⟨app, scope, fns⟩

end Kernel.L3.ModuleFields

namespace Kernel
open L3

/-- The field facts of one accepted program. The original reports supply the
field check before formation. The expansion checks are those of the
declaration that writes the field. -/
theorem moduleFields_of {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (encoding : ArgumentEncoding) (lr : LookupByRoleOnly) (source : SourceFormat p)
    (original : ∀ m ∈ p.unitModules, ModuleReports pr l3 p m) (args : ArgumentsPass pr l3 p)
    (applications : UnitApplications pr l3 p) :
    let inv := Inventory.ofProgram pr l3 p
    ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped d.tparams.length d.cparams f.ty ∧
        ∀ k ∈ f.ty.fnParams, k < d.fparams := by
  intro inv id d hd f hf
  change (id, d) ∈ (Inventory.ofProgram pr l3 p).decls at hd
  unfold Inventory.ofProgram Inventory.ofNominals at hd
  rcases List.mem_append.mp hd with fixed | own
  · exact ModuleFields.fixed_field (pr := pr) (l3 := l3) (p := p) fixed hf
  obtain ⟨⟨m, file, view⟩, src, eq⟩ := List.mem_filterMap.mp own
  dsimp only at eq
  split at eq <;> cases eq
  obtain ⟨hm, mem, kind⟩ := PartTypes.nominal_source.mp src
  obtain ⟨_, faithful⟩ := encoding
  exact ModuleFields.source_field faithful lr source args mem kind
    ((original m hm).declarations file view mem) (applications m hm file view mem) f hf

theorem moduleFieldSources_of (ea : ExpandedArguments) (lr : LookupByRoleOnly) :
    ModuleFieldSources := by
  intro pr l3 sel p u passed original args
  exact moduleFields_of ea.2.2.2.2.2 lr passed.source (fun m hm => (original m hm).2) args
    fun m hm => (ea.1 pr l3 p m hm (original m hm).2.inventory).2

end Kernel
