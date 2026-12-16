import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.TypingState
import Whitefoot.TypeProof.Sources

/-! # Field types from module verdicts

Fields enter the inventory from the fixed declarations or from a written
struct or enum. Their types must already be applied and scoped before
the inventory can be used as a well-formed one. -/

namespace Kernel.L3.ModuleFields

open Modules (DeclView Generic LocalName Site TyW FieldView)
open PartTypes

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

/-! ## The fixed declarations -/

private theorem fixed_find {id : DeclId} {d : Decl}
    (found : (Inventory.of []).find? id = some d) :
    (Inventory.ofProgram pr l3 p).find? id = some d := by
  unfold Inventory.find? Inventory.of at found
  simp only [List.map_nil, List.append_nil] at found
  obtain ⟨pair, h, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold Inventory.find? Inventory.ofProgram
  rw [List.find?_append, h]
  rfl

/-- The fixed rows use type parameters, u64 and applications of fixed
declarations with no const arguments. Check every nested application
against the same prefix, including those inside the host fields. -/
private def fixedHead (n : Nat) : Ty → Bool
  | .param j => decide (j < n)
  | .int b s => b == 64 && !s
  | .named id ts cs =>
    cs.isEmpty && ((Inventory.of []).find? id).any fun d =>
      ts.length == d.tparams.length && d.cparams == 0
  | _ => false

private theorem fixed_type {n c : Nat} (t : Ty)
    (ok : ∀ x ∈ t.withArgs, fixedHead n x = true) :
    Applied (Inventory.ofProgram pr l3 p) t ∧ Scoped n c t := by
  induction t using tyInduction with
  | float | unit | run => exact (Bool.false_ne_true (ok _ List.mem_cons_self)).elim
  | param j =>
    have lt : j < n := of_decide_eq_true (ok _ List.mem_cons_self)
    simp [Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, lt]
  | int b s =>
    have head := ok _ List.mem_cons_self
    simp [fixedHead] at head
    obtain ⟨rfl, rfl⟩ := head
    have prim : primTy (Ty.int 64 false).text = some (.int 64 false) := by rfl
    simp [Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, prim]
  | named id ts cs ih =>
    have head := ok _ List.mem_cons_self
    simp only [fixedHead, Bool.and_eq_true, List.isEmpty_iff] at head
    obtain ⟨rfl, h⟩ := head
    cases get : (Inventory.of []).find? id with
    | none => rw [get] at h; contradiction
    | some d =>
      rw [get] at h
      change (ts.length == d.tparams.length && d.cparams == 0) = true at h
      have children (u : Ty) (hu : u ∈ ts) : ∀ x ∈ u.withArgs, fixedHead n x = true := by
        intro x hx
        apply ok
        rw [Ty.withArgs, withArgsList_eq]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hx⟩)
      have parts (u : Ty) (hu : u ∈ ts) :=
        ih u hu (children u hu)
      simp only [Bool.and_eq_true] at h
      obtain ⟨ht, hc⟩ := h
      rw [applied_named, scoped_named]
      exact ⟨⟨⟨d, fixed_find get, eq_of_beq ht, .inl (eq_of_beq hc).symm⟩,
        fun u hu => (parts u hu).1⟩, fun u hu => (parts u hu).2, by simp⟩

private theorem fixed_field {id : DeclId} {d : Decl} {f : Field}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) :
    Applied (Inventory.ofProgram pr l3 p) f.ty ∧ Scoped d.tparams.length d.cparams f.ty := by
  have table : (Prelude.decls ++ Host.decls).all (fun row =>
      row.2.allFields.all fun x => x.ty.withArgs.all (fixedHead row.2.tparams.length)) = true := by
    rfl
  exact fixed_type f.ty (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table _ hd) _ hf))

theorem fixedDeclarations (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (records : p.records = []) : Declarations (Inventory.of []) := by
  have empty : p.nominals = [] := by
    unfold Modules.Program.nominals
    refine List.flatMap_eq_nil_iff.mpr fun m _ => List.flatMap_eq_nil_iff.mpr fun f _ => ?_
    have noDecls : (p.view f).decls = [] := by
      unfold Modules.Program.view
      rw [records]
      rfl
    rw [noDecls]
    rfl
  let inv := Inventory.ofProgram pr l3 p
  have eq : inv.decls = Prelude.decls ++ Host.decls := by
    simp [inv, Inventory.ofProgram, empty]
  have same : Inventory.of [] = inv := by
    unfold inv Inventory.ofProgram Inventory.of
    rw [empty]
    rfl
  rw [same]
  have fields : ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped d.tparams.length d.cparams f.ty := by
    intro id d hd f hf
    rw [eq] at hd
    exact fixed_field hd hf
  have names : (inv.decls.map fun x => x.1.text).Nodup := by
    rw [eq]
    decide
  have ids : (inv.decls.map Prod.fst).Nodup := by
    rw [eq]
    decide
  refine ⟨⟨[], by simpa using eq⟩, ⟨ids, ?_⟩, names, fields⟩
  intro id d hd f hf
  have ok := fields id d hd f hf
  exact ⟨ok.1.1, ok.2.1⟩

/-! ## Local type parameters -/

private theorem generic_kind {g : Generic} (valid : SourceRecord.genericParam g = true)
    (group : (g.kind == "interface") = false) (c : (g.kind == "const") = false)
    (fn : (g.kind == "fn") = false) : g.kind = "" := by
  unfold SourceRecord.genericParam at valid
  split at valid <;> simp_all

/-- The index used by namedTy counts type names alone. Interface
introductions insert one position per type binder, even when other
positions of the same introduction are const or function parameters. -/
private theorem type_count (sc : NameScope)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true) :
    (header sc).count .ty = (typeBinders sc.d.header.generics).length := by
  unfold header expandParams typeBinders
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
        simp [List.mem_map, kindOf]
  | false =>
    cases c : g.kind == "const" with
    | true => simp only [eq_of_beq c]; rfl
    | false =>
      cases fn : g.kind == "fn" with
      | true => simp only [eq_of_beq fn]; rfl
      | false => simp only [generic_kind (valid g hg) group c fn]; rfl

/-- Only the generic list contributes type parameters to localDecls. -/
private theorem local_binder {d : DeclView} {x : LocalName}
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

private theorem local_index {sc : NameScope} {q : Modules.Path} {s : Site} {l : LocalDecl}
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

mutual
private theorem same_type (t : Ty) : t.beq t = true := by
  cases t with
  | named id ts cs => simp [Ty.beq, same_types ts]
  | run p e => simp [Ty.beq, same_type e]
  | _ => simp [Ty.beq]

private theorem same_types (ts : List Ty) : Ty.beqList ts ts = true := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [Ty.beqList, same_type t, same_types ts]
end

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
    (referentBody sc none s w = w ∧
      expandItemAt (declCount sc.p + 1) sc none s w = pure (.ok [.ty t])) := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> try contradiction
    case prim kw =>
      refine .inr ⟨rfl, ?_⟩
      simp [expandItemAt, read]
      all_goals rfl
    case name q k =>
      obtain ⟨found, args, get, rfl⟩ := elabTy_name read
      cases found with
      | «local» l => exact .inl ⟨_, rfl, local_index locals valid get⟩
      | target dst cls =>
        refine .inr ⟨?_, ?_⟩
        · match k with
          | 0 | _ + 2 => rfl
          | 1 =>
            rw [referentBody, get]
            split <;> try rfl
            rename_i eq
            cases eq
            exact (value _ _ rfl).elim
        · simp [expandItemAt, ordinary_target get, read]
          all_goals rfl

private theorem written_type {sc : NameScope} {enc : Encoding} (faithful : EncodingFaithful enc)
    (lr : LookupByRoleOnly) (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (typed : DeclarationReports sc) (checks : ApplicationChecks sc)
    (args : ArgumentsPass sc.pr sc.l3 sc.p) {x : FieldView} (hx : x ∈ sc.d.fields)
    (item : WrittenItem sc none x.site x.ty) (shape : SourceRecord.typeTokens x.ty = true) :
    ArgumentType (Inventory.ofProgram sc.pr sc.l3 sc.p) (boundsOf sc sc.d)
      (elaborate sc sc.d).cparams (elabTy! sc none x.ty) := by
  unfold elabTy!
  cases e : elabTy sc none default x.ty with
  | error =>
    simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs]
  | ok t =>
    have read : elabTy sc none x.site x.ty = .ok t := by
      have eq := type_site lr sc none default x.site x.ty
      rw [e] at eq
      cases h : elabTy sc none x.site x.ty <;> rw [h] at eq <;> cases eq
      rfl
    have value : ∀ b u, t ≠ .run b u := by
      rintro b u rfl
      exact noReferenceStored sc _ typed.typing x hx _ read _ List.mem_cons_self b u (same_type _)
    rcases field_item locals valid shape read value with ⟨j, rfl, lt⟩ | ⟨body, single⟩
    · simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.namedIn, Ty.paramsIn, Ty.withArgs, lt]
    have full := checks.1 args
    obtain ⟨ys, exp⟩ := full.1 none x.site x.ty item
    have whole := exp
    rw [body] at whole
    obtain ⟨a, ha, part⟩ := expanded_type faithful whole single
    have use : Use sc x.site a := .inr (.inr (.inl ⟨none, x.ty, item, ys, exp, ha⟩))
    rw [← header_consts]
    exact full.2.2.2 _ _ use _ (.self _) t part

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
      Scoped decl.tparams.length decl.cparams f.ty := by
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
  exact written_type (sc := sc) faithful lr rfl valid typed checks args hx item tokens

end Kernel.L3.ModuleFields

namespace Kernel
open L3

/-- The original reports supply the field check before formation.
Only expansion at the declaration and its type projection are needed
from ExpandedArguments. -/
theorem moduleFieldSources_of (ea : ExpandedArguments) (lr : LookupByRoleOnly) :
    ModuleFieldSources := by
  intro pr l3 sel p u passed original args inv id d hd f hf
  change (id, d) ∈ (Inventory.ofProgram pr l3 p).decls at hd
  unfold Inventory.ofProgram at hd
  rcases List.mem_append.mp hd with fixed | own
  · exact ModuleFields.fixed_field (pr := pr) (l3 := l3) (p := p) fixed hf
  obtain ⟨⟨m, file, view⟩, src, eq⟩ := List.mem_filterMap.mp own
  dsimp only at eq
  split at eq <;> cases eq
  obtain ⟨hm, mem, kind⟩ := PartTypes.nominal_source.mp src
  have reports := (original m hm).2
  have checks := (ea.1 pr l3 p m hm reports.inventory).2 file view mem
  obtain ⟨_, faithful⟩ := ea.2.2.2.2.2
  exact ModuleFields.source_field faithful lr passed.source args mem kind
    (reports.declarations file view mem) checks f hf

end Kernel
