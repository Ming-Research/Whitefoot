import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.Roots
import Whitefoot.TypeProof.RootCycles
import Whitefoot.TypeProof.EntryConsts
import Whitefoot.TypeProof.Generated

/-! # Field types of successful roots (#1321)

Every field of a program nominal elaborates to the type its written use
expands to. A failed field elaboration leaves no report of its own only
when the module checks report the same name: a type parameter shadowing
a group (TYPE-6 condition 5, MOD-4), an inaccessible qualified path
(MOD-5) or a reference wrapper whose referent expands. -/

namespace Kernel.L3.RootFields

open Modules (DeclView FieldView FileId ModId Site TyW WTok DeclRef)
open PartTypes

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Expansion of one written item -/

theorem expand_error {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {e : Option Modules.Rejection}
    (item : expandItemAt (declCount sc.p + 1) sc pt s w = pure (.error e)) :
    (expandArgs sc pt s [w]).1 = none := by
  simp only [expandArgs, expandArgsAt, List.mapM_cons, List.mapM_nil, item]
  all_goals rfl

theorem expand_fails {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {e : Option Modules.Rejection}
    {ex : List XArg} (hx : (expandArgs sc pt s [w]).1 = some ex)
    (item : expandItemAt (declCount sc.p + 1) sc pt s w = pure (.error e)) : False := by
  rw [expand_error item] at hx
  cases hx

/-- A primitive or a name that names no group expands to its type. -/
theorem type_item {k : Nat} {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (shape : SourceRecord.typeTokens w = true)
    (head : ∀ q n rest, w = WTok.name q n :: rest → groupTarget sc pt s q = none) :
    expandItemAt k sc pt s w = pure ((elabTy sc pt s w).map fun a => [XArg.ty a]) := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> try contradiction
    case prim kw =>
      simp [expandItemAt]
      all_goals rfl
    case name q n =>
      simp [expandItemAt, head q n rest rfl]
      all_goals rfl

theorem expanded_ok {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ex : List XArg}
    (hx : (expandArgs sc pt s [w]).1 = some ex)
    (single : expandItemAt (declCount sc.p + 1) sc pt s w =
      pure ((elabTy sc pt s w).map fun a => [XArg.ty a])) :
    ∃ t, elabTy sc pt s w = .ok t := by
  cases h : elabTy sc pt s w with
  | ok t => exact ⟨t, rfl⟩
  | error e =>
    rw [h] at single
    exact (expand_fails (e := e) hx single).elim

/-! ## Type parameters name no group -/

/-- A type name that a lookup reads as a local is a type parameter of the
declaration, named by the written spelling. -/
theorem local_param {sc : NameScope} {q : Modules.Path} {s : Site} {l : LocalDecl}
    (locals : sc.locals = localsOf sc.d)
    (get : lookup sc (typeNameUse q none s) = .ok (.local l)) :
    ∃ n, q.single? = some n ∧ ∃ x ∈ sc.d.localDecls, l = x.decl ∧ x.name = n ∧ x.sort = .typeParam := by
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
    have cand : Found.local l ∈ sc.candidates (typeNameUse q none s) := by
      rw [single_nominal (u := typeNameUse q none s) rfl hs get]
      exact List.mem_cons_self
    unfold NameScope.candidates at cand
    split at cand
    · contradiction
    rename_i name heq
    have hn : name = n := by
      have h2 : q.single? = some name := heq
      rw [hs] at h2
      exact (Option.some.inj h2).symm
    obtain ⟨mem, cls⟩ := List.mem_filter.mp cand
    have allowed : l.cls ∈ [DeclClass.genericType, .nominalType] := by
      simpa [typeNameUse, Found.cls] using cls
    rcases List.mem_append.mp mem with loc | mod
    · obtain ⟨a, ha, e⟩ := List.mem_map.mp loc
      have same := Found.local.inj e
      subst a
      obtain ⟨src, cond⟩ := List.mem_filter.mp ha
      rw [locals, localsOf] at src
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp src
      have sort : x.sort = .typeParam := by
        have c : localClass x.sort ∈ [DeclClass.genericType, .nominalType] := by
          cases hp : x.pos <;> simpa [Modules.LocalName.decl, hp] using allowed
        cases h : x.sort <;> simp [h, localClass] at c <;> rfl
      have named : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
      have nm : x.decl.name = name := by
        simp only [Bool.and_eq_true, beq_iff_eq] at cond
        exact cond.1.1
      exact ⟨n, rfl, x, hx, rfl, named.symm.trans (nm.trans hn), sort⟩
    · simp only [typeNameUse, moduleCandidates, List.append_nil] at mod
      have orig := (candidate_mem _ _ [] mod).resolve_left (by simp)
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp orig
      obtain ⟨_, _, e⟩ := List.mem_map.mp h
      cases e

/-- A group's lookup finds a program declaration. -/
theorem group_decl {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {g : GroupTarget}
    (grp : groupTarget sc pt s q = some g) :
    ∃ r d c, lookup sc (groupUse q pt s) = .ok (.target (.decl r d) c) := by
  unfold groupTarget at grp
  split at grp
  · rename_i r d c hget
    exact ⟨r, d, c, hget⟩
  · cases grp

theorem param_domain {d : DeclView} {x : Modules.LocalName} (mem : x ∈ d.localDecls)
    (sort : x.sort = .typeParam) : x.domain = some .typeName := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  change k = .typeParam at sort
  subst k
  change dom = some .typeName
  simp only [DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp gens
    try dsimp only at h
    cases group : g.kind == "interface" with
    | true =>
      simp only [group, ↓reduceIte] at h
      obtain ⟨b, _, e⟩ := List.mem_map.mp h
      cases ty : Modules.isTypeId b <;> simp [Modules.groupBinder, ty] at e
      exact e.2.1.symm
    | false =>
      cases c : g.kind == "const" with
      | true => simp [group, c] at h
      | false =>
        cases fn : g.kind == "fn" with
        | true => simp [group, c, fn] at h
        | false =>
          simp [group, c, fn] at h
          exact h.2.1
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

theorem record_of {file : FileId} {d : DeclView} (hd : (file, d) ∈ moduleDecls p m) :
    file ∈ p.recordsOf m ∧ d ∈ (p.view file).decls := by
  obtain ⟨f', hf', h⟩ := List.mem_flatMap.mp hd
  obtain ⟨d', h', e⟩ := List.mem_map.mp h
  cases e
  exact ⟨hf', h'⟩

/-- MOD-4: an alias of a record collides with a type parameter of its
declarations. -/
theorem alias_shadow (aliases : Modules.mod4 pr p m = []) {file : FileId} {d : DeclView}
    (hd : (file, d) ∈ moduleDecls p m) {x : Modules.LocalName} (hx : x ∈ d.localDecls)
    (sort : x.sort = .typeParam) {a : Modules.AliasView} (ha : a ∈ (p.view file).aliases)
    (name : a.name = x.name) {t : Modules.Target} (target : Modules.aliasTarget p m file a = .target t)
    (dom : t.domains.contains .typeName = true) : False := by
  obtain ⟨hf, hdv⟩ := record_of hd
  rw [← indexed_snd (p.view file).aliases] at ha
  obtain ⟨⟨i, a'⟩, hi, e⟩ := List.mem_map.mp ha
  dsimp only at e
  subst e
  unfold Modules.mod4 at aliases
  have row := List.flatMap_eq_nil_iff.mp aliases file hf
  have one := List.filterMap_eq_nil_iff.mp row (i, a') hi
  simp only [target] at one
  have coll := Option.map_eq_none_iff.mp one
  have hloc : (x.name, Modules.Domain.typeName) ∈ (p.view file).locals := by
    unfold Modules.RecordView.locals
    refine List.mem_flatMap.mpr ⟨d, hdv, List.mem_filterMap.mpr ⟨x, hx, ?_⟩⟩
    rw [param_domain hx sort, sort]
    all_goals rfl
  have any : ((p.view file).locals.any fun (n, dom) => n == a'.name && t.domains.contains dom) = true :=
    List.any_eq_true.mpr ⟨_, hloc, by simp [name, dom]⟩
  unfold Modules.aliasCollision at coll
  dsimp only at coll
  split at coll
  · cases coll
  split at coll
  · cases coll
  split at coll
  · cases coll
  first
  | cases coll
  | (split at coll
     · cases coll
     rename_i hl
     exact hl any)

/-- What condition 5 reads of a declaration's local that its first four
conditions pass. -/
theorem live_empty {pr : Modules.Params} {l3 : L3Params} {stmts : List Modules.StmtW}
    {inv : List DeclView} {all : List LocalDecl} {k : Nat} {l : LocalDecl}
    (h : localCondition pr l3 stmts inv all k l = none) (sort : l.sort = .typeParam) :
    shadowed stmts (all.eraseIdx k) inv false l = [] := by
  unfold localCondition at h
  dsimp only at h
  rw [sort] at h
  simp only [show (DeclSort.typeParam == DeclSort.result) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  assumption

/-- TYPE-6 condition 5: a module declaration collides with a type
parameter of the same spelling in each of its declarations. -/
theorem decl_shadow (inventory : type6Inventory pr l3 p m = []) {file : FileId} {d : DeclView}
    (hd : (file, d) ∈ moduleDecls p m) (kind : d.kind = .struct ∨ d.kind = .enum)
    {x : Modules.LocalName} (hx : x ∈ d.localDecls) (sort : x.sort = .typeParam)
    {d' : DeclView} (hv : d' ∈ Modules.visibleDecls p m file) (name : d'.name = x.name)
    {c : DeclClass} (hc : c ∈ kindClasses d'.kind) (group : c ∈ [DeclClass.interface, .binding]) :
    False := by
  obtain ⟨hf, _⟩ := record_of hd
  have inv : d' ∈ (Modules.inventory p m).map (·.2) := by
    unfold Modules.visibleDecls at hv
    split at hv
    · rename_i hint
      refine List.mem_map.mpr ⟨(file, d'), ?_, rfl⟩
      unfold Modules.inventory
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨file, hf, List.mem_map.mpr ⟨d', hv, rfl⟩⟩, ?_⟩
      simp only [Bool.and_eq_true] at hint
      simp [hint.1]
    · exact hv
  have own : (file, d) ∈ Modules.inventory p m := by
    unfold Modules.inventory
    refine List.mem_filter.mpr ⟨hd, ?_⟩
    have s : (Modules.DeclKind.struct != .func) = true := rfl
    have e : (Modules.DeclKind.enum != .func) = true := rfl
    rcases kind with k | k <;> simp [k, s, e]
  have faults : recordLocalFaults pr l3 ((Modules.inventory p m).map (·.2)) d = [] := by
    unfold type6Inventory at inventory
    dsimp only at inventory
    exact List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp inventory).2 d
      (List.mem_map.mpr ⟨_, own, rfl⟩)
  have hl : x.decl ∈ localsOf d := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [← indexed_snd (localsOf d)] at hl
  obtain ⟨⟨k, l⟩, hk, e⟩ := List.mem_map.mp hl
  dsimp only at e
  subst e
  unfold recordLocalFaults at faults
  dsimp only at faults
  have clean := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp faults).2 (k, x.decl) hk
  dsimp only at clean
  have lsort : x.decl.sort = .typeParam := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp, sort, localSort]
  have lname : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have lcls : x.decl.cls = .genericType := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp, sort, localClass]
  have live := live_empty clean lsort
  have bad : (c, d'.name) ∈ shadowed d.stmts ((localsOf d).eraseIdx k)
      ((Modules.inventory p m).map (·.2)) false x.decl := by
    unfold shadowed
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨d', List.mem_filter.mpr ⟨inv, by simp [name, lname]⟩, ?_⟩)
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩
    rw [lcls]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at group
    rcases group with rfl | rfl <;> rfl
  rw [live] at bad
  cases bad

/-- A type parameter's lookup and a group's lookup never read the same
spelling in a declaration that passes the module checks. -/
theorem param_not_group (reports : ModuleReports pr l3 p m) {file : FileId} {d : DeclView}
    (hd : (file, d) ∈ moduleDecls p m) (kind : d.kind = .struct ∨ d.kind = .enum)
    {q : Modules.Path} {s s' : Site} {l : LocalDecl} {g : GroupTarget}
    (get : lookup (NameScope.of pr l3 p m file d) (typeNameUse q none s) = .ok (.local l))
    (grp : groupTarget (NameScope.of pr l3 p m file d) none s' q = some g) : False := by
  obtain ⟨n, hs, x, hx, rfl, hname, hsort⟩ :=
    local_param (sc := NameScope.of pr l3 p m file d) rfl get
  obtain ⟨r, d', c, hget⟩ := group_decl grp
  obtain ⟨res, hc, adm⟩ := target_source rfl hget
  have found : Modules.resolveName pr p m file .typeName n = some (.decl r d') := by
    simpa [resolved, groupUse, hs, NameScope.of] using res
  have group : c ∈ [DeclClass.interface, .binding] := by simpa [groupUse] using adm
  have classes : c ∈ kindClasses d'.kind := hc
  unfold Modules.resolveName at found
  split at found
  · rename_i a hfind
    split at found
    · rename_i t ht
      split at found
      · rename_i hdom
        cases found
        have named : a.name = n := by simpa using List.find?_some hfind
        exact alias_shadow reports.aliases hd hx hsort (List.mem_of_find?_eq_some hfind)
          (named.trans hname.symm) ht hdom
      · cases found
    · cases found
  · split at found
    · rename_i d'' hfind
      cases found
      have pred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at pred
      exact decl_shadow reports.inventory hd kind hx hsort (List.mem_of_find?_eq_some hfind)
        (pred.1.trans hname.symm) classes group
    · split at found <;> cases found

theorem no_group (reports : ModuleReports pr l3 p m) {file : FileId} {d : DeclView}
    (hd : (file, d) ∈ moduleDecls p m) (kind : d.kind = .struct ∨ d.kind = .enum)
    {q : Modules.Path} {s s' : Site} {l : LocalDecl}
    (get : lookup (NameScope.of pr l3 p m file d) (typeNameUse q none s) = .ok (.local l)) :
    groupTarget (NameScope.of pr l3 p m file d) none s' q = none := by
  cases h : groupTarget (NameScope.of pr l3 p m file d) none s' q with
  | none => rfl
  | some g => exact (param_not_group reports hd kind get h).elim

/-! ## A failed head lookup -/

theorem head_miss {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {k : Nat} {rest : TyW}
    {miss : Miss} (h : lookup sc (typeNameUse q pt s) = .error miss) :
    elabTy sc pt s (WTok.name q k :: rest) = .error (missRejection (typeNameUse q pt s) miss) := by
  unfold elabTy
  simp only [elabArgs, elabItems, Bool.false_eq_true, ↓reduceIte, h]
  rfl

theorem miss_qualified {u : NameUse} {miss : Miss} (h : missRejection u miss = none) :
    miss = .qualified := by
  cases miss with
  | qualified => rfl
  | _ =>
    unfold missRejection at h
    dsimp only at h
    repeat' split at h
    all_goals simp_all

theorem field_path {w : TyW} {q : Modules.Path} {k : Nat} {rest : TyW}
    (shape : SourceRecord.typeTokens w = true) (wq : w = WTok.name q k :: rest) :
    SourceRecord.pathShape q = true := by
  subst wq
  simp only [SourceRecord.typeTokens, SourceRecord.typePath, Bool.and_eq_true] at shape
  exact shape.1.1

/-- MOD-5 judges the head of every written field type. -/
theorem field_covered (source : SourceFormat p) {file : FileId} {d : DeclView}
    (hdv : d ∈ (p.view file).decls) {x : FieldView} (hx : x ∈ d.fields)
    {q : Modules.Path} {k : Nat} {rest : TyW} (wq : x.ty = WTok.name q k :: rest) :
    SourceRecord.covered file (p.view file) .typeName q = true := by
  have hp := source.paths file d hdv
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at hp
  obtain ⟨raw, _⟩ := hp
  have mem : ((none : Point), x.ty, x.site) ∈ rawItems d := by
    have m0 : ((none : Point), x.ty, x.site) ∈ d.fields.map (fun y => ((none : Point), y.ty, y.site)) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    simp only [rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, m0, or_true,
      true_or]
  have tok := List.all_eq_true.mp raw _ mem
  have role := List.all_eq_true.mp (show SourceRecord.tokensCovered file (p.view file) x.ty = true from tok)
    (WTok.name q k) (by rw [wq]; exact List.mem_cons_self)
  exact List.all_eq_true.mp (show SourceRecord.roleCovered file (p.view file) (typeNameUse q none default) = true
    from role) .typeName List.mem_cons_self

/-! ## The referent of a reference wrapper -/

theorem takeItems_succ : ∀ (f n : Nat) (ts : TyW) {x : List TyW × TyW},
    takeItems f n ts = some x → takeItems (f + 1) n ts = some x
  | _, 0, _, _, h => by simpa [takeItems] using h
  | 0, _ + 1, _, _, h => by simp [takeItems] at h
  | _ + 1, _ + 1, [], _, h => by simp [takeItems] at h
  | f + 1, n + 1, tok :: rest, x, h => by
    simp only [takeItems] at h ⊢
    split at h
    · cases h
    · rename_i subs r h1
      rw [takeItems_succ _ _ _ h1]
      dsimp only
      split at h
      · cases h
      · rename_i more r' h2
        rw [takeItems_succ _ _ _ h2]
        exact h

theorem args_head {binding : DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope} {pt : Point}
    {s : Site} {fuel : Nat} {q : Modules.Path} {k : Nat} {rest : TyW}
    (hg : groupTarget sc pt s q = none) :
    elabItems binding sc pt s true (fuel + 1) 1 (WTok.name q k :: rest) =
      elabItems binding sc pt s false (fuel + 1) 1 (WTok.name q k :: rest) := by
  simp only [elabItems, hg, ↓reduceIte, Bool.false_eq_true]

theorem elab_run {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ty : Ty}
    (ok : elabTy sc pt s w = .ok ty) :
    ∃ memo, (elabItems (fun r b => bindingItems (declCount sc.p) sc r b) sc pt s false (w.length + 1) 1 w).run [] =
      .ok (([.ty ty], []), memo) := by
  unfold elabTy at ok
  split at ok <;> try contradiction
  rename_i ty' he
  cases ok
  unfold elabArgs at he
  dsimp only at he
  cases h : (elabItems (fun r b => bindingItems (declCount sc.p) sc r b) sc pt s false (w.length + 1) 1 w).run [] with
  | error e => rw [h] at he; cases he
  | ok res =>
    rw [h] at he
    obtain ⟨x, memo⟩ := res
    simp only [Except.map, Except.ok.injEq] at he
    subst he
    exact ⟨memo, rfl⟩

theorem run_head {sc : NameScope} {s : Site} {q : Modules.Path} {rest : TyW} {found : Found}
    {as : List TArg} {memo : List (DeclRef × List TArg)}
    (get : lookup sc (typeNameUse q none s) = .ok found)
    (args : (elabItems (fun r b => bindingItems (declCount sc.p) sc r b) sc none s true (rest.length + 1) 1
      rest).run [] = .ok ((as, []), memo)) :
    elabTy sc none s (WTok.name q 1 :: rest) = .ok (namedTy found as sc) := by
  unfold elabTy
  simp only [elabArgs, List.length_cons, elabItems, Bool.false_eq_true, ↓reduceIte, get]
  rw [StateT.run_bind, args]
  rfl

theorem items_prim {binding : DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope} {pt : Point}
    {s : Site} {kw : String} {t : Ty} (hp : primTy kw = some t) :
    (elabItems binding sc pt s true ([WTok.prim kw].length + 1) 1 [.prim kw]).run [] = .ok (([.ty t], []), []) := by
  simp only [List.length_cons, List.length_nil, elabItems, hp]
  rfl

theorem items_const {binding : DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope} {pt : Point}
    {s : Site} {c : Modules.ConstW} {a : CArg} (hc : elabConst sc pt s c = .ok a) :
    (elabItems binding sc pt s true ([WTok.const c].length + 1) 1 [.const c]).run [] = .ok (([.c a], []), []) := by
  simp only [List.length_cons, List.length_nil, elabItems, hc]
  rfl

theorem items_fn {binding : DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope} {pt : Point}
    {s : Site} {q : Modules.Path} {k a : Nat} {tail : TyW} {items : List TyW}
    (ht : takeItems (tail.length + 1 + 1) (a + k) tail = some (items, [])) :
    (elabItems binding sc pt s true ((WTok.fnArg q k a :: tail).length + 1) 1 (.fnArg q k a :: tail)).run [] =
      .ok (([], []), []) := by
  simp only [List.length_cons, elabItems, ht, ↓reduceIte]
  all_goals rfl

theorem items_binding {sc : NameScope} {s : Site} {q : Modules.Path} {r : DeclRef} {b : DeclView}
    {app : List TArg} {memo : List (DeclRef × List TArg)}
    (hg : groupTarget sc none s q = some (.binding r b))
    (read : (bindingItems (declCount sc.p) sc r b).run [] = .ok (app, memo)) :
    (elabItems (fun r b => bindingItems (declCount sc.p) sc r b) sc none s true
      ([WTok.name q 0].length + 1) 1 [.name q 0]).run [] = .ok ((app ++ [], []), memo) := by
  simp only [List.length_cons, List.length_nil, elabItems, hg, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, pure_bind]
  rw [StateT.run_bind, read]
  rfl

theorem items_iface {binding : DeclRef → DeclView → ItemElab (List TArg)} {sc : NameScope} {s : Site}
    {q : Modules.Path} {k : Nat} {tail : TyW} {r : DeclRef} {i : DeclView} {items : List TyW}
    {gi : Nat} {g : Modules.Generic}
    (hg : groupTarget sc none s q = some (.iface r i))
    (ht : takeItems (tail.length + 1 + 1) k tail = some (items, []))
    (hi : introductionOf sc r items = some (gi, g)) :
    ∃ own, (elabItems binding sc none s true ((WTok.name q k :: tail).length + 1) 1 (.name q k :: tail)).run [] =
      .ok ((own, []), []) := by
  refine ⟨g.binders.map (fun b => if Modules.isTypeId b then TArg.ty (.param (typeParamIndex sc.d b))
    else .c (.param (constParamIndex sc.d b))) ++ [], ?_⟩
  simp only [List.length_cons, elabItems, hg, ht, hi, ↓reduceIte]
  all_goals rfl

/-- A binding whose expansion succeeds supplies its application's items. -/
theorem binding_read {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {r : DeclRef} {b : DeclView}
    (hg : groupTarget sc pt s q = some (.binding r b)) {tail : TyW} {ex : List XArg}
    (hx : (expandArgs sc pt s [WTok.name q 0 :: tail]).1 = some ex) :
    ∃ app memo, (bindingItems (declCount sc.p) sc r b).run [] = .ok (app, memo) := by
  cases e : (bindingItems (declCount sc.p) sc r b).run [] with
  | ok pair => exact ⟨pair.1, pair.2, rfl⟩
  | error err =>
    exfalso
    have gone : (expandArgs sc pt s [WTok.name q 0 :: tail]).1 = none := by
      cases hs : scopeOf sc r b <;>
        simp [expandArgs, expandArgsAt, expandItemAt, hg, bindingArgsAt, readBinding, hs, e, Except.toOption] <;> rfl
    rw [hx] at gone
    cases gone

/-- The items of a reference wrapper's referent read in argument position
when its expansion succeeds. -/
theorem referent_items {sc : NameScope} {s : Site} {rest : TyW} {ex : List XArg}
    (hx : (expandArgs sc none s [rest]).1 = some ex) (args : SourceRecord.arguments 1 rest = true) :
    ∃ as memo, (elabItems (fun r b => bindingItems (declCount sc.p) sc r b) sc none s true
      (rest.length + 1) 1 rest).run [] = .ok ((as, []), memo) := by
  cases rest with
  | nil => simp [SourceRecord.arguments] at args
  | cons tok tail =>
    cases tok with
    | run => simp [SourceRecord.arguments] at args
    | prim kw =>
      simp only [SourceRecord.arguments, Bool.and_eq_true] at args
      obtain ⟨hp, ht⟩ := args
      have empty : tail = [] := by simpa [SourceRecord.arguments] using ht
      subst empty
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp
      exact ⟨_, _, items_prim ht⟩
    | const c =>
      simp only [SourceRecord.arguments, Bool.and_eq_true] at args
      have empty : tail = [] := by simpa [SourceRecord.arguments] using args.2
      subst empty
      cases hc : elabConst sc none s c with
      | error e => exact (expand_fails hx (e := e) (by simp [expandItemAt, hc] <;> rfl)).elim
      | ok a => exact ⟨_, _, items_const hc⟩
    | fnArg q k a =>
      cases hf : fnArgumentItems k a tail with
      | none => exact (expand_fails hx (e := none) (by simp [expandItemAt, hf])).elim
      | some trip =>
        obtain ⟨qual, items, tl⟩ := trip
        cases tl with
        | cons _ _ => exact (expand_fails hx (e := none) (by simp [expandItemAt, hf])).elim
        | nil =>
          simp only [fnArgumentItems] at hf
          cases ht : takeItems (tail.length + 1) (a + k) tail with
          | none => simp [ht] at hf
          | some pr =>
            obtain ⟨its, tl'⟩ := pr
            simp [ht] at hf
            obtain ⟨-, -, rfl⟩ := hf
            exact ⟨_, _, items_fn (takeItems_succ _ _ _ ht)⟩
    | name q k =>
      cases hg : groupTarget sc none s q with
      | none =>
        obtain ⟨ty, ok⟩ := expanded_ok hx (by simp [expandItemAt, hg])
        obtain ⟨memo, h⟩ := elab_run ok
        refine ⟨[.ty ty], memo, ?_⟩
        rw [args_head hg]
        exact h
      | some gt =>
        cases gt with
        | binding r b =>
          cases k with
          | succ k => exact (expand_fails hx (e := none) (by simp [expandItemAt, hg])).elim
          | zero =>
            simp only [SourceRecord.arguments, Bool.and_eq_true, Nat.zero_add] at args
            have empty : tail = [] := by simpa [SourceRecord.arguments] using args.2
            subst empty
            obtain ⟨app, memo, read⟩ := binding_read hg hx
            exact ⟨_, _, items_binding hg read⟩
        | iface r i =>
          cases ht : takeItems (tail.length + 1) k tail with
          | none => exact (expand_fails hx (e := none) (by simp [expandItemAt, hg, ht])).elim
          | some pr =>
            obtain ⟨items, tl⟩ := pr
            cases tl with
            | cons _ _ => exact (expand_fails hx (e := none) (by simp [expandItemAt, hg, ht])).elim
            | nil =>
              cases hi : introductionOf sc r items with
              | none => exact (expand_fails hx (e := none) (by simp [expandItemAt, hg, ht, hi])).elim
              | some pair =>
                obtain ⟨gi, g⟩ := pair
                obtain ⟨own, h⟩ := items_iface (binding := fun r b => bindingItems (declCount sc.p) sc r b)
                  hg (takeItems_succ _ _ _ ht) hi
                exact ⟨own, [], h⟩

/-- The prelude Run's referent elaborates when its expansion succeeds. -/
theorem run_ok {sc : NameScope} {s : Site} {q : Modules.Path} {rest : TyW} {dom : Modules.Domain}
    {cls : DeclClass} {ex : List XArg}
    (get : lookup sc (typeNameUse q none s) = .ok (.target (.prelude "Run" dom) cls))
    (args : SourceRecord.arguments 1 rest = true) (hx : (expandArgs sc none s [rest]).1 = some ex) :
    ∃ t, elabTy sc none s (WTok.name q 1 :: rest) = .ok t := by
  obtain ⟨as, memo, h⟩ := referent_items hx args
  exact ⟨_, run_head get h⟩

theorem run_shape {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (shape : SourceRecord.typeTokens w = true) (body : referentBody sc pt s w ≠ w) :
    ∃ q rest dom cls, w = WTok.name q 1 :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls) ∧
      referentBody sc pt s w = rest := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> try contradiction
    all_goals try exact (body rfl).elim
    case name q k =>
      match k, body with
      | 0, body => exact (body rfl).elim
      | k + 2, body => exact (body rfl).elim
      | 1, body =>
        rw [referentBody] at body
        split at body
        · rename_i dom cls get
          exact ⟨q, rest, dom, cls, rfl, get, by simp [referentBody, get]⟩
        · exact (body rfl).elim

/-! ## Each field elaborates -/

theorem field_shape (source : SourceFormat p) {file : FileId} {d : DeclView}
    (hdv : d ∈ (p.view file).decls) {x : FieldView} (hx : x ∈ d.fields) :
    SourceRecord.typeTokens x.ty = true := by
  have shape := source.shape file d hdv
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  exact List.all_eq_true.mp shape.2.2.2.1 x hx

theorem field_elab {enc : Encoding} (faithful : EncodingFaithful enc) (reports : ModuleReports pr l3 p m)
    (source : SourceFormat p) {file : FileId} {d : DeclView} (hd : (file, d) ∈ moduleDecls p m)
    (kind : d.kind = .struct ∨ d.kind = .enum) {x : FieldView} (hx : x ∈ d.fields) {ys : List Argument}
    (hy : Expands (NameScope.of pr l3 p m file d) none x.site
      [referentBody (NameScope.of pr l3 p m file d) none x.site x.ty] ys) :
    ∃ t, elabTy (NameScope.of pr l3 p m file d) none x.site x.ty = .ok t := by
  let sc := NameScope.of pr l3 p m file d
  obtain ⟨hf, hdv⟩ := record_of hd
  have shape := field_shape source hdv hx
  have typing := (reports.declarations file d hd).typing
  obtain ⟨ex, hx', _⟩ := faithful.2.2.2.2.1 _ _ _ _ _ hy
  have expanded : (expandArgs sc none x.site [referentBody sc none x.site x.ty]).1 = some ex := by
    rw [hx']
  cases e : elabTy sc none x.site x.ty with
  | ok t => exact ⟨t, rfl⟩
  | error err =>
    exfalso
    cases err with
    | some r => exact fieldElabReported sc _ typing x hx r e
    | none =>
      by_cases body : referentBody sc none x.site x.ty = x.ty
      · have head : ∀ q k rest, x.ty = WTok.name q k :: rest → groupTarget sc none x.site q = none := by
          intro q k rest wq
          cases get : lookup sc (typeNameUse q none x.site) with
          | error miss =>
            exfalso
            have hm := head_miss (k := k) (rest := rest) get
            rw [← wq, e] at hm
            have qual := miss_qualified (Except.error.inj hm).symm
            subst qual
            exact Resolution.noMiss (u := typeNameUse q none x.site) (d := d) (dom := .typeName) reports hf
              (Resolution.proper (field_path shape wq)) (field_covered source hdv hx wq) rfl get
          | ok found =>
            cases found with
            | «local» l => exact no_group reports hd kind get
            | target dst cls => exact ordinary_target get
        rw [body] at expanded
        obtain ⟨t, ok⟩ := expanded_ok expanded (type_item shape head)
        rw [ok] at e
        cases e
      · obtain ⟨q, rest, dom, cls, wq, get, strip⟩ := run_shape shape body
        rw [strip] at expanded
        have args : SourceRecord.arguments 1 rest = true := by
          rw [wq] at shape
          simp only [SourceRecord.typeTokens, Bool.and_eq_true] at shape
          exact shape.2
        obtain ⟨t, ok⟩ := run_ok get args expanded
        rw [← wq, e] at ok
        cases ok

/-- A field that elaborates to a value type is read in its own expansion:
its written body is its whole type, and expansion reads that type. -/
theorem field_single {sc : NameScope} {w : TyW} {s : Site} {t : Ty}
    (shape : SourceRecord.typeTokens w = true)
    (read : elabTy sc none s w = .ok t) (value : ∀ b e, t ≠ .run b e)
    (noGroup : ∀ q l, lookup sc (typeNameUse q none s) = .ok (.local l) → groupTarget sc none s q = none) :
    referentBody sc none s w = w ∧ expandItemAt (declCount sc.p + 1) sc none s w = pure (.ok [.ty t]) := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> try contradiction
    case prim kw =>
      refine ⟨rfl, ?_⟩
      simp [expandItemAt, read]
      all_goals rfl
    case name q k =>
      obtain ⟨found, args, get, rfl⟩ := elabTy_name read
      cases found with
      | «local» l =>
        refine ⟨?_, ?_⟩
        · match k with
          | 0 | _ + 2 => rfl
          | 1 => simp [referentBody, get]
        · simp [expandItemAt, noGroup q l get, read]
          all_goals rfl
      | target dst cls =>
        refine ⟨?_, ?_⟩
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

/-- Each written field's expansion holds an argument whose type is the
field's type. -/
theorem field_arg {enc : Encoding} (lr : LookupByRoleOnly) (faithful : EncodingFaithful enc)
    (reports : ModuleReports pr l3 p m) (source : SourceFormat p) {file : FileId} {d : DeclView}
    (hd : (file, d) ∈ moduleDecls p m) (kind : d.kind = .struct ∨ d.kind = .enum)
    {x : FieldView} (hx : x ∈ d.fields) {ys : List Argument}
    (hy : Expands (NameScope.of pr l3 p m file d) none x.site
      [referentBody (NameScope.of pr l3 p m file d) none x.site x.ty] ys) :
    ∃ a ∈ ys, typePart a = some (elabTy! (NameScope.of pr l3 p m file d) none x.ty) := by
  let sc := NameScope.of pr l3 p m file d
  obtain ⟨_, hdv⟩ := record_of hd
  have shape := field_shape source hdv hx
  have typing := (reports.declarations file d hd).typing
  obtain ⟨t, read⟩ := field_elab faithful reports source hd kind hx hy
  have value : ∀ b e, t ≠ .run b e := by
    rintro b e rfl
    exact noReferenceStored sc _ typing x hx _ read _ List.mem_cons_self b e (ModuleFields.same_type _)
  obtain ⟨body, single⟩ := field_single shape read value
    (fun _ _ get => no_group reports hd kind get)
  have whole := hy
  rw [body] at whole
  obtain ⟨a, ha, part⟩ := expanded_type faithful whole single
  have bang : elabTy! sc none x.ty = t := by
    unfold elabTy!
    have eq := type_site lr sc none default x.site x.ty
    rw [read] at eq
    cases h : elabTy sc none default x.ty <;> rw [h] at eq <;> cases eq
    rfl
  exact ⟨a, ha, by rw [bang]; exact part⟩

/-! ## Substitution at the declaration's header -/

theorem formal_exists (ea : ExpandedArguments) {ks : List Kind} {xs : List Argument}
    (kinds : xs.map Argument.kind = ks) (k : Kind) (j : Nat) (pos : (ordinal? ks k j).isSome = true) :
    ∃ b, substitute xs (.formal k j) = some b := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp pos
  have num := ea.2.1 ks
  have index := (num.2.2.1 i k j).mp hi
  have bound := (List.getElem?_eq_some_iff.mp index).1
  rw [num.1, ← kinds, List.length_map] at bound
  exact ⟨xs[i], (num.2.2.2 xs kinds _ (List.mem_of_getElem? index)).trans (List.getElem?_eq_getElem bound)⟩

/-- An argument projectable at a declaration has a substitution at every
argument list of that declaration's header. -/
theorem substitute_exists (ea : ExpandedArguments) {sc : NameScope} {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) (a : Argument) (proj : Projectable sc a) :
    ∃ b, substitute xs a = some b := by
  refine @Argument.rec
    (fun x => Projectable sc x → ∃ b, substitute xs x = some b)
    (fun ys => (∀ x ∈ ys, Projectable sc x) → ∃ zs, substituteList xs ys = some zs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a proj
  · intro j h
    exact formal_exists ea kinds .ty j (h _ (.self _))
  · intro j h
    exact formal_exists ea kinds .fn j (h _ (.self _))
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ _ _ => ⟨_, rfl⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ => ⟨_, rfl⟩
  · intro i ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.nominal _ _ _ _ hx hb)
    exact ⟨.nominal i zs, by simp [substitute, eq]⟩
  · intro r ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.function _ _ _ _ hx hb)
    exact ⟨.function r zs, by simp [substitute, eq]⟩
  · exact fun _ => ⟨[], rfl⟩
  · intro x ys head tail full
    rw [List.forall_mem_cons] at full
    obtain ⟨b, hb⟩ := head full.1
    obtain ⟨zs, hz⟩ := tail full.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz]⟩


/-! ## Nodes of an argument's type part -/

theorem subterm_trans {a b c : Argument} (h : Subterm a b) (k : Subterm b c) : Subterm a c := by
  induction h with
  | self => exact k
  | nominal d xs x _ hx _ ih => exact .nominal d xs x _ hx (ih k)
  | function r xs x _ hx _ ih => exact .function r xs x _ hx (ih k)
  | left o x y _ _ ih => exact .left o x y _ (ih k)
  | right o x y _ _ ih => exact .right o x y _ (ih k)

mutual
/-- A type part holds no run, and each nominal node in it is the part of
a nominal subterm. -/
theorem part_node (a : Argument) (w x : Ty) (h : typePart a = some w) (hx : x ∈ w.withArgs) :
    (∀ b e, x ≠ .run b e) ∧ ∀ id ts cs, x = .named id ts cs →
      ∃ ys, Subterm a (.nominal id ys) ∧ typeParts ys = ts ∧ constants ys = cs := by
  cases a with
  | nominal d ys =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    rw [Ty.withArgs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(fun _ _ e => by cases e), (fun _ _ _ e => by cases e; exact ⟨ys, .self _, rfl, rfl⟩)⟩
    · obtain ⟨y, hy, run, named⟩ := list_node ys x hx
      refine ⟨run, fun id ts cs e => ?_⟩
      obtain ⟨zs, sub, h1, h2⟩ := named id ts cs e
      exact ⟨zs, .nominal d ys y _ hy sub, h1, h2⟩
  | typeParam j =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨(fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
  | int b s =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨(fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
  | float b =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨(fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
  | unit =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨(fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
  | constant _ => simp [typePart] at h
  | fnParam _ => simp [typePart] at h
  | function _ _ => simp [typePart] at h

theorem list_node (ys : List Argument) (x : Ty) (hx : x ∈ Ty.withArgsList (typeParts ys)) :
    ∃ y ∈ ys, (∀ b e, x ≠ .run b e) ∧ ∀ id ts cs, x = .named id ts cs →
      ∃ zs, Subterm y (.nominal id zs) ∧ typeParts zs = ts ∧ constants zs = cs := by
  cases ys with
  | nil => simp [typeParts, Ty.withArgsList] at hx
  | cons y ys =>
    rw [typeParts, withArgsList_eq, List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · cases hy : typePart y with
      | none => simp [hy, Option.toList] at hx
      | some t =>
        simp only [hy, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        exact ⟨y, List.mem_cons_self, part_node y t x hy hx⟩
    · rw [← withArgsList_eq] at hx
      obtain ⟨z, hz, part⟩ := list_node ys x hx
      exact ⟨z, List.mem_cons_of_mem y hz, part⟩
end

/-! ## Consts of a substituted argument -/

theorem const_whole {xs : List Argument} {a : Argument} {v c : CArg}
    (hs : substitute xs a = some (.constant v)) (sub : Subterm (.constant v) (.constant c)) :
    (∃ x ∈ xs, Subterm x (.constant c)) ∨
      ∃ c0, Subterm a (.constant c0) ∧ Subterm (.constant (c0.subst (constants xs))) (.constant c) := by
  cases a with
  | typeParam j => exact .inl ⟨_, GeneratedProof.actual_mem (k := .ty) (j := j) hs, sub⟩
  | fnParam j => exact .inl ⟨_, GeneratedProof.actual_mem (k := .fn) (j := j) hs, sub⟩
  | constant c0 =>
    simp only [substitute, Option.some.injEq, Argument.constant.injEq] at hs
    subst hs
    exact .inr ⟨c0, .self _, sub⟩
  | nominal d ys =>
    rw [substitute] at hs
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hs
    cases e
  | function r ys =>
    rw [substitute] at hs
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hs
    cases e
  | int _ _ => simp [substitute] at hs
  | float _ => simp [substitute] at hs
  | unit => simp [substitute] at hs

/-- A const inside a substituted argument lies in an actual or below the
substitution of a written const. -/
theorem const_origin {xs : List Argument} {a b t : Argument} (hp : Subterm b t) {c : CArg}
    (ht : t = .constant c) (hs : substitute xs a = some b) :
    (∃ x ∈ xs, Subterm x (.constant c)) ∨
      ∃ c0, Subterm a (.constant c0) ∧ Subterm (.constant (c0.subst (constants xs))) (.constant c) := by
  induction hp generalizing a with
  | self b =>
    rw [ht] at hs
    exact const_whole hs (.self _)
  | nominal id l y t hy hp ih =>
    rcases GeneratedProof.subst_head (d := .nominal id) (bs := l) hs with hm | ⟨zs, rfl, hz⟩
    · exact .inl ⟨_, hm, ht ▸ Subterm.nominal id l y t hy hp⟩
    obtain ⟨x, hx, he⟩ := GeneratedProof.substituted_mem hz hy
    rcases ih ht he with h | ⟨c0, sub, val⟩
    · exact .inl h
    · exact .inr ⟨c0, .nominal id zs x _ hx sub, val⟩
  | function r l y t hy hp ih =>
    rcases GeneratedProof.subst_head (d := .function r) (bs := l) hs with hm | ⟨zs, rfl, hz⟩
    · exact .inl ⟨_, hm, ht ▸ Subterm.function r l y t hy hp⟩
    obtain ⟨x, hx, he⟩ := GeneratedProof.substituted_mem hz hy
    rcases ih ht he with h | ⟨c0, sub, val⟩
    · exact .inl h
    · exact .inr ⟨c0, .function r zs x _ hx sub, val⟩
  | left o x y t hp _ =>
    subst t
    exact const_whole hs (.left o x y _ hp)
  | right o x y t hp _ =>
    subst t
    exact const_whole hs (.right o x y _ hp)

/-- Literal actuals and literal written consts leave only literals. -/
theorem subst_literal {xs : List Argument} {a b : Argument} (hs : substitute xs a = some b)
    (actuals : LiteralArguments xs)
    (written : ∀ c0, Subterm a (.constant c0) → ∃ n, c0.subst (constants xs) = .lit n) :
    ∀ c, Subterm b (.constant c) → ∃ n, c = .lit n := by
  intro c sub
  rcases const_origin sub rfl hs with ⟨x, hx, h⟩ | ⟨c0, h0, h⟩
  · exact actuals x hx c h
  · obtain ⟨n, hn⟩ := written c0 h0
    rw [hn] at h
    cases h
    exact ⟨n, rfl⟩

theorem part_concrete {inv : Inventory} {b : Argument} {w : Ty} (h : typePart b = some w)
    (ok : Applied inv w ∧ Scoped 0 0 w) (lits : ∀ c, Subterm b (.constant c) → ∃ n, c = .lit n) :
    Concrete inv w := by
  refine ⟨ok.1, ok.2, fun paged elem mem => (part_node b w _ h mem).1 paged elem rfl, ?_⟩
  intro id ts cs mem c hc
  obtain ⟨ys, sub, -, rfl⟩ := (part_node b w _ h mem).2 id ts cs rfl
  exact lits c (subterm_trans sub (GeneratedProof.child (.nominal id) (GeneratedProof.constant_mem hc)))

/-- Each program nominal of a field's part is a nested request. -/
theorem part_witness (e : SuccessfulEntry) {i : Instance} {d : NominalDemand}
    (reach : e.reaches i) (req : Requested e.pr e.l3 e.p i d) {s : Site} {a b : Argument}
    (use : Use d.scope s a) (hs : substitute d.args a = some b) {w : Ty} (h : typePart b = some w)
    (applied : Applied e.inv w) :
    ∀ x ∈ rootNominals w, ∃ a', Needed e.pr e.l3 e.p e.r a' ∧ typePart a' = some x := by
  intro x hx
  obtain ⟨mem, prog⟩ := List.mem_filter.mp hx
  cases x with
  | named id ts cs =>
    cases id with
    | program m name =>
      obtain ⟨ys, sub, rfl, rfl⟩ := (part_node b w _ h mem).2 _ _ _ rfl
      obtain ⟨decl, found, -⟩ := applied.2.2 _ _ _ mem
      obtain ⟨file, dv, hn, rfl⟩ := RootCycles.nominal_of_find found
      let d' : NominalDemand := ⟨NameScope.of e.pr e.l3 e.p m file dv, ys, d.request⟩
      have demand : Demands e.pr e.l3 e.p b d' := ⟨hn, rfl, sub⟩
      exact ⟨d'.term, ⟨i, d', reach, .nested d s a b d' req use hs demand rfl, rfl⟩, rfl⟩
    | _ => simp at prog
  | _ => simp at prog

/-! ## Steps of a layout walk -/

theorem arg_node {id : DeclId} {ts : List Ty} {cs : List CArg} {x y : Ty} (hx : x ∈ ts)
    (hy : y ∈ x.withArgs) : y ∈ (Ty.named id ts cs).withArgs := by
  rw [Ty.withArgs, withArgsList_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx, hy⟩)

/-- Each node of a substituted type is a node of an actual at a parameter
of the type, or the substitution of a node of the type. -/
theorem subst_node (σ : List Ty) (ρ : List CArg) (t : Ty) :
    ∀ x ∈ (t.subst σ ρ).withArgs, (∃ j, Ty.param j ∈ t.withArgs ∧ x ∈ (σ.getD j (.param j)).withArgs) ∨
      ∃ y ∈ t.withArgs, (∀ j, y ≠ .param j) ∧ x = y.subst σ ρ := by
  induction t using tyInduction with
  | param j => exact fun x hx => .inl ⟨j, List.mem_cons_self, hx⟩
  | int b s => exact fun x hx => .inr ⟨_, List.mem_cons_self, (fun _ e => by cases e), List.mem_singleton.mp hx⟩
  | float b => exact fun x hx => .inr ⟨_, List.mem_cons_self, (fun _ e => by cases e), List.mem_singleton.mp hx⟩
  | unit => exact fun x hx => .inr ⟨_, List.mem_cons_self, (fun _ e => by cases e), List.mem_singleton.mp hx⟩
  | named d ts cs ih =>
    intro x hx
    rw [Ty.subst, Ty.withArgs, withArgsList_eq, substList_eq_map] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨_, List.mem_cons_self, (fun _ e => by cases e), (by simp only [Ty.subst, substList_eq_map])⟩
    · obtain ⟨u', hu', hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      rcases ih u hu x hx with ⟨j, hj, h⟩ | ⟨y, hy, np, e⟩
      · exact .inl ⟨j, arg_node hu hj, h⟩
      · exact .inr ⟨y, arg_node hu hy, np, e⟩
  | run b t ih =>
    intro x hx
    rw [Ty.subst, Ty.withArgs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨_, List.mem_cons_self, (fun _ e => by cases e), rfl⟩
    · rcases ih x hx with ⟨j, hj, h⟩ | ⟨y, hy, np, e⟩
      · exact .inl ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, np, e⟩

/-- A step that keeps its nodes among the nodes above it keeps their facts. -/
theorem nodes_below {inv : Inventory} {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {r : DeclRef} {v w : Ty} (cv : Concrete inv v)
    (wv : ∀ x ∈ rootNominals v, ∃ a, Needed pr l3 p r a ∧ typePart a = some x)
    (ok : Applied inv w ∧ Scoped 0 0 w) (sub : ∀ y ∈ w.withArgs, y ∈ v.withArgs) :
    Concrete inv w ∧ ∀ x ∈ rootNominals w, ∃ a, Needed pr l3 p r a ∧ typePart a = some x := by
  refine ⟨⟨ok.1, ok.2, fun paged elem mem => cv.2.2.1 paged elem (sub _ mem),
    fun id ts cs mem => cv.2.2.2 id ts cs (sub _ mem)⟩, fun x hx => wv x ?_⟩
  obtain ⟨mem, prog⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨sub x mem, prog⟩

theorem option_below {inv : Inventory} {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {r : DeclRef} {id : DeclId} {ts : List Ty} {cs : List CArg} {x : Ty} (hx : x ∈ ts)
    (cv : Concrete inv (.named id ts cs))
    (wv : ∀ y ∈ rootNominals (.named id ts cs), ∃ a, Needed pr l3 p r a ∧ typePart a = some y)
    (ok : Applied inv x.option ∧ Scoped 0 0 x.option) :
    Concrete inv x.option ∧ ∀ y ∈ rootNominals x.option, ∃ a, Needed pr l3 p r a ∧ typePart a = some y := by
  have nodes : ∀ y ∈ x.option.withArgs, y = x.option ∨ y ∈ (Ty.named id ts cs).withArgs := by
    intro y hy
    have e : x.option.withArgs = x.option :: (x.withArgs ++ []) := rfl
    rw [e] at hy
    rcases List.mem_cons.mp hy with h | h
    · exact .inl h
    · exact .inr (arg_node hx (by simpa using h))
  refine ⟨⟨ok.1, ok.2, fun paged elem mem => ?_, fun id' ts' cs' mem => ?_⟩, fun y hy => ?_⟩
  · rcases nodes _ mem with h | h
    · simp [Ty.option, Ty.prelude] at h
    · exact cv.2.2.1 paged elem h
  · rcases nodes _ mem with h | h
    · simp only [Ty.option, Ty.prelude, Ty.named.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      intro c hc
      cases hc
    · exact cv.2.2.2 id' ts' cs' h
  · obtain ⟨mem, prog⟩ := List.mem_filter.mp hy
    rcases nodes _ mem with rfl | h
    · simp [Ty.option, Ty.prelude] at prog
    · exact wv y (List.mem_filter.mpr ⟨h, prog⟩)

/-- The nodes of a fixed declaration's field types: parameters, integers
and nominal leaves of the prelude and the host with no const argument. -/
private def fixedNode : Ty → Bool
  | .param _ | .int .. => true
  | .named (.program ..) _ _ => false
  | .named _ _ cs => cs.isEmpty
  | _ => false

private theorem fixed_nodes : (Prelude.decls ++ Host.decls).all
    (fun q => q.2.allFields.all fun f => f.ty.withArgs.all fixedNode) = true := by rfl

theorem fixed_below {inv : Inventory} {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {r : DeclRef} {id : DeclId} {ts : List Ty} {cs : List CArg} {d : Decl} {f : Field}
    (cv : Concrete inv (.named id ts cs))
    (wv : ∀ y ∈ rootNominals (.named id ts cs), ∃ a, Needed pr l3 p r a ∧ typePart a = some y)
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields)
    (ok : Applied inv (f.ty.subst ts cs) ∧ Scoped 0 0 (f.ty.subst ts cs)) :
    Concrete inv (f.ty.subst ts cs) ∧
      ∀ y ∈ rootNominals (f.ty.subst ts cs), ∃ a, Needed pr l3 p r a ∧ typePart a = some y := by
  have shape : ∀ y ∈ f.ty.withArgs, fixedNode y = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fixed_nodes _ hd) f hf)
  have nodes : ∀ x ∈ (f.ty.subst ts cs).withArgs, x ∈ (Ty.named id ts cs).withArgs ∨
      (∃ j, x = .param j) ∨ (∃ b s, x = .int b s) ∨
      ∃ i us, x = .named i us [] ∧ ∀ m n, i ≠ .program m n := by
    intro x hx
    rcases subst_node ts cs f.ty x hx with ⟨j, _, hj⟩ | ⟨y, hy, np, rfl⟩
    · by_cases lt : j < ts.length
      · exact .inl (arg_node (getD_mem lt _) hj)
      · have out : ts.getD j (.param j) = .param j := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt lt),
            Option.getD_none]
        rw [out] at hj
        exact .inr (.inl ⟨j, List.mem_singleton.mp hj⟩)
    · have fy := shape y hy
      cases y with
      | param j => exact (np j rfl).elim
      | int b s => exact .inr (.inr (.inl ⟨b, s, rfl⟩))
      | named i us ds =>
        cases i with
        | program m n => simp [fixedNode] at fy
        | _ =>
          cases ds with
          | nil => exact .inr (.inr (.inr ⟨_, _, rfl, fun _ _ e => by cases e⟩))
          | cons _ _ => simp [fixedNode] at fy
      | _ => simp [fixedNode] at fy
  refine ⟨⟨ok.1, ok.2, fun paged elem mem => ?_, fun id' ts' cs' mem => ?_⟩, fun y hy => ?_⟩
  · rcases nodes _ mem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h, _⟩
    · exact cv.2.2.1 paged elem h
    all_goals cases h
  · rcases nodes _ mem with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h, _⟩
    · exact cv.2.2.2 id' ts' cs' h
    · cases h
    · cases h
    · cases h
      intro c hc
      cases hc
  · obtain ⟨mem, prog⟩ := List.mem_filter.mp hy
    rcases nodes _ mem with h | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨i, us, rfl, np⟩
    · exact wv y (List.mem_filter.mpr ⟨h, prog⟩)
    · simp at prog
    · simp at prog
    · cases i with
      | program m n => exact (np m n rfl).elim
      | _ => simp at prog

/-- An owned step of a nominal: an argument, the Option around one, or a
field of the declaration, fixed or written in the program. -/
theorem step_kinds {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {u : Ty}
    (program : ProgramInventory inv) (edge : u ∈ ownedStepTys inv (.named id ts cs)) :
    u ∈ ts ∨ (∃ v ∈ ts, u = v.option) ∨
      ∃ d, inv.find? id = some d ∧ ∃ f ∈ d.allFields, u = f.ty.subst ts cs ∧
        ((id, d) ∈ Prelude.decls ++ Host.decls ∨ ∃ m name, id = .program m name) := by
  rcases PartTypes.step_cases edge with ⟨_, field⟩ | mem | entry
  · simp only [declFieldTys, Inventory.declOf] at field
    cases hd : inv.find? id with
    | none => simp [hd] at field
    | some d =>
      rw [hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      have mem := find_mem hd
      obtain ⟨own, eq⟩ := program
      rw [eq] at mem
      refine .inr (.inr ⟨d, rfl, f, hf, rfl, ?_⟩)
      rcases List.mem_append.mp mem with fixed | source
      · exact .inl fixed
      · obtain ⟨⟨m, name, decl⟩, _, e⟩ := List.mem_map.mp source
        exact .inr ⟨m, name, (congrArg Prod.fst e).symm⟩
  · exact .inl mem
  · exact .inr (.inl entry)

/-- The inventory's entry of a demanded nominal is its scope's elaboration. -/
theorem demand_decl {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (decls : Declarations (Inventory.ofProgram pr l3 p)) {a : Argument} {d : NominalDemand}
    (h : Demands pr l3 p a d) {decl : Decl}
    (found : (Inventory.ofProgram pr l3 p).find? (.program d.scope.m d.scope.d.name) = some decl) :
    decl = elaborate d.scope d.scope.d := by
  obtain ⟨hn, hsc, -⟩ := h
  obtain ⟨ref, -, -⟩ := PartTypes.program_source found
  apply PartTypes.unique_decl decls.2.1.1 (find_mem found)
  apply List.mem_append.mpr
  right
  refine List.mem_filterMap.mpr ⟨(d.scope.m, d.scope.f, d.scope.d), hn, ?_⟩
  simp only [ref]
  rw [← hsc]

theorem reach_inv {next : Ty → List Ty} {P : Ty → Prop} (step : ∀ v w, P v → w ∈ next v → P w)
    {t u : Ty} (path : Reach next t u) (ht : P t) : P u := by
  induction path with
  | refl => exact ht
  | step x y z edge _ ih => exact ih (step x y ht edge)

/-- One layout step below a concrete, witnessed type. Only the consts the
field items write need `spine`. -/
theorem layout_step (e : SuccessfulEntry) (decls : Declarations e.inv)
    (projection : FieldProjection e.pr e.l3 e.p) (once : InventoryConditionsGiveOnce)
    (args : ArgumentsPass e.pr e.l3 e.p) (literals : EntryLiterals e)
    (spine : ∀ i d, e.reaches i → Requested e.pr e.l3 e.p i d → ∀ x ∈ d.scope.d.fields, ∀ a,
      ItemAt d.scope none x.site x.ty a → ∀ c, Subterm a (.constant c) →
        ∃ n, c.subst (constants d.args) = .lit n)
    {v w : Ty}
    (hv : Concrete e.inv v ∧ ∀ x ∈ rootNominals v, ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some x)
    (edge : w ∈ layoutStepTys e.inv v) :
    Concrete e.inv w ∧ ∀ x ∈ rootNominals w, ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some x := by
  obtain ⟨cv, wv⟩ := hv
  have ok := RootCycles.layoutStep_applied decls ⟨cv.1, cv.2.1⟩ edge
  have owned := RootCycles.layout_owned edge
  cases v with
  | named id ts cs =>
    rcases step_kinds decls.1 owned with
      mem | ⟨x, hx, rfl⟩ | ⟨decl, found, f, hf, rfl, fixed | ⟨m, name, rfl⟩⟩
    · exact nodes_below cv wv ok (fun y hy => arg_node mem hy)
    · exact option_below hx cv wv ok
    · exact fixed_below cv wv fixed hf ok
    · obtain ⟨a0, ⟨i0, d0, reach0, req0, rfl⟩, part0⟩ :=
        wv _ (List.mem_filter.mpr ⟨List.mem_cons_self, rfl⟩)
      simp only [NominalDemand.term, typePart, Option.some.injEq, Ty.named.injEq,
        DeclId.program.injEq] at part0
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := part0
      obtain ⟨src, demand0⟩ := requested_source req0
      have hdecl := demand_decl decls demand0 found
      have full := (e.view e.r e.entry i0 reach0).2.2.2.1 d0 req0
      have kinds := requested_header once args demand0 full
      obtain ⟨hn0, hsc0, -⟩ := demand0
      have proj := projection d0.scope.m d0.scope.f d0.scope.d hn0
      try dsimp only at proj
      rw [← hsc0] at proj
      obtain ⟨x, hx, a, b, -, item, use, -, hs, part⟩ :=
        proj d0.args kinds f (by rw [← hdecl]; exact hf)
      have lits := subst_literal hs ((literals i0 reach0).2 d0 req0) (spine i0 d0 reach0 req0 x hx a item)
      exact ⟨part_concrete part ok lits, part_witness e reach0 req0 use hs part ok.1⟩
  | _ => simp [ownedStepTys] at owned

/-- `LayoutDescendants` once the consts written in field items evaluate to
literals at each requested nominal. -/
theorem layoutDescendants_of (e : SuccessfulEntry) (decls : Declarations e.inv)
    (projection : FieldProjection e.pr e.l3 e.p) (once : InventoryConditionsGiveOnce)
    (args : ArgumentsPass e.pr e.l3 e.p) (literals : EntryLiterals e)
    (spine : ∀ i d, e.reaches i → Requested e.pr e.l3 e.p i d → ∀ x ∈ d.scope.d.fields, ∀ a,
      ItemAt d.scope none x.site x.ty a → ∀ c, Subterm a (.constant c) →
        ∃ n, c.subst (constants d.args) = .lit n) :
    LayoutDescendants e := by
  intro i reach t root concrete u path
  exact reach_inv (P := fun v => Concrete e.inv v ∧
      ∀ x ∈ rootNominals v, ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some x)
    (fun _ _ hv edge => layout_step e decls projection once args literals spine hv edge) path
    ⟨concrete, (e.view e.r e.entry i reach).2.2.2.2.1 t root⟩

end Kernel.L3.RootFields

namespace Kernel
open L3

/-- The first half of `RootFieldsConcrete`: each field of a program
nominal is the projection of its written use, and substitution at the
declaration's arguments commutes with that projection. -/
theorem fieldProjection_of (ea : ExpandedArguments) (lr : LookupByRoleOnly)
    (verdicts : ModuleVerdictSources) :
    ∀ pr l3 sel p u, ModulesPass pr l3 sel p u → FieldProjection pr l3 p := by
  intro pr l3 sel p u pass m file d hn
  dsimp only
  intro xs kinds f hf
  obtain ⟨hm, hd, kind⟩ := PartTypes.nominal_source.mp hn
  have reports := (moduleReportSources pr l3 sel p u pass m hm).2
  have formed := (verdicts pr l3 sel p u pass).1
  have checks := (ea.1 pr l3 p m hm reports.inventory).2 file d hd
  obtain ⟨_, faithful⟩ := ea.2.2.2.2.2
  obtain ⟨x, hx, item, eq⟩ := PartTypes.written_field (sc := NameScope.of pr l3 p m file d) hf
  obtain ⟨ys, hy⟩ := (checks.complete formed.arguments pass.source.shape).1 none x.site x.ty item
  obtain ⟨a, ha, part⟩ := RootFields.field_arg lr faithful reports pass.source hd kind hx hy
  have use : ArgumentUse (NameScope.of pr l3 p m file d) x.site a :=
    .inr (.inl ⟨none, x.ty, item, ys, hy, ha⟩)
  have valid := pass.source.genericParams (sc := NameScope.of pr l3 p m file d) hd
  have projected := (checks.kinds formed.arguments).uses.projection _ _ use
    (pass.source.useBindings (sc := NameScope.of pr l3 p m file d) valid x.site a)
  obtain ⟨b, hb⟩ := RootFields.substitute_exists ea kinds a projected
  refine ⟨x, hx, a, b, eq, ⟨ys, hy, ha⟩, .inr use, ?_, hb, ?_⟩
  · rw [eq]
    exact part
  · rw [(ea.2.2.2.1 xs a b hb).2, part, eq]
    all_goals rfl

end Kernel
