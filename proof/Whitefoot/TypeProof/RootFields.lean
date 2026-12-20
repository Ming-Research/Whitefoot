import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.Roots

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
  simp only [elabArgs, List.length_cons, elabItems, Bool.false_eq_true, ↓reduceIte, h]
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
  simp only [List.length_cons, elabItems, hg, ht, hi]
  all_goals exact ⟨_, rfl⟩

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
        refine ⟨_, memo, ?_⟩
        rw [List.length_cons] at h ⊢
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
