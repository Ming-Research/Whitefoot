import Whitefoot.TypeProof.ApplicationChecks
import Whitefoot.TypeProof.ArgumentFunctionKinds
import Whitefoot.TypeProof.ArgumentHeaders
import Whitefoot.TypeProof.BoundaryNames
import Whitefoot.TypeProof.ConstExpansions
import Whitefoot.TypeProof.ConstPositions
import Whitefoot.TypeProof.InitializerValues
import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.ScopeTypes

/-! # The parameter that receives a const argument (#1385)

A head with a const parameter at an argument's position is a function, a
nominal type or an interface. MOD-4 and TYPE-6's inventory conditions leave
no local declaration and no second target of its spelling, so module
resolution and TYPE-6 lookup select the same declaration (`Listed.agrees`).

The const parameter comes from the kinds of the whole expanded list, which
FN-2, FN-3, FN-5 and TYPE-5 compare with the header of its head. The
`_receives` lemmas read it from that comparison for each form of head, and
`head_place` finds the form of a head from its place in the declaration. -/

namespace Kernel.L3.ConstReceivers

open Modules (Params ModId FileId DeclView Program DeclRef Target Site TyW WTok)

/-! ## One candidate of a spelling -/

/-- Module candidates keep the first of each key, so those already kept stay
first and no later one has the key of one of them. -/
theorem dedup_prefix (ys : List Found) : ∀ acc : List Found, ∃ zs,
    ys.foldl (fun (acc : List Found) (x : Found) =>
      if acc.any (·.key == x.key) then acc else acc ++ [x]) acc = acc ++ zs ∧
    ∀ z ∈ zs, z ∈ ys ∧ acc.any (·.key == z.key) = false := by
  induction ys with
  | nil => intro acc; exact ⟨[], by simp, by simp⟩
  | cons y ys ih =>
    intro acc
    rw [List.foldl_cons]
    by_cases h : acc.any (·.key == y.key) = true
    · rw [ite_eq_left h]
      obtain ⟨zs, e, all⟩ := ih acc
      exact ⟨zs, e, fun z hz => ⟨List.mem_cons_of_mem _ (all z hz).1, (all z hz).2⟩⟩
    · rw [ite_eq_right h]
      obtain ⟨zs, e, all⟩ := ih (acc ++ [y])
      refine ⟨y :: zs, by rw [e]; simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq | hz
      · subst eq
        exact ⟨List.mem_cons_self, Bool.eq_false_iff.mpr h⟩
      · have both := all z hz
        have apart := both.2
        rw [List.any_append] at apart
        exact ⟨List.mem_cons_of_mem _ both.1, (Bool.or_eq_false_iff.mp apart).1⟩

theorem dedup_one {x : Found} {ys : List Found} {as : List DeclClass} (adm : as.contains x.cls = true)
    (rest : ∀ y ∈ ys, y = x ∨ as.contains y.cls = false) :
    ((x :: ys).foldl (fun (acc : List Found) (x : Found) =>
      if acc.any (·.key == x.key) then acc else acc ++ [x]) []).filter (as.contains ·.cls) = [x] := by
  obtain ⟨zs, e, all⟩ := dedup_prefix ys [x]
  have first : (x :: ys).foldl (fun (acc : List Found) (x : Found) =>
      if acc.any (·.key == x.key) then acc else acc ++ [x]) [] = [x] ++ zs := by
    rw [List.foldl_cons]
    exact e
  have none : zs.filter (as.contains ·.cls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz bad
    obtain ⟨mem, apart⟩ := all z hz
    rcases rest z mem with eq | no
    · subst eq
      simp at apart
    · rw [no] at bad
      cases bad
  rw [first, List.filter_append, none, List.append_nil, List.filter_cons, List.filter_nil]
  rw [ite_eq_left adm]

theorem cons_of_all {α : Type} {L : List α} {c : α} (mem : c ∈ L) (all : ∀ c' ∈ L, c' = c) :
    ∃ ys, L = c :: ys ∧ ∀ y ∈ ys, y = c := by
  cases L with
  | nil => cases mem
  | cons y ys =>
    obtain rfl := all y List.mem_cons_self
    exact ⟨ys, rfl, fun z hz => all z (List.mem_cons_of_mem _ hz)⟩

/-- A name no admitted local has is looked up among the module candidates. -/
theorem candidates_of {sc : NameScope} {u : NameUse} {n : String} (hs : u.path.single? = some n)
    (free : ∀ l ∈ sc.locals, l.name = n → l.cls ∈ u.admits → False) :
    sc.candidates u = (moduleCandidates sc u.domain n).filter (u.admits.contains ·.cls) := by
  have none : ((sc.locals.filter fun l => l.name == n && l.cls.domain == u.domain &&
      l.region.covers sc.d.stmts u.point).map Found.local).filter (u.admits.contains ·.cls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx bad
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem, cond⟩ := List.mem_filter.mp hl
    simp only [Bool.and_eq_true, beq_iff_eq] at cond
    exact free l mem cond.1.1 (List.contains_iff_mem.mp bad)
  unfold NameScope.candidates
  simp only [hs]
  rw [List.filter_append, none, List.nil_append]

/-! ## One declaration of an accepted module -/

/-- What MOD-4 and TYPE-6 give any declaration of a module they accept. -/
structure Listed (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView) : Prop where
  listed : (f, d) ∈ moduleDecls p m
  source : SourceFormat p
  inventory : type6Inventory pr l3 p m = []
  aliases : Modules.mod4 pr p m = []

theorem fnParam_binder {d : DeclView} {x : Modules.LocalName} (mem : x ∈ d.localDecls)
    (sort : x.sort = .fnParam) :
    x.domain = some .callable ∧ ∃ g ∈ d.header.generics, g.name = x.name := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  change k = .fnParam at sort
  subst k
  change dom = some .callable ∧ ∃ g ∈ d.header.generics, g.name = name
  simp only [DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp gens
    try dsimp only at h
    cases group : g.kind == "interface" with
    | true =>
      simp only [group, ↓reduceIte] at h
      obtain ⟨b, _, e⟩ := List.mem_map.mp h
      cases ty : Modules.isTypeId b <;> simp [Modules.groupBinder, ty] at e
    | false =>
      cases c : g.kind == "const" with
      | true => simp [group, c] at h
      | false =>
        cases fn : g.kind == "fn" with
        | true =>
          simp [group, c, fn] at h
          exact ⟨h.2.1, g, hg, h.1.symm⟩
        | false => simp [group, c, fn] at h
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

section Declaration

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

/-- MOD-4: an alias that binds a target in a local's domain does not have the
local's spelling. -/
theorem Listed.alias_local (S : Listed pr l3 p m f d) {x : Modules.LocalName} (hx : x ∈ d.localDecls)
    {dom : Modules.Domain} (own : x.domain = some dom) (sort : x.sort ≠ .result)
    {a : Modules.AliasView} (ha : a ∈ (p.view f).aliases) (name : a.name = x.name) {t : Target}
    (target : Modules.aliasTarget p m f a = .target t) (has : t.domains.contains dom = true) : False := by
  obtain ⟨hf, hdv⟩ := RootFields.record_of S.listed
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have row := List.flatMap_eq_nil_iff.mp S.aliases f hf
  have one := List.filterMap_eq_nil_iff.mp row (i, a) (indexed_iff.mpr hi)
  simp only [target] at one
  have coll := Option.map_eq_none_iff.mp one
  have sort' : (x.sort == .result) = false := by
    rw [sort_beq]
    simpa using sort
  have hloc : (x.name, dom) ∈ (p.view f).locals := by
    unfold Modules.RecordView.locals
    refine List.mem_flatMap.mpr ⟨d, hdv, List.mem_filterMap.mpr ⟨x, hx, ?_⟩⟩
    simp only [sort', own, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  have any : ((p.view f).locals.any fun (n, dom) => n == a.name && t.domains.contains dom) = true :=
    List.any_eq_true.mpr ⟨_, hloc, by simp only [name, has, beq_self_eq_true, Bool.and_true]⟩
  unfold Modules.aliasCollision at coll
  dsimp only at coll
  rw [any] at coll
  split at coll
  · cases coll
  split at coll
  · cases coll
  split at coll
  · cases coll
  · cases coll

/-- Conditions 3 and 5 of TYPE-6 on a declaration's local name. -/
theorem Listed.free (S : Listed pr l3 p m f d) {l : LocalDecl} (mem : l ∈ localsOf d) (sort : l.sort ≠ .result) :
    preludeConflicts pr l3 l.name [l.cls] = [] ∧
      ∀ e ∈ (Modules.inventory p m).map (·.2), e.name = l.name →
        ∀ c ∈ kindClasses e.kind, competes c l.cls false = false := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have ok := local_faults_nil S.inventory S.listed
  have cond : localCondition pr l3 d.stmts ((Modules.inventory p m).map (·.2)) (localsOf d) k l = none := by
    have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2 (k, l) (indexed_iff.mpr hk)
    simpa using this
  have sort' : (l.sort == .result) = false := by simpa using sort
  unfold localCondition at cond
  try dsimp only at cond
  split at cond
  · contradiction
  split at cond
  · contradiction
  simp only [sort', Bool.false_eq_true, ↓reduceIte] at cond
  split at cond
  · contradiction
  rename_i none3
  split at cond
  · contradiction
  split at cond
  · contradiction
  rename_i none5
  refine ⟨none3, fun e he name c hc => ?_⟩
  unfold shadowed at none5
  have flat := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp none5).2 e
    (List.mem_filter.mpr ⟨he, by simpa using name⟩)
  have empty := List.map_eq_nil_iff.mp flat
  have := List.filter_eq_nil_iff.mp empty c hc
  simpa using this

/-- No local of the declaration shares a use class with what the module level
gives its spelling. -/
theorem Listed.no_local (S : Listed pr l3 p m f d) {x : Modules.LocalName} (hx : x ∈ d.localDecls)
    {dom : Modules.Domain} (own : x.domain = some dom) (sort : x.sort = .typeParam ∨ x.sort = .fnParam)
    {t : Target} (res : Modules.resolveName pr p m f dom x.name = some t) {c : DeclClass}
    (cls : c ∈ targetClasses pr l3 t) (here : competes c (localClass x.sort) false = true)
    (back : competes (localClass x.sort) c false = true) : False := by
  have mem : x.decl ∈ localsOf d := List.mem_map.mpr ⟨x, hx, rfl⟩
  have plain : x.sort ≠ .result := by rcases sort with h | h <;> rw [h] <;> decide
  have named : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have sorted : x.decl.sort ≠ .result := by
    have e : x.decl.sort = localSort x.sort := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
    rw [e]
    rcases sort with h | h <;> rw [h] <;> decide
  have free := S.free mem sorted
  rw [decl_cls, named] at free
  unfold Modules.resolveName at res
  split at res
  · rename_i a found
    split at res
    · rename_i t' target
      split at res
      · rename_i has
        cases res
        exact S.alias_local hx own plain (List.mem_of_find?_eq_some found)
          (by simpa using List.find?_some found) target has
      · cases res
    · cases res
  · split at res
    · rename_i e found
      cases res
      have at' := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at at'
      obtain ⟨g, inv⟩ := visible_inventory (RootFields.record_of S.listed).1 (List.mem_of_find?_eq_some found)
      have := free.2 e (List.mem_map.mpr ⟨_, inv, rfl⟩) at'.1 c cls
      rw [here] at this
      cases this
    · split at res <;> cases res
      have := preludeConflicts_nil free.1 _ List.mem_cons_self c cls
      rw [back] at this
      cases this

/-- The local a class of the nominal domain, or a function's class, selects. -/
theorem Listed.no_type_local (S : Listed pr l3 p m f d) {n : String} {t : Target} {c : DeclClass}
    (res : Modules.resolveName pr p m f .typeName n = some t) (cls : c ∈ targetClasses pr l3 t)
    (hc : c = .interface ∨ c = .nominalType) :
    ∀ l ∈ localsOf d, l.name = n → l.cls ∈ [DeclClass.interface, .genericType, .nominalType] → False := by
  intro l hl name adm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  have named : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have sort : x.sort = .typeParam := by
    rw [decl_cls] at adm
    revert adm
    cases x.sort <;> decide
  rw [← name, named] at res
  refine S.no_local hx (RootFields.param_domain hx sort) (.inl sort) res cls ?_ ?_ <;>
    rw [sort] <;> rcases hc with rfl | rfl <;> decide

theorem Listed.no_fn_local (S : Listed pr l3 p m f d) {n : String} {t : Target}
    (res : Modules.resolveName pr p m f .callable n = some t) (cls : .function ∈ targetClasses pr l3 t) :
    ∀ l ∈ localsOf d, l.name = n → l.cls ∈ [DeclClass.function, .fnParam] → False := by
  intro l hl name adm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  have named : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have sort : x.sort = .fnParam := by
    rw [decl_cls] at adm
    revert adm
    cases x.sort <;> decide
  rw [← name, named] at res
  refine S.no_local hx ((fnParam_binder hx sort).1) (.inr sort) res cls ?_ ?_ <;> rw [sort] <;> decide

/-! ## The classes of one target -/

theorem nominal_class {t : Target} {c : DeclClass} (cls : c ∈ targetClasses pr l3 t)
    (hc : c = .interface ∨ c = .nominalType) :
    ∀ c' ∈ (targetClasses pr l3 t).filter (·.domain == .nominal), c' = c := by
  intro c' h
  obtain ⟨mem, dom⟩ := List.mem_filter.mp h
  have dom' : c'.domain = .nominal := by simpa using dom
  cases t with
  | module _ => cases mem
  | variant _ _ _ =>
    have e : c' = .enumVariant := List.mem_singleton.mp mem
    subst e
    cases dom'
  | prelude n dm =>
    have one := prelClasses_nominal cls (by rcases hc with rfl | rfl <;> rfl)
    exact (prelClasses_nominal mem dom').trans one.symm
  | decl r e =>
    change c' ∈ kindClasses e.kind at mem
    change c ∈ kindClasses e.kind at cls
    revert mem cls dom'
    rcases hc with rfl | rfl <;> cases e.kind <;> cases c' <;> decide

theorem function_class {t : Target} (cls : .function ∈ targetClasses pr l3 t) :
    ∀ c' ∈ (targetClasses pr l3 t).filter (·.domain == .lexical), c' = .function := by
  intro c' h
  obtain ⟨mem, dom⟩ := List.mem_filter.mp h
  have dom' : c'.domain = .lexical := by simpa using dom
  cases t with
  | module _ => cases mem
  | variant _ _ _ =>
    have e : c' = .enumVariant := List.mem_singleton.mp mem
    subst e
    cases dom'
  | prelude n dm => exact (prelClasses_lexical mem dom').1
  | decl r e =>
    change c' ∈ kindClasses e.kind at mem
    change DeclClass.function ∈ kindClasses e.kind at cls
    revert mem cls
    cases e.kind <;> cases c' <;> decide

/-- PRE-1 declares no value. -/
theorem prelude_values (n : String) : pr.prel.any (fun x => x.1 == n && x.2 == .value) = false := by
  have all : Prelude.moduleNames.all (fun x => x.2 != .value) = true := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x, mem, at'⟩ := List.any_eq_true.mp h
  have ne := List.all_eq_true.mp all x mem
  have dom := domain_of_beq (Bool.and_eq_true_iff.mp at').2
  rw [dom] at ne
  exact absurd ne (by decide)

/-- What a path names in the value domain is no callable. -/
theorem value_class {q : Modules.Path} {t : Target} (res : Modules.resolvePath pr p m f .value q = some t) :
    ∀ c ∈ targetClasses pr l3 t, [DeclClass.function, .fnParam].contains c = false := by
  intro c cls
  cases t with
  | module _ => cases cls
  | variant _ _ _ =>
    have e : c = .enumVariant := List.mem_singleton.mp cls
    subst e
    rfl
  | prelude n dm =>
    obtain ⟨_, _, name⟩ := resolvePath_prelude res
    have := (resolveName_prelude name).2.2.2.2
    rw [prelude_values] at this
    cases this
  | decl r e =>
    obtain ⟨_, _, _, hit⟩ := resolvePath_found res
    have dom := lookupIn_domain hit
    change c ∈ kindClasses e.kind at cls
    revert dom cls
    cases e.kind <;> cases c <;> decide

/-! ## The two lookups of one head -/

theorem Listed.nominal_lookup (S : Listed pr l3 p m f d) {q : Modules.Path} {t : Target} {c : DeclClass}
    (res : Modules.resolvePath pr p m f .typeName q = some t) (cls : c ∈ targetClasses pr l3 t)
    (hc : c = .interface ∨ c = .nominalType) (pt : Point) :
    lookup (NameScope.of pr l3 p m f d) (constNominalUse q pt) = .ok (.target t c) := by
  have adm : [DeclClass.interface, .genericType, .nominalType].contains c = true := by
    rcases hc with rfl | rfl <;> rfl
  have nom : c.domain = .nominal := by rcases hc with rfl | rfl <;> rfl
  cases hs : q.single? with
  | none =>
    have one : (targetClasses pr l3 t).filter [DeclClass.interface, .genericType, .nominalType].contains = [c] := by
      cases t with
      | module _ => cases cls
      | variant _ _ _ =>
        have e : c = .enumVariant := List.mem_singleton.mp cls
        subst e
        cases nom
      | prelude n dm =>
        obtain ⟨n', e, _⟩ := resolvePath_prelude res
        rw [e] at hs
        cases hs
      | decl r e =>
        change c ∈ kindClasses e.kind at cls
        show (kindClasses e.kind).filter _ = _
        revert cls
        rcases hc with rfl | rfl <;> cases e.kind <;> decide
    have res' : Modules.resolvePath (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
        (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .typeName q = some t := res
    have one' : (targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t).filter
        [DeclClass.interface, .genericType, .nominalType].contains = [c] := one
    unfold lookup
    simp only [constNominalUse, typeNameUse, hs, NameDomain.moduleDomains, List.filterMap_cons,
      List.filterMap_nil, res', List.flatMap_cons, List.flatMap_nil, List.append_nil, one', List.map_cons,
      List.map_nil]
  | some n =>
    have here : Modules.resolveName pr p m f .typeName n = some t := by
      rw [single_eq hs, path_here] at res
      exact res
    refine lookup_of_candidates (n := n) rfl hs ?_
    rw [candidates_of (n := n) hs (S.no_type_local here cls hc)]
    obtain ⟨ys, list, all⟩ := cons_of_all
      (List.mem_filter.mpr ⟨cls, by simpa using nom⟩) (nominal_class cls hc)
    have cands : moduleCandidates (NameScope.of pr l3 p m f d) .nominal n =
        (Found.target t c :: ys.map (Found.target t)).foldl (fun (acc : List Found) (x : Found) =>
          if acc.any (·.key == x.key) then acc else acc ++ [x]) [] := by
      have here' : Modules.resolveName (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
          (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .typeName n = some t := here
      have list' : (targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t).filter
          (·.domain == .nominal) = c :: ys := list
      unfold moduleCandidates
      simp only [NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, here',
        List.flatMap_cons, List.flatMap_nil, List.append_nil, list', List.map_cons]
    show (moduleCandidates (NameScope.of pr l3 p m f d) .nominal n).filter
      ([DeclClass.interface, .genericType, .nominalType].contains ·.cls) = _
    rw [cands]
    refine dedup_one adm fun y hy => ?_
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
    exact .inl (by rw [all c' hc'])

theorem Listed.callable_lookup (S : Listed pr l3 p m f d) {q : Modules.Path} {t : Target}
    (res : Modules.resolvePath pr p m f .callable q = some t) (cls : .function ∈ targetClasses pr l3 t)
    (pt : Point) (s : Site) :
    lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s) = .ok (.target t .function) := by
  have res' : Modules.resolvePath (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
      (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .callable q = some t := res
  have value : ∀ t', Modules.resolvePath (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
      (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .value q = some t' →
      ∀ c ∈ targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t',
        [DeclClass.function, .fnParam].contains c = false :=
    fun t' h => value_class h
  cases hs : q.single? with
  | none =>
    have one : (targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t).filter
        [DeclClass.function, .fnParam].contains = [.function] := by
      cases t with
      | module _ => cases cls
      | variant _ _ _ => cases List.mem_singleton.mp cls
      | prelude n dm =>
        obtain ⟨n', e, _⟩ := resolvePath_prelude res
        rw [e] at hs
        cases hs
      | decl r e =>
        change DeclClass.function ∈ kindClasses e.kind at cls
        show (kindClasses e.kind).filter _ = _
        revert cls
        cases e.kind <;> decide
    unfold lookup
    cases hv : Modules.resolvePath (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
        (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .value q with
    | none =>
      simp only [fnArgUse, hs, NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, res', hv,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, one, List.map_cons, List.map_nil]
    | some t' =>
      have none : (targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t').filter
          [DeclClass.function, .fnParam].contains = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc bad
        rw [value t' hv c hc] at bad
        cases bad
      simp only [fnArgUse, hs, NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, res', hv,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, one, none, List.map_cons, List.map_nil]
  | some n =>
    have qn := single_eq hs
    subst qn
    refine lookup_of_candidates (n := n) rfl rfl ?_
    rw [candidates_of (n := n) rfl (S.no_fn_local (t := t) res cls)]
    obtain ⟨ys, list, all⟩ := cons_of_all
      (List.mem_filter.mpr ⟨cls, rfl⟩) (function_class cls)
    have list' : (targetClasses (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).l3 t).filter
        (·.domain == .lexical) = .function :: ys := list
    have here : Modules.resolveName (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
        (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .callable n = some t := res
    obtain ⟨zs, cands, rest⟩ : ∃ zs, moduleCandidates (NameScope.of pr l3 p m f d) .lexical n =
        (Found.target t .function :: zs).foldl (fun (acc : List Found) (x : Found) =>
          if acc.any (·.key == x.key) then acc else acc ++ [x]) [] ∧
        ∀ z ∈ zs, z = Found.target t .function ∨ [DeclClass.function, .fnParam].contains z.cls = false := by
      have own : ∀ z ∈ ys.map (Found.target t), z = Found.target t .function ∨
          [DeclClass.function, .fnParam].contains z.cls = false := by
        intro z hz
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hz
        exact .inl (by rw [all c' hc'])
      unfold moduleCandidates
      cases hv : Modules.resolveName (NameScope.of pr l3 p m f d).pr (NameScope.of pr l3 p m f d).p
          (NameScope.of pr l3 p m f d).m (NameScope.of pr l3 p m f d).f .value n with
      | none =>
        refine ⟨ys.map (Found.target t), ?_, own⟩
        simp only [NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, here, hv,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, list', List.map_cons]
      | some t' =>
        refine ⟨ys.map (Found.target t) ++ ((targetClasses (NameScope.of pr l3 p m f d).pr
          (NameScope.of pr l3 p m f d).l3 t').filter (·.domain == .lexical)).map (Found.target t'), ?_, ?_⟩
        · simp only [NameDomain.moduleDomains, List.filterMap_cons, List.filterMap_nil, here, hv,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, list', List.map_cons, List.cons_append]
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact own z h
          · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
            exact .inr (value t' hv c' (List.mem_filter.mp hc').1)
    show (moduleCandidates (NameScope.of pr l3 p m f d) .lexical n).filter
      ([DeclClass.function, .fnParam].contains ·.cls) = _
    rw [cands]
    exact dedup_one rfl rest

/-- A head whose resolved declaration has a const parameter at a position is
what the lookup of the head finds, at every point and site. Neither a
const slot nor the kinds of the other arguments take part. -/
theorem Listed.agrees (S : Listed pr l3 p m f d) {dom : Modules.Domain} {q : Modules.Path} {j : Nat} {ty : Ty}
    (hd : dom = .callable ∨ dom = .typeName) (recv : ReceivesConst (NameScope.of pr l3 p m f d) dom q j ty)
    (pt : Point) (s : Site) : ConstHeadAgrees (NameScope.of pr l3 p m f d) pt s dom q := by
  unfold ReceivesConst at recv
  split at recv
  · rename_i r e res
    have res : Modules.resolvePath pr p m f dom q = some (.decl r e) := res
    obtain ⟨dst, name, _, get⟩ := recv
    obtain ⟨n, nm, _, hit⟩ := resolvePath_found res
    have own := lookupIn_domain hit
    rcases hd with rfl | rfl
    · have func : DeclClass.function ∈ targetClasses pr l3 (.decl r e) := by
        show DeclClass.function ∈ kindClasses e.kind
        revert own
        cases e.kind <;> decide
      exact ⟨_, _, res, S.callable_lookup res func pt s⟩
    · have nominal : ∃ c, c ∈ kindClasses e.kind ∧ (c = .interface ∨ c = .nominalType) := by
        have notBinding : e.kind ≠ .binding := by
          intro k
          obtain ⟨g, mem⟩ := lookupIn_member hit
          have shape := S.source.shape g e mem
          have gh : SourceRecord.genericHeader e = true := by
            cases h : SourceRecord.genericHeader e
            · simp [SourceRecord.shape, h] at shape
            · rfl
          simp only [SourceRecord.genericHeader, k] at gh
          have empty : e.header.generics = [] := List.isEmpty_iff.mp gh
          rw [empty] at get
          simp [expandParams, paramHeads, Modules.indexed] at get
        revert own notBinding
        cases e.kind
        case struct => exact fun _ _ => ⟨.nominalType, by decide, .inr rfl⟩
        case enum => exact fun _ _ => ⟨.nominalType, by decide, .inr rfl⟩
        case interface => exact fun _ _ => ⟨.interface, by decide, .inl rfl⟩
        case binding => exact fun _ h => absurd rfl h
        all_goals exact fun h => by cases h
      obtain ⟨c, cls, hc⟩ := nominal
      exact ⟨_, _, res, S.nominal_lookup (t := .decl r e) res cls hc pt⟩
  · rename_i n dm res
    have res : Modules.resolvePath pr p m f dom q = some (.prelude n dm) := res
    obtain ⟨n', _, name⟩ := resolvePath_prelude res
    obtain ⟨rfl, rfl, _, _, listed⟩ := resolveName_prelude name
    obtain ⟨x, mem, at'⟩ := List.any_eq_true.mp listed
    obtain ⟨spelled, inDom⟩ := Bool.and_eq_true_iff.mp at'
    have inDom := domain_of_beq inDom
    rcases hd with rfl | rfl
    · have func : DeclClass.function ∈ targetClasses pr l3 (.prelude n .callable) := by
        show DeclClass.function ∈ prelClasses pr l3 n
        unfold prelClasses
        refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, List.mem_filter.mpr ⟨mem, spelled⟩, ?_⟩)
        rw [inDom]
      exact ⟨_, _, res, S.callable_lookup res func pt s⟩
    · rw [ite_eq_left (by rfl)] at recv
      obtain ⟨decl, found, _⟩ := recv
      have cls : DeclClass.nominalType ∈ targetClasses pr l3 (.prelude n .typeName) := by
        show DeclClass.nominalType ∈ prelClasses pr l3 n
        unfold prelClasses
        refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, List.mem_filter.mpr ⟨mem, spelled⟩, ?_⟩)
        have known : (Prelude.decls.any (·.1 == .prelude n)) = true :=
          List.any_eq_true.mpr ⟨_, found, by simp⟩
        rw [inDom]
        simp only [known, Bool.or_true, ↓reduceIte]
      exact ⟨_, _, res, S.nominal_lookup (t := .prelude n .typeName) res cls (.inr rfl) pt⟩
  · exact recv.elim
  · exact recv.elim
  · exact recv.elim

end Declaration

open ArgumentExpansion (Slice)
open ArgumentExpansion.Prefix (children)
open ApplicationReports (InRecord)

/-! ## The parameter at a position -/

theorem const_kind {xs : List Argument} {j : Nat} {c : CArg} (hit : xs[j]? = some (.constant c)) :
    (xs.map Argument.kind)[j]? = some .const := by
  rw [List.getElem?_map, hit]
  rfl

theorem const_param {ps : List XParam} {j : Nat} (hit : (ps.map kindOf)[j]? = some .const) :
    ∃ n ty, ps[j]? = some (.c n ty) := by
  rw [List.getElem?_map] at hit
  obtain ⟨x, get, kind⟩ := Option.map_eq_some_iff.mp hit
  cases x with
  | ty => cases kind
  | c n ty => exact ⟨n, ty, get⟩
  | fn => cases kind

/-- An omitted trailing capacity shortens the written list, so it moves no
written argument. -/
theorem const_prefix {as ks : List Kind} {j : Nat} (hit : as[j]? = some .const)
    (fits : as = ks ∨ as ++ [.const] = ks) : ks[j]? = some .const := by
  rcases fits with rfl | rfl
  · exact hit
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit

theorem receives_decl {sc : NameScope} {dom : Modules.Domain} {q : Modules.Path} {r : DeclRef} {a : DeclView}
    {dst : NameScope} {j : Nat} {n : String} {ty : Ty}
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f dom q = some (.decl r a)) (scope : scopeOf sc r a = some dst)
    (get : (expandParams dst a.header.generics)[j]? = some (.c n ty)) : ReceivesConst sc dom q j ty := by
  unfold ReceivesConst
  rw [res]
  exact ⟨dst, n, scope, get⟩

/-! ## The header of a nominal -/

/-- A prelude or host nominal's const parameters are its capacities, and the
host declares none. -/
theorem fixed_const {sc : NameScope} {id : DeclId} (fixed : ∀ n x, id ≠ .program n x) {ks : List Kind} {j : Nat}
    (known : nominalHeader sc id = some ks) (hit : ks[j]? = some .const) :
    ∃ n d, id = .prelude n ∧ (DeclId.prelude n, d) ∈ Prelude.decls ∧ d.tparams.length ≤ j ∧
      j < d.tparams.length + d.cparams := by
  obtain ⟨d, get, rfl⟩ : ∃ d, (Inventory.of []).find? id = some d ∧
      List.replicate d.tparams.length Kind.ty ++ List.replicate d.cparams Kind.const = ks := by
    cases id with
    | program n x => exact (fixed n x rfl).elim
    | prelude | host =>
      simp only [nominalHeader, constructionHeader, Option.map_map] at known
      obtain ⟨d, get, eq⟩ := Option.map_eq_some_iff.mp known
      exact ⟨d, get, eq⟩
  have place : d.tparams.length ≤ j ∧ j < d.tparams.length + d.cparams := by
    simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate] at hit
    split at hit
    · cases hit
    · split at hit
      · exact ⟨by omega, by omega⟩
      · cases hit
  have mem : (id, d) ∈ (Inventory.of []).decls := by
    unfold Inventory.find? at get
    obtain ⟨⟨i, e⟩, found, eq⟩ := Option.map_eq_some_iff.mp get
    have same : i = id := by simpa using List.find?_some found
    have here := List.mem_of_find?_eq_some found
    subst same
    cases eq
    exact here
  have mem' : (id, d) ∈ Prelude.decls ++ Host.decls := by
    simpa [Inventory.of] using mem
  rcases List.mem_append.mp mem' with prel | host
  · have all : Prelude.decls.all (fun x => match x.1 with | .prelude _ => true | _ => false) = true := by
      decide +kernel
    have one := List.all_eq_true.mp all _ prel
    cases id with
    | prelude n => exact ⟨n, d, rfl, prel, place⟩
    | program | host => cases one
  · have all : Host.decls.all (fun x => x.2.cparams == 0) = true := by decide +kernel
    have one : d.cparams = 0 := by simpa using List.all_eq_true.mp all _ host
    omega

theorem prelude_receives {sc : NameScope} {q : Modules.Path} {n : String} {dm : Modules.Domain} {d : Decl} {j : Nat}
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.prelude n dm))
    (mem : (DeclId.prelude n, d) ∈ Prelude.decls) (low : d.tparams.length ≤ j)
    (high : j < d.tparams.length + d.cparams) : ReceivesConst sc .typeName q j Ty.u64 := by
  unfold ReceivesConst
  rw [res]
  dsimp only
  rw [ite_eq_left (by rfl)]
  exact ⟨d, mem, low, high, rfl⟩

theorem inventoryScope_some {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {n : String}
    {accept : Modules.DeclKind → Bool} {src : NameScope} (h : inventoryScope pr l3 p m n accept = some src) :
    ∃ g b, (g, b) ∈ Modules.inventory p m ∧ b.name = n ∧ accept b.kind = true ∧
      src = NameScope.of pr l3 p m g b := by
  unfold inventoryScope at h
  obtain ⟨⟨g, b⟩, get, eq⟩ := Option.bind_eq_some_iff.mp h
  have both := List.find?_some get
  change (b.name == n && accept b.kind) = true at both
  have both := Bool.and_eq_true_iff.mp both
  exact ⟨g, b, List.mem_of_find?_eq_some get, eq_of_beq both.1, both.2, (Option.some.inj eq).symm⟩

theorem present {p : Program} (src : SourceFormat p) (n : ModId) {a : DeclView} (reg : p.isRegistered n = true)
    (mem : a ∈ (p.view n.interfaceFile).decls) : n.interfaceFile ∈ p.recordsOf n := by
  have file := src.interfaces n
  have nonempty : (p.view n.interfaceFile).decls.isEmpty = false := by
    cases e : (p.view n.interfaceFile).decls with
    | nil => rw [e] at mem; cases mem
    | cons => rfl
  simpa [SourceRecord.interfaceRecorded, reg, nonempty] using file

section Declaration

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}
  {u : Modules.BoundUnit} {q : Modules.Path} {pt : Point} {s : Site} {j : Nat}

/-- A struct or enum of a module declares the header its identity has: the
inventory of its module declares its name once. -/
theorem Listed.program_receives (S : Listed pr l3 p m f d) (args : ArgumentsPass pr l3 p)
    (unit : Selection.InUnit u (NameScope.of pr l3 p m f d)) {r : DeclRef} {a : DeclView}
    (home : Selection.Home u r) (res : Modules.resolvePath pr p m f .typeName q = some (.decl r a))
    (kind : a.kind = .struct ∨ a.kind = .enum) {ks : List Kind}
    (known : nominalHeader (NameScope.of pr l3 p m f d) (DeclId.ofRef p.stdRoot r) = some ks)
    (hit : ks[j]? = some .const) : ∃ ty, ReceivesConst (NameScope.of pr l3 p m f d) .typeName q j ty := by
  have found : PartTypes.resolved (NameScope.of pr l3 p m f d) q = some (.decl r a) := by
    rw [resolved_path]
    exact res
  obtain ⟨dst, scope, ref⟩ := Resolution.resolved_scope
    (fun n _ reg _ _ mem => present S.source n reg mem) (RootFields.record_of S.listed).1 found
  have own := unit.scope home scope
  have same : dst = NameScope.of pr l3 p dst.m dst.f a := by
    obtain ⟨⟨n, g⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  have hd : dst.d = a := congrArg NameScope.d same
  have prog : dst.p = p := congrArg NameScope.p same
  have bound : Modules.boundUnit p = .ok u := unit.formed
  have hm : dst.m ∈ p.unitModules := by
    simpa only [Modules.Program.unitModules, bound] using own.home
  have listed : (dst.f, dst.d) ∈ moduleDecls dst.p dst.m :=
    List.mem_flatMap.mpr ⟨_, own.file, List.mem_map.mpr ⟨_, own.decl, rfl⟩⟩
  rw [prog, hd] at listed
  have mem : (dst.f, a) ∈ Modules.inventory p dst.m :=
    Resolution.inventory_mem listed (by rcases kind with k | k <;> rw [k] <;> decide)
  have back := DeclId.toRef_ofRef p.stdRoot r
  cases which : DeclId.ofRef p.stdRoot r with
  | prelude x =>
    rw [which, ref] at back
    cases back
  | host x =>
    rw [which] at known
    obtain ⟨_, _, bad, _⟩ := fixed_const (by intro _ _ h; cases h) known hit
    cases bad
  | program n x =>
    rw [which, ref] at back
    change DeclRef.decl n x = .decl dst.m a.name at back
    injection back with hn hx
    subst hn hx
    rw [which] at known
    obtain ⟨hdr, inner, eqk⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨src, at', rfl⟩ := Option.map_eq_some_iff.mp inner
    change header src = ks at eqk
    subst eqk
    obtain ⟨g, b, mem', name, nominal, rfl⟩ := inventoryScope_some at'
    have domain : b.kind.domain = a.kind.domain := by
      have all (k : Modules.DeclKind) : (k == .struct || k == .enum) = true → k.domain = .typeName := by
        cases k <;> decide
      rw [all b.kind nominal]
      rcases kind with k | k <;> rw [k] <;> rfl
    have eq := inventoryConditionsGiveOnce pr l3 p dst.m (args _ hm).1 _ mem' _ mem name domain
    cases eq
    rw [header_eq] at hit
    obtain ⟨n, ty, get⟩ := const_param hit
    refine ⟨ty, receives_decl (n := n) (dst := dst) res scope ?_⟩
    rw [same]
    exact get

/-! ## The head of a written type application -/

theorem typeName_kinds {sc : NameScope} (encoding : ArgumentEncoding) {ws : List TyW} {found : Found}
    {xs : List Argument} {c : CArg} (get : lookup sc (typeNameUse q pt s) = .ok found)
    (ok : typeApplicationFault sc pt s q ws = none) (read : Expands sc pt s ws xs)
    (hit : xs[j]? = some (.constant c)) :
    ∃ id ts cs fs, namedTy found [] sc = .named id ts cs fs ∧
      ((nominalHeader sc id).getD ((nominalParams sc q pt).map kindOf))[j]? = some .const := by
  obtain ⟨_, law⟩ := encoding
  obtain ⟨args, actual, kinds⟩ := law.expandedKinds read
  have actual := Scope.argumentKinds_of (congrArg Prod.fst actual)
  have here : (args.map XArg.kindOf)[j]? = some .const := by
    rw [kinds]
    exact const_kind hit
  cases named : namedTy found [] sc with
  | named id ts cs fs =>
    refine ⟨id, ts, cs, fs, rfl, ?_⟩
    simp only [typeApplicationFault, get, actual, named, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · rename_i same
      refine const_prefix here ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at same
      exact same.imp_right And.left
    · cases ok
  | _ =>
    exfalso
    simp only [typeApplicationFault, get, actual, named, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · rename_i same
      simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at same
      rw [same] at here
      cases j <;> simp at here
    · cases ok

theorem nominal_kind (k : Modules.DeclKind) (c : DeclClass) (hc : c ∈ kindClasses k)
    (ad : c ∈ [DeclClass.genericType, .nominalType]) : k = .struct ∨ k = .enum := by
  revert hc ad
  cases k <;> cases c <;> decide

theorem Listed.typeName_receives (S : Listed pr l3 p m f d) (args : ArgumentsPass pr l3 p)
    (unit : Selection.InUnit u (NameScope.of pr l3 p m f d)) (path : q ∈ d.paths) {ws : List TyW}
    {found : Found} {xs : List Argument} {c : CArg}
    (get : lookup (NameScope.of pr l3 p m f d) (typeNameUse q pt s) = .ok found)
    (ok : typeApplicationFault (NameScope.of pr l3 p m f d) pt s q ws = none)
    (read : Expands (NameScope.of pr l3 p m f d) pt s ws xs) (hit : xs[j]? = some (.constant c)) :
    ∃ ty, ReceivesConst (NameScope.of pr l3 p m f d) .typeName q j ty := by
  obtain ⟨id, ts, cs, fs, named, kind⟩ := typeName_kinds argumentEncoding get ok read hit
  have known := typeName_header (RootFields.record_of S.listed).1 S.source.interfacesRecorded get named
  obtain ⟨ks, known⟩ := Option.isSome_iff_exists.mp known
  rw [known, Option.getD_some] at kind
  cases found with
  | «local» l => simp [namedTy] at named
  | target t cls =>
    obtain ⟨res, inTarget, admitted⟩ := PartTypes.target_source (u := typeNameUse q pt s) rfl get
    rw [resolved_path] at res
    cases t with
    | decl r a =>
      have eq : id = DeclId.ofRef p.stdRoot r := PartTypes.namedTy_target named
      subst eq
      exact S.program_receives args unit (unit.declaration (use := typeNameUse q pt s) (.inr path) get) res
        (nominal_kind _ cls inTarget admitted) known kind
    | prelude n dm =>
      have eq : id = .prelude n := PartTypes.namedTy_target named
      subst eq
      obtain ⟨n', decl, same, mem, low, high⟩ := fixed_const (by intro _ _ h; cases h) known kind
      cases same
      exact ⟨_, prelude_receives res mem low high⟩
    | module => simp [namedTy] at named
    | variant => simp [namedTy] at named

end Declaration

/-! ## The interface a binding names -/

theorem binding_receives {sc : NameScope} (locals : sc.locals = localsOf sc.d) {q : Modules.Path}
    {items : List TyW} {dst : NameScope} {xs : List Argument} {j : Nat} {c : CArg}
    (target : BindingResult sc q items dst xs) (kinds : xs.map Argument.kind = header dst)
    (hit : xs[j]? = some (.constant c)) : ∃ ty, ReceivesConst sc .typeName q j ty := by
  obtain ⟨⟨r, i, group, scope⟩, _⟩ := target
  have res := (PartTypes.target_source (u := bindUse q _) rfl (Resolution.binding_interface locals group)).1
  rw [resolved_path] at res
  have decl : dst.d = i := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
    rfl
  have here := const_kind hit
  rw [kinds, header_eq, decl] at here
  obtain ⟨n, ty, get⟩ := const_param here
  exact ⟨ty, receives_decl res scope get⟩

/-! ## The function a callable names -/

section Callable

variable {sc : NameScope} {u : Modules.BoundUnit} {q : Modules.Path} {pt : Point} {s : Site} {j : Nat}
  {ks : List Kind}

theorem callable_path {t : Target} {cls : DeclClass} (get : lookup sc (fnArgUse q pt s) = .ok (.target t cls)) :
    Modules.resolvePath sc.pr sc.p sc.m sc.f .callable q = some t := by
  obtain ⟨⟨md, dom, res⟩, cl, adm⟩ := lexical_source (u := fnArgUse q pt s) rfl get
  rcases dom with rfl | rfl
  · exact res
  · have no := value_class (l3 := sc.l3) res cls cl
    have yes : [DeclClass.function, .fnParam].contains cls = true := List.contains_iff_mem.mpr adm
    rw [yes] at no
    cases no

theorem prelude_function_receives {n : String} {dm : Modules.Domain} {cls : DeclClass}
    (get : lookup sc (fnArgUse q pt s) = .ok (.target (.prelude n dm) cls))
    (known : functionHeader sc (.prel n) = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  obtain ⟨sig, spec, rfl⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨name, ty, at'⟩ := const_param hit
  refine ⟨ty, ?_⟩
  unfold ReceivesConst
  rw [callable_path get]
  dsimp only
  rw [ite_eq_right (by decide)]
  exact ⟨sig, name, spec, at'⟩

theorem source_receives (unit : Selection.InUnit u sc) (path : q ∈ sc.d.paths) {r : DeclRef} {a : DeclView}
    {cls : DeclClass} (get : lookup sc (fnArgUse q pt s) = .ok (.target (.decl r a) cls))
    (known : functionHeader sc r = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  obtain ⟨n, g, _, source, hdr⟩ := ApplicationReports.sourceHeader unit path get
  rw [Option.some.inj (known.symm.trans hdr), header_eq] at hit
  obtain ⟨name, ty, at'⟩ := const_param hit
  exact ⟨ty, receives_decl (callable_path get) (by simp only [scopeOf, source, Option.map_some]) at'⟩

theorem target_receives (unit : Selection.InUnit u sc) (path : q ∈ sc.d.paths) {qualifier : List TyW}
    {target : FnArgTarget} {r : DeclRef} (found : fnArgTarget sc q pt s qualifier = .ok target)
    (ref : target.ordinaryRef = some r) (known : functionHeader sc r = some ks) (hit : ks[j]? = some .const) :
    ∃ ty, ReceivesConst sc .callable q j ty := by
  have get := ApplicationReports.ordinary found ref
  unfold ordinaryFnArgTarget at get
  split at get
  next id a cls look =>
    cases get
    change some id = some r at ref
    cases ref
    exact source_receives unit path look known hit
  next name dm cls look =>
    cases get
    change some (DeclRef.prel name) = some r at ref
    cases ref
    exact prelude_function_receives look known hit
  · split at get <;> cases get
    cases ref
  · cases get
  · cases get

theorem callee_receives {cx : TCtx} {c : Modules.CallW} {m : ModId} {f : FileId} {d : DeclView}
    (call : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.source m f d))
    (hit : (header (NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p m f d))[j]? = some .const) :
    ∃ ty, ReceivesConst cx.sc .callable c.callee j ty := by
  obtain ⟨r, cls, get, file⟩ := Selection.callee_source call
  rw [header_eq] at hit
  obtain ⟨n, ty, at'⟩ := const_param hit
  exact ⟨ty, receives_decl (callable_path get) (by simp only [scopeOf, file, Option.map_some]) at'⟩

end Callable

/-! ## The place of a head -/

section Places

variable {d : DeclView} {pt : Point} {s : Site} {w : TyW} {ws : List TyW}

/-- The list of a head with arguments is read where it is written, head
included. -/
def PlacedIn (d : DeclView) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∀ pre tok (items : List TyW) rest, children tok = items.length → w = pre ++ tok :: rest →
    ∀ extra tail : TyW,
      takeItems ((rest ++ extra).length + 1) items.length (rest ++ extra) = some (items, tail) →
      Slice d pt s (tok :: items.flatten) ∧ ∀ v ∈ items, SourceRecord.arguments 1 v = true

theorem replayed {tail suffix : TyW} {items : List TyW}
    (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) (len : ws.length = items.length)
    (cut : takeItems ((ws.flatten ++ suffix).length + 1) items.length
      (ws.flatten ++ suffix) = some (items, tail)) : ws = items := by
  have back := ArgumentExpansion.Prefix.replay (fuel := (ws.flatten ++ suffix).length + 1) each
    (by rw [List.length_append]; omega) suffix
  rw [len, cut] at back
  exact (congrArg Prod.fst (Option.some.inj back)).symm

theorem placed_slice (src : Slice d pt s w) (complete : SourceRecord.arguments 1 w = true) :
    PlacedIn d pt s w := by
  rintro before tok items after count rfl extra tail cut
  obtain ⟨m, ok⟩ := ArgumentExpansion.Prefix.token_tail complete
  rw [count] at ok
  obtain ⟨parts, later, take, size, _, _, each⟩ :=
    ArgumentExpansion.Prefix.split (m := m) (n := items.length) ok (Nat.lt_succ_self after.length)
  have part := Selection.partition_items take
  rw [← part, List.append_assoc] at cut
  have eq := replayed each size cut
  subst eq
  rw [← part] at src
  exact ⟨src.sub (before := before) (after := later), each⟩

theorem placed_list (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) (src : ∀ w ∈ ws, Slice d pt s w) :
    PlacedIn d pt s ws.flatten := by
  induction ws with
  | nil => intro before tok items after _ eq; simp at eq
  | cons w ws ih =>
    intro before tok items after count eq extra tail cut
    rw [List.flatten_cons] at eq
    rcases ArgumentExpansion.token_in_append eq with ⟨inside, first, rfl⟩ | ⟨start, _, last⟩
    · rw [List.append_assoc] at cut
      exact placed_slice (src w List.mem_cons_self) (each w List.mem_cons_self) before tok items inside
        count first _ _ cut
    · exact ih (List.forall_mem_cons.mp each).2 (List.forall_mem_cons.mp src).2 start tok items after
        count last _ _ cut

/-- Where the list at a head comes from: a slice of a written row, whose
head at the start of its root is that of a header type, or one of the lists
a record stores apart from its head. -/
inductive HeadPlace (d : DeclView) : Nat → Point → Site → WTok → List TyW → Prop
  | slice (head : Nat) (pt : Point) (s : Site) (tok : WTok) (items : List TyW) :
      Slice d pt s (tok :: items.flatten) → (∀ v ∈ items, SourceRecord.arguments 1 v = true) →
      (head ≠ 0 ∨ pt = none ∧ ∃ i rest, d.constRoots[i]? = some (none, tok :: rest, s) ∧
        d.isTypeRoot i = true ∧ ¬(i = 0 ∧ d.bindsTo.isSome = true) ∧
        ((none, tok :: rest, s) ∈ d.constHeader ∨ (s, tok :: rest) ∈ headerTypeRoots d)) →
      HeadPlace d head pt s tok items
  | binding (q : Modules.Path) (items : List TyW) : d.bindsTo = some (q, items) →
      HeadPlace d 0 none d.site (.name q items.length) items
  | initializer (c : Modules.CallW) : c ∈ d.initializerCalls →
      HeadPlace d 0 none c.site (.name c.callee c.bare.length) c.bare
  | construction (i : Nat) (c : Modules.CallW) : (i, c) ∈ d.writtenCalls →
      HeadPlace d 0 (some i) c.site (.name c.callee c.bare.length) c.bare
  | call (i : Nat) (c : Modules.CallW) : (i, c) ∈ d.writtenCalls →
      HeadPlace d 0 (some i) c.site (.fnArg c.callee c.targs.length) c.targs
  | entry (e : Modules.BindEntry) : e ∈ d.entries →
      HeadPlace d 0 none e.site (.fnArg e.fn e.targs.length e.qualifier.length) (e.qualifier ++ e.targs)

theorem stored_place {tok : WTok} (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true)
    (src : ∀ w ∈ ws, Slice d pt s w) (top : HeadPlace d 0 pt s tok ws) (own : children tok = ws.length)
    {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW} (count : children t = items.length)
    (eq : tok :: ws.flatten = pre ++ t :: rest)
    (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length pt s t items := by
  cases pre with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have same := replayed (suffix := []) (tail := tail) each (own.symm.trans count) (by simpa using cut)
    subst same
    exact top
  | cons x pre =>
    obtain ⟨here, full⟩ := placed_list each src pre t items rest count (List.cons.inj eq).2 [] tail
      (by simpa using cut)
    exact .slice _ _ _ _ _ here full (.inl (by simp))

theorem type_place (src : Slice d none s w) (full : SourceRecord.arguments 1 w = true)
    (root : ∃ i, d.constRoots[i]? = some (none, w, s) ∧ d.isTypeRoot i = true ∧ (i ≠ 0 ∨ d.bindsTo = none))
    (listed : (none, w, s) ∈ d.constHeader ∨ (s, w) ∈ headerTypeRoots d)
    {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW} (count : children t = items.length)
    (eq : w = pre ++ t :: rest) (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length none s t items := by
  obtain ⟨here, each⟩ := placed_slice src full pre t items rest count eq [] tail (by simpa using cut)
  refine .slice _ _ _ _ _ here each ?_
  cases pre with
  | nil =>
    obtain ⟨i, get, typeRoot, other⟩ := root
    rw [List.nil_append] at eq
    subst eq
    refine .inr ⟨rfl, i, rest, get, typeRoot, ?_, listed⟩
    rintro ⟨rfl, b⟩
    rcases other with h | h
    · exact h rfl
    · simp [h] at b
  | cons => exact .inl (by simp)

/-- Every const application with arguments has one of those places. -/
theorem head_place (shaped : SourceRecord.shape d = true) {root : Nat}
    (get : d.constRoots[root]? = some (pt, w, s)) {pre : TyW} {t : WTok} {items : List TyW} {rest tail : TyW}
    (count : children t = items.length) (some' : items ≠ []) (eq : w = pre ++ t :: rest)
    (cut : takeItems (rest.length + 1) items.length rest = some (items, tail)) :
    HeadPlace d pre.length pt s t items := by
  have mem := List.mem_of_getElem? get
  simp only [DeclView.constRoots, List.mem_append] at mem
  rcases mem with ((header | app) | generic) | suffix
  · have listed := header
    rw [ArgumentExpansion.header_eq, List.mem_append] at header
    rcases header with binding | ordinary
    · obtain ⟨⟨q, xs⟩, hx, e⟩ := List.mem_map.mp binding
      have bind : d.bindsTo = some (q, xs) := by simpa using hx
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have role : ArgumentExpansion.Actuals d none d.site xs := .binding (.inl ⟨rfl, q, bind⟩)
      exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.binding q xs bind) rfl count eq cut
    · have point : pt = none := headerTypes_point ordinary
      subst point
      obtain ⟨written, rowShape⟩ := ArgumentExpansion.header_row shaped ordinary
      have pos := ArgumentExpansion.header_at ordinary
      have src := Slice.of_type written pos
      change ArgumentExpansion.TypeRowShape w at rowShape
      rcases rowShape with full | ⟨ts, rfl, full⟩
      · exact type_place src full pos (.inl listed) count eq cut
      · cases pre with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          obtain ⟨its, take, each⟩ : ∃ its, takeItems (ts.length + 1) 1 ts = some (its, []) ∧
              ∀ v ∈ its, SourceRecord.arguments 1 v = true := by
            obtain ⟨its, after, take, _, _, done, each⟩ :=
              ArgumentExpansion.Prefix.split (m := 0) (n := 1) (by simpa using full) (Nat.lt_succ_self ts.length)
            have empty : after = [] := by simpa [SourceRecord.arguments] using done
            rw [empty] at take
            exact ⟨its, take, each⟩
          rw [← count] at cut
          change takeItems (ts.length + 1) 1 ts = _ at cut
          have pair := Option.some.inj (take.symm.trans cut)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
          have flat := Selection.partition_items take
          rw [List.append_nil] at flat
          obtain ⟨i, at', typeRoot, other⟩ := pos
          refine .slice _ _ _ _ _ (by rw [flat]; exact src) each (.inr ⟨rfl, i, ts, at', typeRoot, ?_, .inl listed⟩)
          rintro ⟨rfl, b⟩
          rcases other with h | h
          · exact h rfl
          · simp [h] at b
        | cons x pre =>
          obtain ⟨here, each⟩ := placed_slice src.contiguous full pre t items rest count (List.cons.inj eq).2
            [] tail (by simpa using cut)
          exact .slice _ _ _ _ _ here each (.inl (by simp))
  · simp only [DeclView.applicationRoots, List.mem_append] at app
    rcases app with (((init | call) | destr) | entry)
    · obtain ⟨c, hc, e⟩ := List.mem_map.mp init
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have role := ArgumentExpansion.Actuals.initializer c hc
      exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.initializer c hc) rfl count eq cut
    · obtain ⟨⟨i, c⟩, hc, inside⟩ := List.mem_flatMap.mp call
      try dsimp only at inside
      rcases List.mem_append.mp inside with explicit | construction
      · split at explicit <;> try contradiction
        have e := List.mem_singleton.mp explicit
        simp only [appRoot, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have role : ArgumentExpansion.Actuals d (some i) c.site c.targs := .call i c hc (.inr rfl)
        exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.call i c hc)
          (children_fn _ _) count eq cut
      · split at construction <;> try contradiction
        have e := List.mem_singleton.mp construction
        simp only [appRoot, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have role : ArgumentExpansion.Actuals d (some i) c.site c.bare := .call i c hc (.inl rfl)
        exact stored_place (role.complete shaped) (fun _ h => role.slice h) (.construction i c hc) rfl
          count eq cut
    · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
      have fmt := shaped
      simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
      obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).2
      try dsimp only at hr
      split at hr <;> try contradiction
      rename_i q args _ _ _ _ kind
      have e := List.mem_singleton.mp hr
      simp only [appRoot, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [kind, Bool.and_eq_true, List.isEmpty_iff] at ok
      obtain rfl := ok.2
      cases pre with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact (some' (List.length_eq_zero_iff.mp count.symm)).elim
      | cons => have absurd := (List.cons.inj eq).2; simp at absurd
    · obtain ⟨e, he, same⟩ := List.mem_map.mp entry
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      have fmt := shaped
      simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
      obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := fmt
      have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
      exact stored_place (List.all_eq_true.mp ok) (fun _ h => ArgumentExpansion.entry_slice he h)
        (.entry e he) (by simp [children]) count eq cut
  · obtain ⟨g, hg, e⟩ := List.mem_map.mp generic
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have pos := ArgumentExpansion.generic_at (d := d)
      (row := (none, g.ty, d.site)) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have written : ((none : Point), g.ty, d.site) ∈ expansionItems d := by
      apply ArgumentExpansion.type_written
      simp only [DeclView.writtenTypes, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)))))
    obtain ⟨hmem, kind⟩ := List.mem_filter.mp hg
    have fmt := shaped
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
    have full := ArgumentExpansion.argument_of_type
      (Resolution.generic_const_ok (SourceRecord.generic_ok fmt.1 hmem) (eq_of_beq kind))
    exact type_place (Slice.of_type written pos) full pos
      (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))) count eq cut
  · exfalso
    obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp suffix
    obtain ⟨atom, ha, e⟩ := List.mem_filterMap.mp hr
    have fmt := shaped
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at fmt
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := fmt
    have ok := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).1 atom ha
    cases atom <;> try contradiction
    dsimp only at e
    split at e <;> cases e
    change SourceRecord.literal _ _ = true at ok
    unfold SourceRecord.literal at ok
    have leaf : ∀ x : WTok, children x = 0 → [x] = pre ++ t :: rest → False := by
      intro x zero e
      cases pre with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj e
        exact some' (List.length_eq_zero_iff.mp (count.symm.trans zero))
      | cons => have absurd := (List.cons.inj e).2; simp at absurd
    split at ok
    · simp at eq
    · exact leaf _ rfl eq
    · exact leaf _ rfl eq
    · contradiction

end Places

/-! ## A forwarded introduction -/

section Introductions

variable {sc : NameScope} {pt : Point} {s : Site} {xs : List Argument}

theorem const_item {c : Modules.ConstW} (e : Expands sc pt s [[.const c]] xs) : ∃ a, xs = [.constant a] := by
  generalize eq : [[WTok.const c]] = ws at e
  induction e with
  | nil => cases eq
  | append _ _ _ _ _ _ _ _ tail ih _ =>
    cases eq
    cases tail
    rw [List.append_nil]
    exact ih rfl
  | const _ _ _ _ a _ => exact ⟨a, rfl⟩
  | atom _ _ _ _ _ _ _ read _ _ => cases eq; exact (shapeTy_const_ne_ok _ _ _ _ _ read).elim
  | _ => cases eq

theorem typePart_kind {a : Argument} {t : Ty} (h : typePart a = some t) : a.kind = .ty := by
  cases a <;> first | rfl | (simp [typePart] at h; done)

/-- A binder written as an argument has the kind its spelling gives it, where
no type binder names a group. -/
theorem binder_kinds {bs : List String}
    (plain : ∀ b ∈ bs, Modules.isTypeId b = true → groupTarget sc pt s ⟨.here, [b]⟩ = none)
    (e : Expands sc pt s (bs.map binderItem) xs) :
    xs.map Argument.kind = bs.map fun b => if Modules.isTypeId b then Kind.ty else .const := by
  induction bs generalizing xs with
  | nil => rw [List.map_nil] at e; cases e; rfl
  | cons b bs ih =>
    rw [List.map_cons] at e
    obtain ⟨ys, zs, first, rest, rfl⟩ := split_items e
    have tail := ih (fun b hb => plain b (List.mem_cons_of_mem _ hb)) rest
    have head : ys.map Argument.kind = [if Modules.isTypeId b then Kind.ty else .const] := by
      cases ty : Modules.isTypeId b with
      | false =>
        simp only [binderItem, ty, Bool.false_eq_true, ↓reduceIte] at first
        obtain ⟨a, rfl⟩ := const_item first
        rfl
      | true =>
        simp only [binderItem, ty, ↓reduceIte] at first
        rcases first.name_inv (plain b List.mem_cons_self ty) with
          ⟨t, a, _, _, part, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
        · exact congrArg (fun k => [k]) (typePart_kind part)
        · rfl
    rw [List.map_append, tail, head, List.map_cons, List.singleton_append]

/-- A header without groups or functions has one position for each of its
generics. -/
theorem simple_heads {gs : List Modules.Generic} (params : ∀ g ∈ gs, g.kind = "" ∨ g.kind = "const") :
    (expandParams sc gs).map kindOf = gs.map fun g => if g.kind == "const" then Kind.const else .ty := by
  have rows : ∀ row ∈ Modules.indexed gs, row.2.kind = "" ∨ row.2.kind = "const" := by
    rintro ⟨i, g⟩ row
    exact params g (List.mem_of_getElem? (indexed_iff.mp row))
  unfold expandParams paramHeads
  rw [List.map_map]
  conv => rhs; rw [← PartTypes.indexed_snd gs]
  generalize Modules.indexed gs = rs at rows ⊢
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, g⟩ := x
    have tail := ih (fun y hy => rows y (List.mem_cons_of_mem _ hy))
    have hg : g.kind = "" ∨ g.kind = "const" := rows _ List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, tail]
    rcases hg with hg | hg <;> simp [hg, kindOf]

/-- The path an introduction writes and the path of a head that names the
same interface read one declaration. -/
theorem group_resolved {g : Modules.Generic} {r : DeclRef} {dst : NameScope} {q : Modules.Path} {i : DeclView}
    (scope : groupScope sc g = some (r, dst))
    (res : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.decl r i)) :
    scopeOf sc r i = some dst ∧ dst.d = i := by
  unfold groupScope at scope
  split at scope <;> try contradiction
  split at scope <;> try contradiction
  rename_i r' i' found
  split at scope <;> try contradiction
  obtain ⟨dst', at', e⟩ := Option.map_eq_some_iff.mp scope
  cases e
  obtain ⟨n, nm, e, hit⟩ := resolvePath_found res
  obtain ⟨n', nm', e', hit'⟩ := resolvePath_found found
  rw [e] at e'
  cases e'
  cases hit.symm.trans hit'
  refine ⟨at', ?_⟩
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp at'
  rfl

/-- A group a head names is a declaration its path resolves to. -/
theorem group_source {q : Modules.Path} {r : DeclRef} {i : DeclView}
    (group : groupTarget sc pt s q = some (.iface r i)) :
    Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.decl r i) := by
  unfold groupTarget at group
  split at group
  next r' i' cls found =>
    split at group
    · cases group
    split at group
    · cases group
      have res := (PartTypes.target_source (u := groupUse q pt s) rfl found).1
      rw [resolved_path] at res
      exact res
    · cases group
  · cases group

end Introductions

/-! ## A declaration of an accepted module -/

/-- What the verdict of an accepted module gives one of its declarations. -/
structure Known (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView)
    (u : Modules.BoundUnit) : Prop where
  base : Listed pr l3 p m f d
  home : m ∈ p.unitModules
  args : ArgumentsPass pr l3 p
  report : ModuleReports pr l3 p m
  check : ArgumentExpansion.Checked u (NameScope.of pr l3 p m f d)
  callables : ∀ {pt s q qualifier items},
    ArgumentExpansion.CallableAt (NameScope.of pr l3 p m f d) pt s q qualifier items →
      ArgumentExpansion.Selected (NameScope.of pr l3 p m f d) q pt s qualifier items

section Accepted

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}
  {u : Modules.BoundUnit} {q : Modules.Path} {pt : Point} {s : Site} {j : Nat} {xs : List Argument} {c : CArg}
  {items : List TyW}

local notation "⟪sc⟫" => NameScope.of pr l3 p m f d

theorem Known.typing (K : Known pr l3 p m f d u) :
    (typeDecl ⟪sc⟫ (Inventory.ofProgram pr l3 p)).1 = [] := (ArgumentExpansion.clean K.check.ok).types

theorem Listed.shape (S : Listed pr l3 p m f d) : SourceRecord.shape d = true :=
  S.source.shape _ _ (RootFields.record_of S.listed).2

/-- A list that names an introduction gives its const binders to the const
parameters of the interface, position by position [FN-3]. -/
theorem Known.introduction_receives (K : Known pr l3 p m f d u) {row : ConstRoot} (root : row ∈ d.constRoots)
    (sub : items.flatten ⊆ row.2.1.tail) {r : DeclRef} {i : DeclView} {gi : Nat} {g : Modules.Generic}
    (res : Modules.resolvePath pr p m f .typeName q = some (.decl r i))
    (intro' : introductionOf ⟪sc⟫ r items = some (gi, g)) (read : Expands ⟪sc⟫ pt s items xs)
    (hit : xs[j]? = some (.constant c)) : ∃ ty, ReceivesConst ⟪sc⟫ .typeName q j ty := by
  have introMem : (gi, g) ∈ introductions ⟪sc⟫ r := List.mem_of_find?_eq_some intro'
  have spell : g.binders.map some = items.map itemName := by
    unfold introductionOf at intro'
    simpa using List.find?_some intro'
  have written := ForwardedTokens.ordered K.base.shape root sub spell
  obtain ⟨index, good⟩ := List.mem_filter.mp introMem
  have kind : g.kind = "interface" := eq_of_beq (Bool.and_eq_true_iff.mp good).1
  have hg : g ∈ d.header.generics := (List.of_mem_zip index).2
  obtain ⟨dst, scope⟩ := Scope.memberGroup introMem
  have origin : Scope.RecordAt ⟪sc⟫ ⟪sc⟫ := ⟨m, K.home, f, d, K.base.listed, rfl⟩
  have src := Scope.groupRecord origin hg scope
  obtain ⟨_, _, _, iface⟩ := Scope.groupDecl scope
  have own := K.check.source.member hg scope
  obtain ⟨at', eqd⟩ := group_resolved scope res
  have other : groupFaults dst dst.d = [] := by
    obtain ⟨⟨n, k⟩, _, same⟩ := Option.map_eq_some_iff.mp at'
    subst same
    exact (ArgumentExpansion.clean (ArgumentExpansion.checked (pr := pr) (l3 := l3) (p := p)
      applicationReportChecks K.args K.base.source.shape own.formed own.home own.file own.decl).ok).groups
  obtain ⟨params, len, agree⟩ := Scope.groupInputs (ArgumentExpansion.clean K.check.ok).groups hg scope
    (src.genericKinds K.base.source.shape iface) other
  have plain : ∀ b ∈ g.binders, Modules.isTypeId b = true → groupTarget ⟪sc⟫ pt s ⟨.here, [b]⟩ = none := by
    intro b hb ty
    let x : Modules.LocalName :=
      { name := b, domain := some .typeName, sort := .typeParam, pos := .header, site := d.site }
    have hx : x ∈ d.localDecls := by
      unfold DeclView.localDecls
      iterate 5 apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨g, hg, ?_⟩
      simp only [kind, beq_self_eq_true, ↓reduceIte]
      exact List.mem_map.mpr ⟨b, hb, by simp [Modules.groupBinder, ty, x]⟩
    unfold groupTarget
    split
    next r' i' cls found =>
      exfalso
      obtain ⟨res', inTarget, adm⟩ := PartTypes.target_source (u := groupUse ⟨.here, [b]⟩ pt s) rfl found
      rw [resolved_path] at res'
      have named : Modules.resolveName pr p m f .typeName b = some (.decl r' i') := by
        rw [← path_here]
        exact res'
      have cases' : cls = .interface ∨ cls = .binding := by simpa [groupUse] using adm
      refine K.base.no_local hx rfl (.inl rfl) named inTarget
        (show competes cls .genericType false = true from ?_)
        (show competes .genericType cls false = true from ?_) <;>
        rcases cases' with rfl | rfl <;> decide
    · rfl
  rw [written] at read
  have here := const_kind hit
  rw [binder_kinds plain read, List.getElem?_map] at here
  obtain ⟨b, hb, bk⟩ := Option.map_eq_some_iff.mp here
  have lower : Modules.isTypeId b = false := by
    cases ty : Modules.isTypeId b with
    | false => rfl
    | true => rw [ty] at bk; cases bk
  obtain ⟨h, hh⟩ : ∃ h, dst.d.header.generics[j]? = some h := by
    refine ⟨_, List.getElem?_eq_getElem ?_⟩
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp hb).1
  have pair : (h, b) ∈ dst.d.header.generics.zip g.binders :=
    List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, hh, hb])
  have same := List.any_eq_false.mp agree _ pair
  have cst : h.kind = "const" := by
    rcases params h (List.mem_of_getElem? hh) with k | k
    · simp [k, lower] at same
    · exact k
  have slot : ((expandParams dst dst.d.header.generics).map kindOf)[j]? = some .const := by
    rw [simple_heads params, List.getElem?_map, hh]
    simp [cst]
  obtain ⟨n, ty, get⟩ := const_param slot
  rw [eqd] at get
  exact ⟨ty, receives_decl res at' get⟩

/-! ## Heads in a written row -/

theorem slice_path {tok : WTok} {rest : TyW} (src : Slice d pt s (tok :: rest)) (mem : q ∈ tok.paths) :
    q ∈ d.paths := by
  obtain ⟨pre, tail, row⟩ := src.raw
  exact Selection.written_raw row tok (by simp) q mem

/-- FN-2, FN-3 and TYPE-5 at a type name inside a written row. -/
theorem Known.name_receives (K : Known pr l3 p m f d u) (some' : items ≠ [])
    (src : Slice d pt s (.name q items.length :: items.flatten))
    (each : ∀ v ∈ items, SourceRecord.arguments 1 v = true) {row : ConstRoot} (root : row ∈ d.constRoots)
    (sub : items.flatten ⊆ row.2.1.tail) (read : Expands ⟪sc⟫ pt s items xs)
    (hit : xs[j]? = some (.constant c)) : ∃ ty, ReceivesConst ⟪sc⟫ .typeName q j ty := by
  have clean := ArgumentExpansion.clean K.check.ok
  obtain ⟨root', pre, _, _, o, take⟩ := Slice.name (sc := ⟪sc⟫) src each
  cases group : groupTarget ⟪sc⟫ pt s q with
  | none =>
    obtain ⟨⟨found, get⟩, ok⟩ := o.ordinary clean K.check.names group take
    have get : lookup ⟪sc⟫ (typeNameUse q pt (d.sitesAt root' pre.length s).argument) = .ok found := get
    exact K.base.typeName_receives K.args K.check.source (slice_path src List.mem_cons_self) get ok
      (expansion_at read _) hit
  | some t =>
    cases t with
    | binding r b => exact (some' (List.length_eq_zero_iff.mp (o.binding clean group))).elim
    | iface r i =>
      obtain ⟨gi, g, intro'⟩ := o.introduction clean group take
      exact K.introduction_receives root sub (group_source group) intro' read hit

/-! ## The function a callable argument names -/

/-- PRE-1 gives every function it declares a signature. -/
theorem prelude_sig {n : String} (h : (n, Modules.Domain.callable) ∈ pr.prel) : ∃ sig, l3.prelSig n = some sig := by
  change (n, Modules.Domain.callable) ∈ Prelude.moduleNames at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := List.mem_map.mp h
      cases eq
    · cases List.mem_singleton.mp h
  · obtain ⟨f, mem, eq⟩ := List.mem_map.mp h
    cases eq
    cases found : Prelude.function? f.name with
    | none => exact absurd (List.find?_eq_none.mp found f mem) (by simp)
    | some g =>
      refine ⟨g.header, ?_⟩
      change (Prelude.function? f.name).map (·.header) = some g.header
      rw [found]
      rfl

theorem named_sig {sc : NameScope} {n : String} {dm : Modules.Domain} {cls : DeclClass}
    (get : lookup sc (fnArgUse q pt s) = .ok (.target (.prelude n dm) cls)) : ∃ sig, sc.l3.prelSig n = some sig := by
  obtain ⟨n', _, name⟩ := resolvePath_prelude (callable_path get)
  obtain ⟨rfl, _, _, _, listed⟩ := resolveName_prelude name
  obtain ⟨⟨a, b⟩, mem, at'⟩ := List.any_eq_true.mp listed
  obtain ⟨spelled, inDom⟩ := Bool.and_eq_true_iff.mp at'
  have e : a = n := eq_of_beq spelled
  have e' : b = .callable := domain_of_beq inDom
  subst e e'
  exact prelude_sig mem

/-- FN-2 at a written function argument. -/
theorem Known.function_receives (K : Known pr l3 p m f d u) (path : q ∈ d.paths) (some' : items ≠ [])
    (selected : ArgumentExpansion.Selected ⟪sc⟫ q pt s [] items)
    (kinds : ∀ target r ks, fnArgTarget ⟪sc⟫ q pt s [] = .ok target → target.takesArguments ⟪sc⟫ = true →
      target.ordinaryRef = some r → functionHeader ⟪sc⟫ r = some ks → xs.map Argument.kind = ks)
    (hit : xs[j]? = some (.constant c)) : ∃ ty, ReceivesConst ⟪sc⟫ .callable q j ty := by
  obtain ⟨target, found, closed⟩ := selected
  have takes : target.takesArguments ⟪sc⟫ = true := by
    cases h : target.takesArguments ⟪sc⟫ with
    | true => rfl
    | false => exact (some' (closed h)).elim
  obtain ⟨r, ref, ks, known⟩ : ∃ r, target.ordinaryRef = some r ∧ ∃ ks, functionHeader ⟪sc⟫ r = some ks := by
    cases target with
    | source r a =>
      have get := ApplicationReports.ordinary found rfl
      unfold ordinaryFnArgTarget at get
      split at get
      next look =>
        cases get
        obtain ⟨_, _, _, _, hdr⟩ := ApplicationReports.sourceHeader K.check.source path look
        exact ⟨_, rfl, _, hdr⟩
      · cases get
      · split at get <;> cases get
      · cases get
      · cases get
    | prelude n =>
      have get := ApplicationReports.ordinary found rfl
      unfold ordinaryFnArgTarget at get
      split at get
      · cases get
      next look =>
        cases get
        obtain ⟨sig, spec⟩ := named_sig look
        exact ⟨_, rfl, Option.isSome_iff_exists.mp
          (by simp only [functionHeader, spec, Option.map_some, Option.isSome_some])⟩
      · split at get <;> cases get
      · cases get
      · cases get
    | formal => cases takes
    | member => cases takes
  have here := const_kind hit
  rw [kinds target r ks found takes ref known] at here
  exact target_receives K.check.source path found ref known here

/-! ## The declaration a construction names -/

theorem lookup_local {sc : NameScope} {use : NameUse} {l : LocalDecl} (lab : (use.domain == .label) = false)
    (found : lookup sc use = .ok (.local l)) : l ∈ sc.locals ∧ l.cls ∈ use.admits := by
  cases hn : use.path.single? with
  | none =>
    simp only [lookup, hn] at found
    split at found <;> cases found
    rename_i h
    have mem : Found.local l ∈ [Found.local l] := List.mem_cons_self
    rw [← h] at mem
    obtain ⟨_, _, inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, e⟩ := List.mem_map.mp inside
    cases e
  | some name =>
    have mem : Found.local l ∈ sc.candidates use := by
      rw [PartTypes.single_nonlabel lab hn found]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hn] at mem
    obtain ⟨hc, adm⟩ := List.mem_filter.mp mem
    refine ⟨?_, by simpa [Found.cls] using adm⟩
    rcases List.mem_append.mp hc with loc | mod
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp loc
      cases he
      exact (List.mem_filter.mp hb).1
    · exfalso
      simp only [moduleCandidates] at mod
      have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
      rcases List.mem_append.mp orig with own | extra
      · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp own
        obtain ⟨_, _, e⟩ := List.mem_map.mp h
        cases e
      · split at extra
        · obtain ⟨_, _, e⟩ := List.mem_map.mp extra
          cases e
        · obtain ⟨_, _, e⟩ := List.mem_map.mp extra
          cases e
        · cases extra

theorem constructor_source {sc : NameScope} {use : NameUse} {t : Target} {cl : DeclClass}
    (dom : use.domain = .constructor) (get : lookup sc use = .ok (.target t cl)) :
    ((Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName use.path = some t ∧ cl ∈ targetClasses sc.pr sc.l3 t) ∨
      ∃ n, (n, cl) ∈ sc.l3.prelExtra ∧ cl.hasVariantOwner n = true ∧ t = .prelude n .typeName) ∧
      cl ∈ use.admits := by
  cases hs : use.path.single? with
  | none =>
    unfold lookup at get
    simp only [hs, dom, NameDomain.moduleDomains] at get
    split at get <;> cases get
    rename_i eq
    have mem : Found.target t cl ∈ [Found.target t cl] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨t', ht, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨cl', hcl, he⟩ := List.mem_map.mp hc
    cases he
    obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
    obtain rfl := List.mem_singleton.mp hm
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hcl
    exact ⟨.inl ⟨found, h1⟩, by simpa using h2⟩
  | some n =>
    have mem : Found.target t cl ∈ sc.candidates use := by
      rw [PartTypes.single_nonlabel (by rw [dom]; rfl) hs get]
      exact List.mem_cons_self
    simp only [NameScope.candidates, hs, dom] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    refine ⟨?_, by simpa [Found.cls] using adm⟩
    rcases List.mem_append.mp cand with loc | mod
    · obtain ⟨_, _, e⟩ := List.mem_map.mp loc
      cases e
    · simp only [moduleCandidates, NameDomain.moduleDomains] at mod
      have orig := (PartTypes.candidate_mem _ _ [] mod).resolve_left (by simp)
      rcases List.mem_append.mp orig with own | extra
      · obtain ⟨t', ht, h⟩ := List.mem_flatMap.mp own
        obtain ⟨cl', hcl, e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
        obtain rfl := List.mem_singleton.mp hm
        refine .inl ⟨?_, (List.mem_filter.mp hcl).1⟩
        rw [single_eq hs, path_here]
        exact found
      · obtain ⟨⟨a, k⟩, mem', e⟩ := List.mem_map.mp extra
        cases e
        obtain ⟨listed, cond⟩ := List.mem_filter.mp mem'
        exact .inr ⟨a, listed, (Bool.and_eq_true_iff.mp cond).2, rfl⟩

/-- The declarations `typeCallee` turns into a construction. -/
inductive Constructs (sc : NameScope) (q : Modules.Path) (pt : Point) (s : Site) (member : Option String) :
    DeclId → Option String → Prop
  | owner (v : String) (r : DeclRef) (a : DeclView) (cl : DeclClass) : member = some v →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.decl r a) cl) → a.kind ≠ .interface →
      Constructs sc q pt s member (DeclId.ofRef sc.p.stdRoot r) (some v)
  | fixed (v n : String) (dm : Modules.Domain) (cl : DeclClass) : member = some v →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.prelude n dm) cl) →
      Constructs sc q pt s member (.prelude n) (some v)
  | struct (r : DeclRef) (a : DeclView) (cl : DeclClass) : member = none →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.decl r a) cl) →
      Constructs sc q pt s member (DeclId.ofRef sc.p.stdRoot r) none
  | variant (r : DeclRef) (e : DeclView) (v : String) (cl : DeclClass) : member = none →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.variant r e v) cl) →
      Constructs sc q pt s member (DeclId.ofRef sc.p.stdRoot r) (some v)
  | fixedVariant (n : String) (dm : Modules.Domain) (id : DeclId) (e : Decl) : member = none →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.prelude n dm) .enumVariant) →
      Prelude.variantOwner n = some (id, e) → Constructs sc q pt s member id (some n)
  | fixedStruct (n : String) (dm : Modules.Domain) (cl : DeclClass) : member = none →
      lookup sc (typeCalleeUse q pt member s) = .ok (.target (.prelude n dm) cl) → cl ≠ .enumVariant →
      Constructs sc q pt s member (.prelude n) none

theorem constructs_of {sc : NameScope} {member : Option String} {id : DeclId} {v : Option String}
    (h : typeCallee sc pt q member s = .ok (some (.construct id v))) : Constructs sc q pt s member id v := by
  unfold typeCallee at h
  cases get : lookup sc (typeCalleeUse q pt member s) with
  | error miss => rw [get] at h; cases h
  | ok found =>
    rw [get] at h
    have h := Except.ok.inj h
    cases member with
    | some v' =>
      cases found with
      | «local» l => cases h
      | target t cl =>
        cases t with
        | decl r a =>
          dsimp only at h
          split at h
          · cases h
          · rename_i k
            cases h
            refine .owner v' r a cl rfl get ?_
            intro e
            exact k (by rw [e]; rfl)
        | prelude n dm => cases h; exact .fixed v' n dm cl rfl get
        | variant => cases h
        | module => cases h
    | none =>
      cases found with
      | «local» l => cases h
      | target t cl =>
        cases t with
        | decl r a => cases h; exact .struct r a cl rfl get
        | prelude n dm =>
          by_cases e : cl = .enumVariant
          · subst e
            dsimp only at h
            split at h
            · rename_i id' e' owner
              cases h
              exact .fixedVariant n dm _ e' rfl get owner
            · cases h
          · have eq : (some (CalleeIs.construct (.prelude n) none)) = some (.construct id v) := by
              rw [← h]
              cases cl <;> first | rfl | exact absurd rfl e
            cases eq
            exact .fixedStruct n dm cl rfl get e
        | variant r a v' =>
          cases cl <;> first | (cases h; done) | (cases h; exact .variant r a _ _ rfl get)
        | module => cases h

/-! ## The header a declared nominal has -/

theorem located_file (S : Listed pr l3 p m f d) {r : DeclRef} {a : DeclView} (loc : Resolution.Located p m f r a) :
    ∃ n g, r = .decl n a.name ∧ (g, a) ∈ moduleDecls p n := by
  obtain ⟨n, eq, place⟩ := loc
  have file : ∃ g ∈ p.recordsOf n, a ∈ (p.view g).decls := by
    rcases place with ⟨rfl, vis⟩ | ⟨reg, _, _, mem⟩
    · exact Resolution.visible_record (RootFields.record_of S.listed).1 vis
    · exact ⟨_, present S.source n reg mem, mem⟩
  obtain ⟨g, hg, mem⟩ := file
  exact ⟨n, g, eq, List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨a, mem, rfl⟩⟩⟩

theorem declared_header (args : ArgumentsPass pr l3 p) {n : ModId} {g : FileId} {a : DeclView}
    (hn : n ∈ p.unitModules) (mem : (g, a) ∈ moduleDecls p n) (kind : a.kind = .struct ∨ a.kind = .enum) :
    ∃ ks : List Kind, nominalHeader ⟪sc⟫ (DeclId.ofRef p.stdRoot (.decl n a.name)) = some ks ∧
      ∀ j : Nat, ks[j]? = some Kind.const →
        (header (NameScope.of pr l3 p n g a))[j]? = some Kind.const := by
  have inv : (g, a) ∈ Modules.inventory p n :=
    Resolution.inventory_mem mem (by rcases kind with k | k <;> rw [k] <;> decide)
  have nominal : (a.kind == .struct || a.kind == .enum) = true := by rcases kind with k | k <;> rw [k] <;> decide
  generalize which : DeclId.ofRef p.stdRoot (.decl n a.name) = id
  simp only [DeclId.ofRef] at which
  split at which <;> subst which
  · rename_i host
    obtain ⟨contains, _⟩ := Bool.and_eq_true_iff.mp host
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp contains)
    have some' : (nominalHeader ⟪sc⟫ (.host ("std::" ++ "::".intercalate (n.path ++ [a.name])))).isSome = true := by
      simp only [nominalHeader, constructionHeader, Option.isSome_map]
      exact find_of_mem (List.mem_append_left _ (List.mem_append_right _ hx)) eq
    obtain ⟨ks, known⟩ := Option.isSome_iff_exists.mp some'
    refine ⟨ks, known, fun j hit => ?_⟩
    obtain ⟨_, _, bad, _⟩ := fixed_const (by intro _ _ h; cases h) known hit
    cases bad
  · cases get : inventoryScope pr l3 p n a.name (fun k => k == .struct || k == .enum) with
    | none =>
      exfalso
      unfold inventoryScope at get
      cases find : (Modules.inventory p n).find? (fun x =>
          x.2.name == a.name && (x.2.kind == .struct || x.2.kind == .enum)) with
      | none =>
        have no := List.find?_eq_none.mp find _ inv
        refine absurd ?_ no
        show (a.name == a.name && (a.kind == .struct || a.kind == .enum)) = true
        rw [nominal, Bool.and_true]
        exact beq_self_eq_true _
      | some entry =>
        obtain ⟨g', b⟩ := entry
        simp [find] at get
    | some src =>
      obtain ⟨g', b, mem', name, nom, rfl⟩ := inventoryScope_some get
      have domain : b.kind.domain = a.kind.domain := by
        have all (k : Modules.DeclKind) : (k == .struct || k == .enum) = true → k.domain = .typeName := by
          cases k <;> decide
        rw [all b.kind nom, all a.kind nominal]
      have eq := inventoryConditionsGiveOnce pr l3 p n (args _ hn).1 _ mem' _ inv name domain
      cases eq
      refine ⟨header (NameScope.of pr l3 p n g a), ?_, fun _ h => h⟩
      show Option.map ConstructionHeader.kinds (Option.map _
        (inventoryScope pr l3 p n a.name fun k => k == .struct || k == .enum)) = _
      rw [get]
      rfl

/-- MOD-4 binds an alias to a variant of an enum without generics only. -/
theorem variant_alias (S : Listed pr l3 p m f d) {r : DeclRef} {e : DeclView} {v : String}
    (res : Modules.resolvePath pr p m f .typeName q = some (.variant r e v)) :
    e.header.generics = [] ∧ e.kind = .enum ∧ ∃ n g, r = .decl n e.name ∧ (g, e) ∈ moduleDecls p n := by
  have target : ∃ a, Modules.aliasTarget p m f a = .target (.variant r e v) := by
    unfold Modules.resolvePath at res
    split at res
    · obtain ⟨_, _, name⟩ := Option.bind_eq_some_iff.mp res
      unfold Modules.resolveName at name
      split at name
      · split at name
        · rename_i a _ t ht
          split at name <;> cases name
          exact ⟨_, ht⟩
        · cases name
      · split at name
        · cases name
        · split at name <;> cases name
    · split at res
      · split at res
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp res
          cases e
        · cases res
      · cases res
  obtain ⟨a, target⟩ := target
  unfold Modules.aliasTarget at target
  split at target
  · split at target <;> cases target
  rename_i n slot home
  split at target
  · cases target
  rename_i may
  dsimp only at target
  split at target
  · cases target
  · split at target
    · split at target
      · split at target <;> cases target
      · cases target
    · split at target <;> cases target
  · split at target
    · rename_i e' decl
      split at target
      · cases target
      rename_i kind
      split at target
      · cases target
      rename_i plain
      cases target
      simp only [Bool.or_eq_true, not_or] at kind
      have isEnum : e.kind = .enum := by
        have k := kind.1
        cases h : e.kind <;> rw [h] at k <;> first | rfl | exact absurd rfl k
      have none' : e.header.generics = [] := by
        simpa [DeclView.generic] using plain
      refine ⟨none', isEnum, ?_⟩
      obtain ⟨dom, _, ok⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some decl)
      simp only [Modules.lookupIn] at ok
      have hit := List.find?_some ok
      simp only [Bool.and_eq_true] at hit
      have name := hit.1
      have reg : p.isRegistered n = true := by
        unfold Modules.aliasHome at home
        obtain ⟨_, _, slot⟩ := Option.bind_eq_some_iff.mp home
        try dsimp only at slot
        split at slot
        · cases slot
        split at slot
        · cases slot
        obtain ⟨_, _, inner⟩ := Option.bind_eq_some_iff.mp slot
        try dsimp only at inner
        split at inner
        · rename_i registered
          cases inner
          exact registered
        · cases inner
      apply located_file S
      refine ⟨n, by rw [eq_of_beq name], ?_⟩
      have mem := List.mem_of_find?_eq_some ok
      split at mem
      · rename_i he
        have hn : n = m := eq_of_beq he
        subst hn
        exact .inl ⟨rfl, mem⟩
      · rename_i ne
        exact .inr ⟨reg, by simpa using may, fun e => ne (by rw [e]; simp), mem⟩
    · cases target

/-! ## Prelude constructors -/

theorem opaque_decls : (Prelude.opaqueNames.all fun n =>
    ((Inventory.of []).find? (.prelude n)).any (·.isOpaque)) = true := by decide +kernel

theorem extra_structs (l3 : L3Params) : (l3.prelExtra.all fun x =>
    x.2 != .structCtor || Prelude.opaqueNames.contains x.1) = true := by
  unfold L3Params.prelExtra
  decide +kernel

theorem variant_owners : (Prelude.constructors.all fun x =>
    ((Inventory.of []).find? (.prelude x.owner)).isSome &&
      Prelude.decls.all fun y => y.1 != .prelude x.owner || y.2.cparams == 0) = true := by decide +kernel

/-- A construction names a nominal whose header takes the written constants,
or one without a header, which both lookups find. -/
theorem Known.construct_receives (K : Known pr l3 p m f d u) {member : Option String} {id : DeclId}
    {v : Option String} (path : q ∈ d.paths)
    (call : typeCallee ⟪sc⟫ pt q member s = .ok (some (.construct id v)))
    (clear : ∀ n, id = .prelude n → v = none → n ∉ Prelude.opaqueNames)
    (fits : ∀ ks, nominalHeader ⟪sc⟫ id = some ks → xs.map Argument.kind = ks)
    (hit : xs[j]? = some (.constant c)) (pt' : Point) (s' : Site) :
    (∃ ty, ReceivesConst ⟪sc⟫ .typeName q j ty) ∨
      (nominalHeader ⟪sc⟫ id = none ∧ ConstHeadAgrees ⟪sc⟫ pt' s' .typeName q) := by
  have here := const_kind hit
  have unit := K.check.source
  have agree : ∀ t cl, Modules.resolvePath pr p m f .typeName q = some t → cl ∈ targetClasses pr l3 t →
      (cl = .interface ∨ cl = .nominalType) → ConstHeadAgrees ⟪sc⟫ pt' s' .typeName q :=
    fun t cl res cls hc => ⟨t, cl, res, K.base.nominal_lookup res cls hc pt'⟩
  have head : nominalHeader ⟪sc⟫ id = none ∨
      ∃ ks, nominalHeader ⟪sc⟫ id = some ks ∧ ks[j]? = some .const := by
    rcases Option.eq_none_or_eq_some (nominalHeader ⟪sc⟫ id) with none' | ⟨ks, known⟩
    · exact .inl none'
    · rw [fits ks known] at here
      exact .inr ⟨ks, known, here⟩
  cases constructs_of call with
  | owner v r a cl mem get other =>
    subst mem
    obtain ⟨res, inT, adm⟩ := PartTypes.target_source (u := typeCalleeUse q pt (some v) s) rfl get
    rw [resolved_path] at res
    have adm : cl ∈ [DeclClass.nominalType, .interface] := adm
    have cls : cl = .nominalType := by
      have all : ∀ k, DeclClass.interface ∈ kindClasses k → k = .interface := by intro k; cases k <;> decide
      rcases List.mem_cons.mp adm with h | h
      · exact h
      · have h := List.mem_singleton.mp h
        subst h
        exact (other (all _ inT)).elim
    subst cls
    have kind := nominal_kind a.kind _ inT (by decide)
    rcases head with none' | ⟨ks, known, hit'⟩
    · exact .inr ⟨none', agree _ _ res inT (.inr rfl)⟩
    · exact .inl (K.base.program_receives K.args unit
        (unit.declaration (use := typeCalleeUse q pt (some v) s) (.inr path) get) res kind known hit')
  | fixed v n dm cl mem get =>
    subst mem
    obtain ⟨res, inT, adm⟩ := PartTypes.target_source (u := typeCalleeUse q pt (some v) s) rfl get
    rw [resolved_path] at res
    have adm : cl ∈ [DeclClass.nominalType, .interface] := adm
    rcases head with none' | ⟨ks, known, hit'⟩
    · exact .inr ⟨none', agree _ _ res inT ((List.mem_cons.mp adm).symm.imp_left List.mem_singleton.mp)⟩
    · obtain ⟨n', decl, same, listed, low, high⟩ := fixed_const (by intro _ _ h; cases h) known hit'
      cases same
      exact .inl ⟨_, prelude_receives res listed low high⟩
  | struct r a cl mem get =>
    subst mem
    obtain ⟨source, adm⟩ := constructor_source (use := typeCalleeUse q pt none s) rfl get
    have adm : cl ∈ [DeclClass.structCtor, .enumVariant] := adm
    rcases source with ⟨res, inT⟩ | ⟨_, _, _, e⟩
    · have kind : a.kind = .struct := by
        have inT : cl ∈ kindClasses a.kind := inT
        revert inT adm
        cases a.kind <;> cases cl <;> decide
      have nominal : DeclClass.nominalType ∈ targetClasses pr l3 (.decl r a) := by
        show DeclClass.nominalType ∈ kindClasses a.kind
        rw [kind]
        decide
      rcases head with none' | ⟨ks, known, hit'⟩
      · exact .inr ⟨none', agree _ _ res nominal (.inr rfl)⟩
      · exact .inl (K.base.program_receives K.args unit
          (unit.declaration (use := typeCalleeUse q pt none s) (.inr path) get) res (.inl kind) known hit')
    · cases e
  | «variant» r e v cl mem get =>
    exfalso
    subst mem
    obtain ⟨source, _⟩ := constructor_source (use := typeCalleeUse q pt none s) rfl get
    rcases source with ⟨res, _⟩ | ⟨_, _, _, e⟩
    · obtain ⟨plain, kind, n, g, eq, listed⟩ := variant_alias K.base res
      subst eq
      have home : n ∈ u.modules := unit.look (use := typeCalleeUse q pt none s) (.inr path) get
      have hn : n ∈ p.unitModules := by
        have bound : Modules.boundUnit p = .ok u := unit.formed
        simpa only [Modules.Program.unitModules, bound] using home
      obtain ⟨ks, known, noConst⟩ := declared_header (pr := pr) (l3 := l3) (m := m) (f := f) (d := d)
        K.args hn listed (.inr kind)
      rcases head with none' | ⟨ks', known', hit'⟩
      · cases known.symm.trans none'
      · cases known.symm.trans known'
        have bad := noConst j hit'
        rw [header_eq] at bad
        change ((expandParams _ e.header.generics).map kindOf)[j]? = _ at bad
        rw [plain] at bad
        simp [expandParams, paramHeads, Modules.indexed] at bad
    · cases e
  | fixedVariant n dm id e mem get owner =>
    exfalso
    obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp owner
    cases eq
    have facts := List.all_eq_true.mp variant_owners x (List.mem_of_find?_eq_some found)
    obtain ⟨some', plain⟩ := Bool.and_eq_true_iff.mp facts
    rcases head with none' | ⟨ks, known, hit'⟩
    · have get : ((Inventory.of []).find? (.prelude x.owner)) = none := by
        simpa only [nominalHeader, constructionHeader, Option.map_eq_none_iff] using none'
      rw [get] at some'
      cases some'
    · obtain ⟨n', decl, same, listed, low, high⟩ := fixed_const (by intro _ _ h; cases h) known hit'
      cases same
      have flat := List.all_eq_true.mp plain _ listed
      have zero : decl.cparams = 0 := by simpa using flat
      omega
  | fixedStruct n dm cl mem get ne =>
    exfalso
    subst mem
    obtain ⟨source, adm⟩ := constructor_source (use := typeCalleeUse q pt none s) rfl get
    have adm : cl ∈ [DeclClass.structCtor, .enumVariant] := adm
    have cls : cl = .structCtor := (List.mem_cons.mp adm).resolve_right fun h => ne (List.mem_singleton.mp h)
    subst cls
    have listed : (n, DeclClass.structCtor) ∈ l3.prelExtra := by
      rcases source with ⟨_, inT⟩ | ⟨n', mem, _, e⟩
      · have inT : DeclClass.structCtor ∈ prelClasses pr l3 n := inT
        rcases List.mem_append.mp inT with left | right
        · obtain ⟨⟨_, dom⟩, _, h⟩ := List.mem_filterMap.mp left
          cases dom <;> simp at h
        · obtain ⟨⟨a, k⟩, mem, eq⟩ := List.mem_map.mp right
          change k = .structCtor at eq
          subst eq
          obtain ⟨mem, cond⟩ := List.mem_filter.mp mem
          simp only [Bool.and_eq_true] at cond
          have same : a = n := eq_of_beq cond.1.1
          exact same ▸ mem
      · cases e
        exact mem
    have named := List.all_eq_true.mp (extra_structs l3) _ listed
    exact clear n rfl rfl (List.contains_iff_mem.mp (by simpa using named))

/-! ## The callee of a written call -/

open ApplicationReports (atCall programInv reportsResolved reportOnly reportChecked afterStep mapResult)
open TypingState (Reports)
open Modules (CallW)

variable {i : Nat} {k : CallW}

private theorem pureResult (x : Option CalleeIs) :
    (Id.run ((pure x : TM (Option CalleeIs)).run {})).1 = x := rfl

private theorem emitted {st : Modules.Stage} {r : Modules.Rejection} (t : TState) :
    (st, r) ∈ ((emit st r).run t).2.staged := by
  change (st, r) ∈ t.staged ++ [(st, r)]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem reportThen {α : Type} {cx pt args} {x : α} {st : Modules.Stage} {r : Modules.Rejection} :
    Reports (do emit st r; checkOperands cx pt args; pure x) (st, r) := by
  constructor
  intro t
  exact TypingState.operands_retain (cx := cx) (pt := pt) (args := args) (s := ((emit st r).run t).2) (emitted t)

theorem reportArgs {α : Type} {cx pt ps row args} {x : α} {r : Modules.Rejection} :
    Reports (do emit .semantic r; checkArgs cx pt ps row args; pure x) (.semantic, r) := by
  constructor
  intro t
  exact TypingState.args_retain (cx := cx) (pt := pt) (ps := ps) (row := row) (args := args)
    (s := ((emit .semantic r).run t).2) (emitted t)

theorem reportFirst {α : Type} {r : Modules.Rejection} {o : Option Modules.Rejection} {x : α} :
    Reports (do
      emit .semantic r
      if let some r' := o then
        emit .semantic r'
      pure x) (.semantic, r) := by
  constructor
  intro t
  cases o with
  | none => exact emitted t
  | some r' => exact List.mem_append_left _ (emitted t)

/-- A callee whose lookup fails reports the miss. -/
theorem lost_callee {cx : TCtx} {r : Modules.Rejection}
    (h : resolveCallee cx pt k = (do emit .resolution r; pure none)) :
    Reports (callTy cx pt k) (.resolution, r) := by
  unfold callTy
  rw [h]
  simp only [bind_assoc, pure_bind]
  exact reportThen

/-- An accepted declaration has no report from any call its body writes. -/
theorem Known.no_report (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls) {bad : Staged}
    (h : ∀ b ls, Reports (callTy ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩ (some i) k) bad) : False := by
  have mem : bad ∈ (typeDecl ⟪sc⟫ (Inventory.ofProgram pr l3 p)).1 :=
    TypingState.writtenCallReport (sc := ⟪sc⟫) (inv := programInv ⟪sc⟫) hc h
  rw [K.typing] at mem
  cases mem

/-- Constructions and members come from the lookup of a type name. -/
theorem typed_callee {cx : TCtx} {x : CalleeIs}
    (call : (Id.run ((resolveCallee cx pt k).run {})).1 = some x)
    (kind : (∃ id v, x = .construct id v) ∨ ∃ r a n, x = .member r a n) :
    typeCallee cx.sc pt k.callee k.member k.site = .ok (some x) := by
  simp only [resolveCallee] at call
  split at call
  · cases get : typeCallee cx.sc pt k.callee k.member k.site with
    | error miss =>
      simp only [get] at call
      split at call <;> (change none = some x at call; cases call)
    | ok y =>
      simp only [get, pureResult] at call
      rw [call]
  · exfalso
    have other : ∀ y : CalleeIs, (∀ id v, y ≠ .construct id v) → (∀ r a n, y ≠ .member r a n) →
        some y = some x → False := by
      intro y c1 c2 e
      cases e
      rcases kind with ⟨id, v, e⟩ | ⟨r, a, n, e⟩
      · exact c1 _ _ e
      · exact c2 _ _ _ e
    repeat' split at call
    all_goals first
      | (change none = some x at call; cases call; done)
      | (simp only [pureResult] at call
         refine other _ ?_ ?_ call <;> (intros; simp))

/-- A type spelling names a construction or a member. -/
theorem typed_kind {cx : TCtx} {x : CalleeIs}
    (typed : isTypeSpelling (k.callee.comps.getLast?.getD "") = true)
    (call : (Id.run ((resolveCallee cx pt k).run {})).1 = some x) :
    (∃ id v, x = .construct id v) ∨ ∃ r a n, x = .member r a n := by
  simp only [resolveCallee, typed, Bool.or_true, ↓reduceIte] at call
  cases get : typeCallee cx.sc pt k.callee k.member k.site with
  | error miss =>
    simp only [get] at call
    split at call <;> (change none = some x at call; cases call)
  | ok y =>
    simp only [get, pureResult] at call
    subst call
    unfold typeCallee at get
    split at get
    · cases get
    have get := Except.ok.inj get
    repeat' split at get
    all_goals cases get
    all_goals first
      | exact .inl ⟨_, _, rfl⟩
      | exact .inr ⟨_, _, _, rfl⟩

theorem member_lookup {sc : NameScope} {member : Option String} {r : DeclRef} {a : DeclView} {n : String}
    (h : typeCallee sc pt q member s = .ok (some (.member r a n))) :
    ∃ cl, member = some n ∧ lookup sc (typeCalleeUse q pt member s) = .ok (.target (.decl r a) cl) := by
  unfold typeCallee at h
  cases get : lookup sc (typeCalleeUse q pt member s) with
  | error miss => rw [get] at h; cases h
  | ok found =>
    rw [get] at h
    have h := Except.ok.inj h
    cases member with
    | some v =>
      cases found with
      | «local» l => cases h
      | target t cl =>
        cases t with
        | decl r' a' =>
          dsimp only at h
          cases e : a'.kind == .interface with
          | true =>
            simp only [e, ↓reduceIte] at h
            cases h
            exact ⟨cl, rfl, rfl⟩
          | false =>
            simp only [e, Bool.false_eq_true, ↓reduceIte] at h
            cases h
        | «variant» r' a' v' => cases h
        | prelude n' dm => cases h
        | module => cases h
    | none =>
      cases found with
      | «local» l => cases h
      | target t cl =>
        cases t with
        | decl r' a' => cases h
        | «variant» r' a' v' => cases cl <;> cases h
        | prelude n' dm =>
          cases cl <;> first | (cases h; done) | (dsimp only at h; split at h <;> cases h)
        | module => cases h

theorem prelude_callee {cx : TCtx} {n : String}
    (h : (Id.run ((resolveCallee cx pt k).run {})).1 = some (.prelude n)) :
    ∃ dm cl, lookup cx.sc (fnArgUse k.callee pt k.site) = .ok (.target (.prelude n dm) cl) := by
  simp only [resolveCallee] at h
  split at h
  · cases hl : lookup cx.sc (typeCalleeUse k.callee pt k.member k.site) with
    | error miss =>
      simp only [typeCallee, hl] at h
      split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h
    | ok x =>
      simp only [typeCallee, hl, pureResult] at h
      repeat' split at h
      all_goals cases h
  · split at h
    · split at h <;> simp only [pureResult] at h <;> cases h
    · split at h <;> simp only [pureResult] at h <;> cases h
    next n' dm cl hl =>
      simp only [pureResult] at h
      cases h
      exact ⟨dm, cl, hl⟩
    · simp only [pureResult] at h; cases h
    · split at h
      · simp only [pureResult] at h; cases h
      · split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h

/-- The lookup of a construction's type name selects a callee. -/
theorem Listed.callee_some (S : Listed pr l3 p m f d) {member : Option String} {found : Found}
    (get : lookup ⟪sc⟫ (typeCalleeUse q pt member s) = .ok found) :
    ∃ x, typeCallee ⟪sc⟫ pt q member s = .ok (some x) := by
  have notLocal : ∀ l ∈ localsOf d,
      l.cls ∈ [DeclClass.nominalType, .interface, .structCtor, .enumVariant] → False := by
    intro l hl adm
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    rw [decl_cls] at adm
    revert adm
    cases x.sort <;> decide
  unfold typeCallee
  rw [get]
  cases member with
  | some v =>
    cases found with
    | «local» l =>
      obtain ⟨mem, adm⟩ := lookup_local (use := typeCalleeUse q pt (some v) s) rfl get
      have adm : l.cls ∈ [DeclClass.nominalType, .interface] := adm
      exact (notLocal l mem (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at adm ⊢
        exact adm.imp_right .inl)).elim
    | target t cl =>
      obtain ⟨_, inT, adm⟩ := PartTypes.target_source (u := typeCalleeUse q pt (some v) s) rfl get
      have adm : cl ∈ [DeclClass.nominalType, .interface] := adm
      cases t with
      | decl r a =>
        cases e : a.kind == .interface with
        | true => exact ⟨.member r a v, by simp only [e, ↓reduceIte]⟩
        | false =>
          exact ⟨.construct (DeclId.ofRef ⟪sc⟫.p.stdRoot r) (some v),
            by simp only [e, Bool.false_eq_true, ↓reduceIte]⟩
      | prelude n dm => exact ⟨.construct (.prelude n) (some v), rfl⟩
      | «variant» r a v' =>
        have e : cl = .enumVariant := List.mem_singleton.mp inT
        subst e
        simp at adm
      | module => cases inT
  | none =>
    cases found with
    | «local» l =>
      obtain ⟨mem, adm⟩ := lookup_local (use := typeCalleeUse q pt none s) rfl get
      have adm : l.cls ∈ [DeclClass.structCtor, .enumVariant] := adm
      exact (notLocal l mem (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at adm ⊢
        exact .inr (.inr adm))).elim
    | target t cl =>
      obtain ⟨source, _⟩ := constructor_source (use := typeCalleeUse q pt none s) rfl get
      cases t with
      | decl r a => exact ⟨.construct (DeclId.ofRef ⟪sc⟫.p.stdRoot r) none, rfl⟩
      | «variant» r a v' =>
        have e : cl = .enumVariant := by
          rcases source with ⟨_, c⟩ | ⟨_, _, _, e⟩
          · exact List.mem_singleton.mp c
          · cases e
        subst e
        exact ⟨.construct (DeclId.ofRef ⟪sc⟫.p.stdRoot r) (some v'), rfl⟩
      | module =>
        rcases source with ⟨_, c⟩ | ⟨_, _, _, e⟩
        · cases c
        · cases e
      | prelude n dm =>
        by_cases e : cl = .enumVariant
        · subst e
          have owned : (Prelude.variantOwner n).isSome = true := by
            rcases source with ⟨_, c⟩ | ⟨n', _, own, e⟩
            · have c : DeclClass.enumVariant ∈ prelClasses pr l3 n := c
              rcases List.mem_append.mp c with left | right
              · obtain ⟨⟨_, dom⟩, _, h⟩ := List.mem_filterMap.mp left
                cases dom <;> simp at h
              · obtain ⟨⟨a, b⟩, mem, eq⟩ := List.mem_map.mp right
                change b = .enumVariant at eq
                subst eq
                have cond := (List.mem_filter.mp mem).2
                simp only [Bool.and_eq_true] at cond
                have same : a = n := eq_of_beq cond.1.1
                have own : (Prelude.variantOwner a).isSome = true := cond.2
                exact same ▸ own
            · cases e
              exact own
          obtain ⟨⟨id, e⟩, owner⟩ := Option.isSome_iff_exists.mp owned
          exact ⟨.construct id (some n), by simp only [owner]⟩
        · refine ⟨.construct (.prelude n) none, ?_⟩
          cases cl <;> first | rfl | exact absurd rfl e

theorem Listed.fn_local (S : Listed pr l3 p m f d) {l : LocalDecl}
    (look : lookup ⟪sc⟫ (fnArgUse q pt s) = .ok (.local l)) : ∃ g ∈ d.header.generics, g.name = l.name := by
  obtain ⟨mem, adm⟩ := lookup_local (use := fnArgUse q pt s) rfl look
  have adm : l.cls ∈ [DeclClass.function, .fnParam] := adm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  have named : x.decl.name = x.name := by cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have sort : x.sort = .fnParam := by
    rw [decl_cls] at adm
    revert adm
    cases x.sort <;> decide
  obtain ⟨_, g, hg, name⟩ := fnParam_binder hx sort
  exact ⟨g, hg, name.trans named.symm⟩

theorem Listed.call_facts (S : Listed pr l3 p m f d) (hc : (i, k) ∈ d.writtenCalls) :
    (if k.bare.isEmpty && k.member.isNone then SourceRecord.pathShape k.callee
      else SourceRecord.typePath k.callee) = true ∧
    (if k.member.isSome || isTypeSpelling (k.callee.comps.getLast?.getD "")
      then SourceRecord.roleCovered f (p.view f) (groupUse k.callee none default)
      else SourceRecord.roleCovered f (p.view f) (fnArgUse k.callee none default)) = true := by
  have shape := S.shape
  have paths := S.source.paths _ _ (RootFields.record_of S.listed).2
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at paths
  obtain ⟨_, _, _, _, _, _, _, _, calls, _⟩ := shape
  obtain ⟨_, _, _, _, _, _, _, roles, _⟩ := paths
  have one := List.all_eq_true.mp calls (i, k) hc
  have two := List.all_eq_true.mp roles (i, k) hc
  dsimp only at one two
  have one := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).1).1).1
  exact ⟨by simpa only [Bool.and_eq_true] using one, two⟩

/-- The callee of every written call is found: a lookup that fails is
reported, and MOD-5 rejects a path outside the reach of the record. -/
theorem Known.callee_found (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls) :
    atCall ⟪sc⟫ i k ≠ none := by
  intro call
  have filed := (RootFields.record_of K.base.listed).1
  obtain ⟨form, role⟩ := K.base.call_facts hc
  have form : SourceRecord.pathShape k.callee = true := by
    split at form
    · exact form
    · exact (Bool.and_eq_true_iff.mp form).1
  simp only [atCall, resolveCallee, TCtx.of] at call
  split at call
  · rename_i typed
    rw [ite_eq_left typed] at role
    cases get : lookup ⟪sc⟫ (typeCalleeUse k.callee (some i) k.member k.site) with
    | error miss =>
      have tget : typeCallee ⟪sc⟫ (some i) k.callee k.member k.site = .error miss := by
        unfold typeCallee
        rw [get]
      cases rej : missRejection (typeCalleeUse k.callee (some i) k.member k.site) miss with
      | none =>
        rw [RootFields.miss_qualified rej] at get
        exact Resolution.noMiss (d := d) (dom := .typeName)
          (u := typeCalleeUse k.callee (some i) k.member k.site) K.report filed (Resolution.proper form)
          (List.all_eq_true.mp (show SourceRecord.roleCovered f (p.view f) (groupUse k.callee none default) = true
            from role) .typeName List.mem_cons_self)
          (by unfold typeCalleeUse; cases k.member <;> rfl) get
      | some r =>
        refine K.no_report hc (bad := (.resolution, r)) fun b ls => lost_callee ?_
        simp only [resolveCallee, typed, ↓reduceIte, tget, rej]
    | ok found =>
      obtain ⟨x, tget⟩ := K.base.callee_some get
      simp only [tget, pureResult] at call
      cases call
  · rename_i plain
    rw [ite_eq_right plain] at role
    have same : lookup ⟪sc⟫
        { path := k.callee, domain := .lexical, admits := [.function, .fnParam],
          role := "callee name", rule := "OP-7", point := some i, site := k.site } =
        lookup ⟪sc⟫ (fnArgUse k.callee (some i) k.site) := lookupByRoleOnly _ _ _ rfl rfl rfl rfl
    cases get : lookup ⟪sc⟫ (fnArgUse k.callee (some i) k.site) with
    | ok found =>
      rw [get] at same
      simp only [same] at call
      cases found with
      | «local» l =>
        obtain ⟨g, hg, name⟩ := K.base.fn_local get
        dsimp only at call
        split at call
        · cases call
        · rename_i none'
          exact List.find?_eq_none.mp none' g hg (by simp [name])
      | target t cl =>
        cases t with
        | decl r a =>
          obtain ⟨n, g, _, src, _⟩ :=
            ApplicationReports.sourceHeader K.check.source (Selection.written_callee hc) get
          dsimp only at call
          split at call
          · cases call
          · rename_i none'
            cases none'.symm.trans src
        | prelude n dm => cases call
        | «variant» r a v =>
          obtain ⟨_, inT, adm⟩ := lexical_source (u := fnArgUse k.callee (some i) k.site) rfl get
          have e : cl = .enumVariant := List.mem_singleton.mp inT
          subst e
          simp [fnArgUse] at adm
        | module =>
          obtain ⟨_, inT, _⟩ := lexical_source (u := fnArgUse k.callee (some i) k.site) rfl get
          cases inT
    | error miss =>
      rw [get] at same
      simp only [same] at call
      by_cases noOp : (k.callee.single?.isSome &&
          ⟪sc⟫.l3.opNames.contains (k.callee.comps.getLast?.getD "")) = true
      · change (Id.run (StateT.run (@ite (TM (Option CalleeIs))
          ((k.callee.single?.isSome && ⟪sc⟫.l3.opNames.contains (k.callee.comps.getLast?.getD "")) = true)
          (instDecidableEqBool _ _) _ _) {})).1 = none at call
        rw [ite_eq_left noOp] at call
        cases call
      · cases rej : missRejection
            { path := k.callee, domain := .lexical, admits := [.function, .fnParam],
              role := "callee name", rule := "OP-7", point := some i, site := k.site } miss with
        | none =>
          rw [RootFields.miss_qualified rej] at get
          exact Resolution.noMiss (d := d) (dom := .callable) (u := fnArgUse k.callee (some i) k.site)
            K.report filed (Resolution.proper form)
            (List.all_eq_true.mp (show SourceRecord.roleCovered f (p.view f)
              (fnArgUse k.callee none default) = true from role) .callable List.mem_cons_self) rfl get
        | some r =>
          refine K.no_report hc (bad := (.resolution, { r with payload := ["no family"] ++ r.payload }))
            fun b ls => lost_callee ?_
          simp only [resolveCallee, plain, Bool.false_eq_true, ↓reduceIte, same, noOp, rej]

/-! ## One head of each form -/

/-- TYPE-5's comparison at a construction whose nominal has a header. -/
theorem Known.fits (K : Known pr l3 p m f d u) {id : DeclId} (con : Construction ⟪sc⟫ s id xs) :
    ∀ ks, nominalHeader ⟪sc⟫ id = some ks → xs.map Argument.kind = ks := by
  intro ks known
  apply Classical.byContradiction
  intro wrong
  have bad := ApplicationReports.outer argumentEncoding K.check.source s id xs ks con known wrong
  rw [K.check.ok] at bad
  exact not_cites bad

/-- TYPE-2 rejects a construction of an opaque prelude type. -/
theorem Known.no_opaque (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls) {n : String}
    (found : atCall ⟪sc⟫ i k = some (.construct (.prelude n) none)) : n ∉ Prelude.opaqueNames := by
  intro named
  have row := List.all_eq_true.mp opaque_decls n named
  cases get : (Inventory.of []).find? (.prelude n) with
  | none => rw [get] at row; cases row
  | some decl =>
    rw [get] at row
    have op : decl.isOpaque = true := row
    have here : (programInv ⟪sc⟫).find? (.prelude n) = some decl :=
      ModuleFields.fixed_find (pr := pr) (l3 := l3) (p := p) get
    refine K.no_report hc (bad := (.semantic, condRej "TYPE-2" 1 k.site [(DeclId.prelude n).text])) fun b ls => ?_
    let cx := TCtx.mk ⟪sc⟫ (programInv ⟪sc⟫) b ls
    unfold callTy
    refine reportsResolved (cx := cx) found ?_
    refine mapResult (m := constructionTy cx (some i) k (.prelude n) none)
      (f := fun r => (r.map ([·]), true)) ?_
    simp only [constructionTy, cx, here, op, ↓reduceIte]
    exact reportFirst

theorem Known.member_app (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls) {r : DeclRef}
    {a : DeclView} {n : String} (found : atCall ⟪sc⟫ i k = some (.member r a n)) :
    ∃ mem pair dst, a.members.find? (·.name == n) = some mem ∧ memberApp ⟪sc⟫ r k (some i) = .ok pair ∧
      scopeOf ⟪sc⟫ r a = some dst ∧ Modules.resolvePath pr p m f .typeName k.callee = some (.decl r a) := by
  have call := typed_callee found (.inr ⟨r, a, n, rfl⟩)
  obtain ⟨cl, mem', get⟩ := member_lookup call
  rw [mem'] at get
  have res := (PartTypes.target_source (u := typeCalleeUse k.callee (some i) (some n) k.site) rfl get).1
  obtain ⟨dst, scope, _⟩ := Resolution.resolved_scope (pr := pr) (l3 := l3) (d := d)
    (fun n _ reg _ _ mem => present K.base.source n reg mem) (RootFields.record_of K.base.listed).1 res
  rw [resolved_path] at res
  cases hm : a.members.find? (·.name == n) with
  | none =>
    refine (K.no_report hc (bad := (.semantic, condRej "FN-5" 1 (boundCalleeSite d (some i) k)
      [k.callee.text, n])) fun b ls => ?_).elim
    unfold callTy
    refine reportsResolved (cx := ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩) found ?_
    simp only [memberCall, hm, bind_assoc, pure_bind]
    exact reportThen
  | some mem =>
    cases app : memberApp ⟪sc⟫ r k (some i) with
    | error rej =>
      refine (K.no_report hc (bad := (.semantic, rej)) fun b ls => ?_).elim
      unfold callTy
      refine reportsResolved (cx := ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩) found ?_
      simp only [memberCall, hm, app, bind_assoc, pure_bind]
      exact reportThen
    | ok pair => exact ⟨mem, pair, dst, rfl, rfl, scope, res⟩

theorem written_app {sc : NameScope} {r : DeclRef} {gi : Nat} {g : Modules.Generic} (some' : k.bare ≠ [])
    (app : memberApp sc r k pt = .ok (gi, g)) : introductionOf sc r k.bare = some (gi, g) := by
  cases e : k.bare with
  | nil => exact absurd e some'
  | cons w ws =>
    simp only [memberApp, e] at app
    split at app
    · rename_i hit
      cases app
      exact hit
    · cases app

theorem const_no_operation {name : String} {ks : List Kind} (hit : ks[j]? = some .const) :
    operationKinds name ks = false := by
  cases h : operationKinds name ks with
  | false => rfl
  | true =>
    have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 .const (List.mem_of_getElem? hit)
    exact absurd one (by decide)

theorem Known.call_receives (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls) (some' : k.targs ≠ [])
    {ys : List Argument} (list : Expands ⟪sc⟫ (some i) k.site k.bare ys)
    (read : Expands ⟪sc⟫ (some i) k.site k.targs xs) (hit : xs[j]? = some (.constant c)) :
    (∃ ty, ReceivesConst ⟪sc⟫ .callable k.callee j ty) ∨
      ∃ s id zs, Construction ⟪sc⟫ s id zs ∧ nominalHeader ⟪sc⟫ id = none := by
  have here := const_kind hit
  have unit := K.check.source
  have path := Selection.written_callee hc
  have clean : ∀ {bad}, bad ∈ argumentFaults ⟪sc⟫ → False := by
    intro bad h
    rw [K.check.ok] at h
    cases h
  have more : k.targs.isEmpty = false := Bool.eq_false_iff.mpr fun h => some' (List.isEmpty_iff.mp h)
  cases found : atCall ⟪sc⟫ i k with
  | none => exact (K.callee_found hc found).elim
  | some x =>
    cases x with
    | source m' f' d' =>
      have hdr := ApplicationReports.directSourceHeader (cx := TCtx.of ⟪sc⟫ (programInv ⟪sc⟫)) unit path found
      have generic : d'.header.generics ≠ [] := by
        intro e
        exact clean (ApplicationReports.extra_mem hc (by simp only [found, e]) some')
      have kinds : xs.map Argument.kind = header (NameScope.of pr l3 p m' f' d') := by
        apply Classical.byContradiction
        intro wrong
        obtain ⟨_, bad⟩ := ApplicationReports.source_mem argumentEncoding unit hc found read hdr wrong generic
        exact clean bad
      rw [kinds] at here
      exact .inl (callee_receives (cx := TCtx.of ⟪sc⟫ (programInv ⟪sc⟫)) found here)
    | prelude n =>
      obtain ⟨dm, cl, look⟩ := prelude_callee found
      obtain ⟨sig, spec⟩ := named_sig look
      have spec : ⟪sc⟫.l3.prelSig n = some sig := spec
      have written : Prelude.implicitHeader n = false := by
        cases h : Prelude.implicitHeader n with
        | false => rfl
        | true => exact (clean (ApplicationReports.implicit_mem hc found h some')).elim
      have ordinary : l3.exchange n = false := by
        cases h : l3.exchange n with
        | false => rfl
        | true =>
          have h := ApplicationReports.implicit_of_exchange (sc := ⟪sc⟫) h
          rw [written] at h
          cases h
      have ordinary : ⟪sc⟫.l3.exchange n = false := ordinary
      have generic : sig.generics ≠ [] := by
        intro e
        exact clean (ApplicationReports.extra_mem hc
          (by simp only [found, ordinary, spec, Bool.false_eq_true, ↓reduceIte, Option.map_some, e]) some')
      obtain ⟨ks, known⟩ : ∃ ks, functionHeader ⟪sc⟫ (.prel n) = some ks :=
        Option.isSome_iff_exists.mp (by simp only [functionHeader, spec, Option.map_some, Option.isSome_some])
      have direct : directHeader ⟪sc⟫ (.prel n) = some ks := by
        simp only [directHeader, written, Bool.false_eq_true, ↓reduceIte]
        exact known
      have kinds : xs.map Argument.kind = ks := by
        apply Classical.byContradiction
        intro wrong
        obtain ⟨_, bad⟩ := ApplicationReports.prelude_mem argumentEncoding hc found read direct wrong written
          (by rw [spec]; simpa using generic)
        exact clean bad
      rw [kinds] at here
      exact .inl (prelude_function_receives look known here)
    | op name =>
      exfalso
      obtain ⟨_, law⟩ := argumentEncoding
      obtain ⟨args, actual, kinds⟩ := law.expandedKinds read
      have actual := Scope.argumentKinds_of (congrArg Prod.fst actual)
      rw [← kinds] at here
      have no := const_no_operation (name := name) here
      refine K.no_report hc (bad := (.semantic, plainRej "OP-7" k.site
        ["node", reprStr (Payload.resolution name .writtenArg)])) fun b ls => ?_
      unfold callTy
      refine reportsResolved (cx := ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩) found ?_
      simp only [actual, Option.any_some, no, Bool.not_false, ↓reduceIte]
      exact afterStep fun _ => reportOnly
    | formal g =>
      exfalso
      refine K.no_report hc (bad := (.semantic, boundArgumentFault d (some i) k)) fun b ls => ?_
      unfold callTy
      refine reportsResolved (cx := ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩) found ?_
      simp only [more, Bool.not_false, ↓reduceIte]
      exact reportArgs
    | member r a n =>
      exfalso
      obtain ⟨mem, ⟨gi, g⟩, dst, hm, app, scope, _⟩ := K.member_app hc found
      refine K.no_report hc (bad := (.semantic, boundArgumentFault d (some i) k)) fun b ls => ?_
      unfold callTy
      refine reportsResolved (cx := ⟨⟪sc⟫, programInv ⟪sc⟫, b, ls⟩) found ?_
      simp only [memberCall, hm, app, scope, more, pure_bind, Bool.not_false, ↓reduceIte]
      exact reportArgs
    | construct id v =>
      rcases Option.eq_none_or_eq_some (nominalHeader ⟪sc⟫ id) with none' | ⟨ks, known⟩
      · exact .inr ⟨k.site, id, ys, ⟨some i, k, .inl ⟨i, rfl, hc⟩, rfl, ⟨v, found⟩, list⟩, none'⟩
      · exfalso
        obtain ⟨hdr, head, _⟩ := Option.map_eq_some_iff.mp known
        obtain ⟨decl, row⟩ := ApplicationReports.constructorRow (ApplicationReports.selectedId_construct
          (cx := TCtx.of ⟪sc⟫ (programInv ⟪sc⟫)) unit path found) head
        have row : (Inventory.ofProgram ⟪sc⟫.pr ⟪sc⟫.l3 ⟪sc⟫.p).find? id = some decl := row
        obtain ⟨_, law⟩ := argumentEncoding
        obtain ⟨args, actual, _⟩ := law.expandedKinds list
        have actual := Scope.argumentKinds_of (congrArg Prod.fst actual)
        obtain ⟨rej, fault⟩ : ∃ rej, constructionFault k id hdr (args.map XArg.kindOf) = some rej :=
          Option.isSome_iff_exists.mp (by
            simp only [constructionFault, more, Bool.not_false, Bool.true_or, ↓reduceIte, Option.isSome_some])
        refine K.no_report hc (bad := (.semantic, rej)) fun b ls => ?_
        let cx := TCtx.mk ⟪sc⟫ (programInv ⟪sc⟫) b ls
        unfold callTy
        refine reportsResolved (cx := cx) found ?_
        refine mapResult (m := constructionTy cx (some i) k id v) (f := fun r => (r.map ([·]), true)) ?_
        simp only [constructionTy, cx, programInv, row]
        cases op : decl.isOpaque with
        | true =>
          simp only [↓reduceIte, actual, head, Option.bind_eq_bind, Option.bind_some, fault]
          exact afterStep fun _ => reportOnly
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, actual, head, Option.bind_some, fault]
          exact afterStep fun _ => reportChecked

theorem Known.initializer_head (K : Known pr l3 p m f d u) (hk : k ∈ d.initializerCalls) :
    ∃ id v, typeCallee ⟪sc⟫ none k.callee k.member k.site = .ok (some (.construct id v)) ∧
      ∀ n, id = .prelude n → v = none → n ∉ Prelude.opaqueNames := by
  obtain ⟨id, v, _, _, found, _, _, _, clear⟩ := Resolution.initializer_value (c := k) K.report
    (inventoryConditionsGiveOnce pr l3 p m K.report.inventory) K.base.listed K.base.shape
    (Resolution.call_token hk)
  exact ⟨id, v, found, clear⟩

/-- The argument of a construction in a const initializer. -/
theorem Known.initializer_receives (K : Known pr l3 p m f d u) (hk : k ∈ d.initializerCalls)
    (read : Expands ⟪sc⟫ none k.site k.bare xs) (hit : xs[j]? = some (.constant c)) :
    (∃ ty, ReceivesConst ⟪sc⟫ .typeName k.callee j ty) ∨
      ((∃ s id ys, Construction ⟪sc⟫ s id ys ∧ nominalHeader ⟪sc⟫ id = none) ∧
        ConstHeadAgrees ⟪sc⟫ none k.site .typeName k.callee) := by
  obtain ⟨id, v, call⟩ := K.check.initializers k hk
  have typed := typed_callee call (.inl ⟨id, v, rfl⟩)
  obtain ⟨id', v', typed', clear⟩ := K.initializer_head hk
  have same := typed.symm.trans typed'
  cases same
  have con : Construction ⟪sc⟫ k.site id xs := ⟨none, k, .inr ⟨rfl, hk⟩, rfl, ⟨v, call⟩, read⟩
  have path : k.callee ∈ d.paths := by
    have row : (none, WTok.name k.callee k.bare.length :: k.bare.flatten, k.site) ∈ rawItems d :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k, hk, rfl⟩))
    exact Selection.written_raw row _ List.mem_cons_self _ List.mem_cons_self
  exact (K.construct_receives path typed clear (K.fits con) hit none k.site).imp_right
    fun h => ⟨⟨_, _, _, con, h.1⟩, h.2⟩

/-- The argument a written construction or member application states before
its member. -/
theorem Known.construction_receives (K : Known pr l3 p m f d u) (hc : (i, k) ∈ d.writtenCalls)
    (some' : k.bare ≠ []) {row : ConstRoot} (root : row ∈ d.constRoots)
    (sub : k.bare.flatten ⊆ row.2.1.tail)
    (read : Expands ⟪sc⟫ (some i) k.site k.bare xs) (hit : xs[j]? = some (.constant c)) :
    (∃ ty, ReceivesConst ⟪sc⟫ .typeName k.callee j ty) ∨
      ((∃ s id ys, Construction ⟪sc⟫ s id ys ∧ nominalHeader ⟪sc⟫ id = none) ∧
        ConstHeadAgrees ⟪sc⟫ (some i) k.site .typeName k.callee) := by
  have spelled : isTypeSpelling (k.callee.comps.getLast?.getD "") = true := by
    have form := (K.base.call_facts hc).1
    have full : k.bare.isEmpty = false := Bool.eq_false_iff.mpr fun h => some' (List.isEmpty_iff.mp h)
    simp only [full, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at form
    exact (Bool.and_eq_true_iff.mp form).2
  cases found : atCall ⟪sc⟫ i k with
  | none => exact (K.callee_found hc found).elim
  | some x =>
    rcases typed_kind (cx := TCtx.of ⟪sc⟫ (programInv ⟪sc⟫)) spelled found with ⟨id, v, rfl⟩ | ⟨r, a, n, rfl⟩
    · have con : Construction ⟪sc⟫ k.site id xs :=
        ⟨some i, k, .inl ⟨i, rfl, hc⟩, rfl, ⟨v, found⟩, read⟩
      have clear : ∀ n, id = .prelude n → v = none → n ∉ Prelude.opaqueNames := by
        rintro n rfl rfl
        exact K.no_opaque hc found
      have typed := typed_callee (cx := TCtx.of ⟪sc⟫ (programInv ⟪sc⟫)) found (.inl ⟨id, v, rfl⟩)
      exact (K.construct_receives (Selection.written_callee hc) typed clear (K.fits con) hit (some i) k.site).imp_right
          fun h => ⟨⟨_, _, _, con, h.1⟩, h.2⟩
    · obtain ⟨_, ⟨gi, g⟩, _, _, app, _, res⟩ := K.member_app hc found
      exact .inl (K.introduction_receives root sub res (written_app some' app) read hit)

/-- Each const argument of an accepted declaration has a parameter of its
head that receives it, unless the declaration constructs a nominal without a
header. In that case the two lookups of a type name still agree. -/
theorem Known.receives (K : Known pr l3 p m f d u) (witness : ExpansionWitnesses ⟪sc⟫) {root head : Nat}
    {dom : Modules.Domain} (app : ConstApplication ⟪sc⟫ root head pt s dom q items)
    (read : Expands ⟪sc⟫ pt s items xs) (hit : xs[j]? = some (.constant c)) :
    (∃ ty, ReceivesConst ⟪sc⟫ dom q j ty) ∨
      ((∃ s id ys, Construction ⟪sc⟫ s id ys ∧ nominalHeader ⟪sc⟫ id = none) ∧
        (dom = .callable ∨ ConstHeadAgrees ⟪sc⟫ pt s dom q)) := by
  obtain ⟨w, pre, rest, tail, get, _, cut, form⟩ := app
  have some' : items ≠ [] := by
    rintro rfl
    cases read
    simp at hit
  have rowmem : (pt, w, s) ∈ d.constRoots := List.mem_of_getElem? get
  have sub : items.flatten ⊆ w.tail := by
    intro t ht
    have h : t ∈ rest := by
      rw [← Selection.partition_items cut]
      exact List.mem_append_left _ ht
    rcases form with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> cases pre <;> simp [h]
  rcases form with ⟨rfl, eq⟩ | ⟨rfl, eq, _⟩
  · have place := head_place K.base.shape get (children_fn q items.length) some' eq cut
    generalize ht : WTok.fnArg q items.length = t at place
    generalize pre.length = at' at place
    cases place with
    | slice _ _ _ _ _ src each _ =>
      subst ht
      have path := slice_path src (List.mem_cons_self : q ∈ WTok.paths (.fnArg q items.length))
      obtain ⟨site, qs, raw⟩ := Slice.function (sc := ⟪sc⟫) (qualifier := []) src each
      refine .inl (K.function_receives path some' (K.callables (.raw raw)) ?_ hit)
      intro target r ks found takes ref known
      have check := K.check.reports.raw pt site qs q [] items raw
      rw [K.check.ok, found] at check
      apply Classical.byContradiction
      intro wrong
      obtain ⟨_, bad⟩ := check.2 takes ⟨r, xs, ks, ref, expansion_at read _, known, wrong⟩
      cases bad
    | binding => cases ht
    | initializer => cases ht
    | construction => cases ht
    | call i k hc =>
      injection ht with hq
      subst hq
      obtain ⟨_, ys, list⟩ := witness.call i k hc
      exact (K.call_receives hc some' list read hit).imp_right fun h => ⟨h, .inl rfl⟩
    | entry e he =>
      injection ht with hq _ none'
      subst hq
      have empty : e.qualifier = [] := List.length_eq_zero_iff.mp none'.symm
      rw [empty, List.nil_append] at some' read
      have path : e.fn ∈ d.paths :=
        Selection.written_stream he _ List.mem_cons_self _ List.mem_cons_self
      have selected := K.callables (.entry e he)
      rw [empty] at selected
      refine .inl (K.function_receives path some' selected ?_ hit)
      intro target r ks found takes ref known
      have check := K.check.reports.entries.1 e he
      rw [K.check.ok, empty, found] at check
      apply Classical.byContradiction
      intro wrong
      exact not_cites (check.2 takes r xs ks ref read known wrong)
  · have place := head_place K.base.shape get (show children (.name q items.length) = items.length from rfl)
      some' eq cut
    generalize ht : WTok.name q items.length = t at place
    generalize pre.length = at' at place
    cases place with
    | slice _ _ _ _ _ src each _ =>
      subst ht
      exact .inl (K.name_receives some' src each rowmem sub read hit)
    | binding q' _ binds =>
      injection ht with hq
      subst hq
      obtain ⟨dst, target⟩ := K.check.names.1 q items binds
      have result : BindingResult ⟪sc⟫ q items dst xs := ⟨target, expansion_at read _⟩
      exact .inl (binding_receives (sc := ⟪sc⟫) rfl result (K.check.bindingKinds binds result) hit)
    | initializer k hk =>
      injection ht with hq
      subst hq
      exact (K.initializer_receives hk read hit).imp_right fun h => ⟨h.1, .inr h.2⟩
    | construction i k hc =>
      injection ht with hq
      subst hq
      exact (K.construction_receives hc some' rowmem sub read hit).imp_right fun h => ⟨h.1, .inr h.2⟩
    | call => cases ht
    | entry => cases ht

end Accepted

/-- The verdict of an accepted module, at one of its declarations. -/
theorem known_of {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program} {u : Modules.BoundUnit}
    (pass : ModulesPass pr l3 sel p u) {m : ModId} (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ moduleDecls p m) : ∃ v, Known pr l3 p m f d v := by
  have args := argumentsPass_of_sources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce) pass
  have report := (moduleReportSources pr l3 sel p u pass m hm).2
  obtain ⟨v, check, _, members⟩ := ArgumentExpansion.supplied bindingCycleChecks applicationReportChecks
    argumentEncoding pr l3 p m hm report.inventory f d hd args pass.source.shape
  exact ⟨v, ⟨hd, pass.source, report.inventory, report.aliases⟩, hm, args, report, check,
    fun place => check.selected applicationReportChecks args pass.source.shape members place⟩

theorem application_domain {sc : NameScope} {root head : Nat} {pt : Point} {s : Site} {dom : Modules.Domain}
    {q : Modules.Path} {items : List TyW} (app : ConstApplication sc root head pt s dom q items) :
    dom = .callable ∨ dom = .typeName := by
  obtain ⟨_, _, _, _, _, _, _, form⟩ := app
  exact form.imp And.left And.left

end Kernel.L3.ConstReceivers

namespace Kernel
namespace L3

open ConstReceivers

/-- The two lookups of a head agree at each const argument, except at a
callable head in a declaration that constructs a nominal without a header.
Neither the kinds TYPE-5 compares nor the source of the slot takes part. -/
theorem constApplicationHeads : AtConstApplications fun sc slot pt s dom q items =>
    ∀ xs, Expands sc pt s items xs → ConstPosition slot xs →
      ConstHeadAgrees sc pt s dom q ∨
        (dom = .callable ∧ ∃ s id ys, Construction sc s id ys ∧ nominalHeader sc id = none) := by
  intro pr l3 sel p u pass m hm f d hd _sc slot a _ _ pt s dom q items app xs read ⟨c, hit⟩
  obtain ⟨v, K⟩ := known_of pass hm hd
  rcases K.receives (pass.expansionWitnesses argumentExpansionExists hm hd) app read hit with
    ⟨ty, recv⟩ | ⟨bare, rfl | agrees⟩
  · exact .inl (K.base.agrees (application_domain app) recv pt s)
  · exact .inr ⟨rfl, bare⟩
  · exact .inl agrees

/-- The two lookups agree at the head of every written const argument,
collected or not. -/
theorem writtenConstHeads : AtConstApplications fun sc slot pt s dom q _ =>
    ∀ ty, WrittenConst sc slot ty → ConstHeadAgrees sc pt s dom q := by
  intro pr l3 sel p u pass m hm f d hd _sc slot a _ _ pt s dom q items app ty written
  obtain ⟨v, K⟩ := known_of pass hm hd
  obtain ⟨_, pt', s', dom', q', items', other, _, _, recv⟩ := written
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := application_unique app other
  exact K.base.agrees (application_domain app) recv pt s

end L3

open L3 L3.ConstReceivers

/-- Every const argument of an accepted module has the parameter that
receives it, where each construction names a nominal with a header. -/
theorem constApplicationReceivers_of (constructions : ConstructionHeaders) : ConstApplicationReceivers := by
  intro pr l3 sel p u pass m hm f d hd _sc slot a _ _ pt s dom q items app xs read ⟨c, hit⟩
  obtain ⟨v, K⟩ := known_of pass hm hd
  have named := constructions pr l3 p m hm K.report.inventory f d hd K.args
  have found := K.receives (pass.expansionWitnesses argumentExpansionExists hm hd) app read hit
  obtain ⟨ty, recv⟩ := found.resolve_right
    (by
      rintro ⟨⟨s, id, ys, con, none'⟩, _⟩
      have some' := named s id ys con
      rw [none'] at some'
      cases some')
  exact ⟨K.base.agrees (application_domain app) recv pt s, fun _ => ⟨ty, recv⟩⟩

/-- Every fact about a const application of an accepted module, where each
construction names a nominal with a header. -/
theorem constApplicationSources_of_headers (constructions : ConstructionHeaders) : ConstApplicationSources :=
  constApplicationSources_of_parts constApplicationExpansions constApplicationPositions
    (constApplicationReceivers_of constructions)

example (constructions : ConstructionHeaders) (verdicts : ModuleVerdictSources)
    (written : WrittenConstsEvaluate) : EntryConstChecks :=
  entryConstChecks_of (constApplicationSources_of_headers constructions) verdicts inventoryConditionsGiveOnce written

end Kernel
