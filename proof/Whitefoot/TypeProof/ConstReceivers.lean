import Whitefoot.TypeProof.BoundaryNames
import Whitefoot.TypeProof.ConstExpansions
import Whitefoot.TypeProof.ConstPositions
import Whitefoot.TypeProof.InitializerValues
import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.ScopeTypes

/-! # The parameter that receives a const argument (#1385)

`constApplicationReceivers_of` proves that every const argument in an
accepted module is read by the const parameter its position selects, and that
module resolution and TYPE-6 lookup select the same declaration at its head.

The two halves have different inputs. A head with a const parameter at the
argument's position is a function, a nominal type or an interface. MOD-4 and
TYPE-6's inventory conditions leave no local declaration and no second target
of its spelling (`Listed.agrees`), whatever wrote the argument. The const
parameter itself comes from FN-2, FN-3, FN-5 and TYPE-5, which compare the
kinds of the whole expanded list with the header of its head. `heads_or_unknown`
reads these reports for each form of head. Where a construction names a
declaration with no header they compare nothing, so that theorem leaves it as
a second alternative, which `ConstructionHeaders` excludes. -/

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

theorem fnParam_domain {d : DeclView} {x : Modules.LocalName} (mem : x ∈ d.localDecls)
    (sort : x.sort = .fnParam) : x.domain = some .callable := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  change k = .fnParam at sort
  subst k
  change dom = some .callable
  simp only [DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp gens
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
          exact h.2.1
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
  refine S.no_local hx (fnParam_domain hx sort) (.inr sort) res cls ?_ ?_ <;> rw [sort] <;> decide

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

end Kernel.L3.ConstReceivers
