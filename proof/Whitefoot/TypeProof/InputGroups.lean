import Whitefoot.TypeProof.InputFields
import Whitefoot.TypeProof.ModuleResolution

/-! # Group introductions in the restricted input (#1560)

A group introduction reads its interface through `resolvePath`, not a
lookup. Its use is covered, and a path that resolves to an interface is
the one candidate of the binding-interface lookup, so the two scopes'
introductions resolve to the same interface declaration, which is
retained and read in its own record in each program. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site Param Generic)
open ModuleTables (Known)
open InputInventory (known_u64)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

theorem kind_eq {a b : Modules.DeclKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem path_resolved {sc : NameScope} {q : Modules.Path} :
    Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = PartTypes.resolved sc q := by
  unfold PartTypes.resolved
  cases hs : q.single? with
  | none => rfl
  | some n =>
    obtain ⟨root, comps⟩ := q
    simp only [Modules.Path.single?] at hs
    split at hs
    · cases hs
      rfl
    · cases hs

/-- A group whose path resolves to no interface introduces nothing. -/
theorem group_none {sc : NameScope} {g : Generic} {q : Modules.Path} (hq : g.group = some q)
    (h : ∀ r d, PartTypes.resolved sc q = some (.decl r d) → d.kind ≠ .interface) :
    groupScope sc g = none := by
  unfold groupScope
  rw [hq]
  dsimp only
  rw [path_resolved]
  cases hr : PartTypes.resolved sc q with
  | none => rfl
  | some t =>
    cases t with
    | decl r d =>
      dsimp only
      split
      · rename_i hk
        exact absurd (kind_eq hk) (h r d hr)
      · rfl
    | _ => rfl

theorem group_some {sc : NameScope} {g : Generic} {q : Modules.Path} (hq : g.group = some q)
    {r : DeclRef} {d : DeclView} (hr : PartTypes.resolved sc q = some (.decl r d))
    (kind : d.kind = .interface) : groupScope sc g = (scopeOf sc r d).map (r, ·) := by
  unfold groupScope
  rw [hq]
  dsimp only
  rw [path_resolved, hr]
  dsimp only
  rw [kind]
  all_goals rfl

variable {u0 : Modules.BoundUnit}

/-- A group of a retained declaration's header is covered. -/
theorem group_covered' (C : Checked pr l3 p u0) {f : FileId} {d : DeclView}
    (hd : d ∈ (p.view f).decls) {g : Generic} (hg : g ∈ d.header.generics) {q : Modules.Path}
    (hq : g.group = some q) (s : Site) :
    SourceRecord.roleCovered f (p.view f) (bindUse q s) = true := by
  have all := C.source.paths f d hd
  simp only [SourceRecord.paths, Bool.and_eq_true, and_assoc] at all
  have gen0 := List.all_eq_true.mp all.2.2.2.1 g hg
  have gen := Bool.and_eq_true_iff.mp gen0
  have cov := gen.1
  rw [hq] at cov
  exact cov

/-- The two scopes' introductions of one group: none in both, or the same
interface, retained and read in its record in each program. -/
theorem group_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) {g : Generic} (hg : g ∈ d.header.generics) :
    (groupScope (NameScope.of pr l3 (read p m).program n f d) g = none ∧
      groupScope (NameScope.of pr l3 p n f d) g = none) ∨
    ∃ r k g' d', retained p m k g' d' ∧
      groupScope (NameScope.of pr l3 (read p m).program n f d) g =
        some (r, NameScope.of pr l3 (read p m).program k g' d') ∧
      groupScope (NameScope.of pr l3 p n f d) g = some (r, NameScope.of pr l3 p k g' d') := by
  have hd := (decls_file (retained_decls h)).2
  cases hq : g.group with
  | none =>
    left
    constructor <;> (unfold groupScope; simp [hq])
  | some q =>
    have cov := group_covered' C hd hg hq default
    have same := (L.names n f d h).2.2.2.2 _ cov
    by_cases hb : ∃ r d', PartTypes.resolved (NameScope.of pr l3 p n f d) q = some (.decl r d') ∧
        d'.kind = .interface
    · obtain ⟨r, d', hr, kind⟩ := hb
      have lb := (Resolution.interface_lookups (s := default) hr kind rfl).2
      have la := same.trans lb
      have ra := (PartTypes.target_source rfl la).1
      cases r with
      | prel =>
        left
        rw [group_some hq ra kind, group_some hq hr kind]
        exact ⟨rfl, rfl⟩
      | decl k name =>
        right
        obtain ⟨named, _, place⟩ := found_retained C L h cov lb rfl
        obtain ⟨g', src, hret⟩ := source_retained named place
        have srcq := (L.names k g' d' hret).2.2.1
        rw [named, src] at srcq
        refine ⟨.decl k name, k, g', d', hret, ?_, ?_⟩
        · rw [group_some hq ra kind]
          simp only [scopeOf, NameScope.of]
          rw [srcq]
          rfl
        · rw [group_some hq hr kind]
          simp only [scopeOf, NameScope.of]
          rw [src]
          rfl
    · left
      refine ⟨group_none hq fun r d' ra kind => hb ?_, group_none hq fun r d' hr kind => hb ⟨r, d', hr, kind⟩⟩
      have la := (Resolution.interface_lookups (s := default) ra kind rfl).2
      have lb := same.symm.trans la
      exact ⟨r, d', (PartTypes.target_source rfl lb).1, kind⟩

/-! ## The expanded generic list -/

theorem params_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    expandParams (NameScope.of pr l3 (read p m).program n f d) d.header.generics =
      expandParams (NameScope.of pr l3 p n f d) d.header.generics := by
  unfold expandParams paramHeads
  rw [List.map_flatMap, List.map_flatMap]
  refine InputInventory.flatMap_congr' fun x hx => ?_
  obtain ⟨k, g⟩ := x
  have hg : g ∈ d.header.generics := (List.of_mem_zip hx).2
  dsimp only
  split
  · rcases group_agree C L h hg with ⟨ha, hb⟩ | ⟨r, k', g', d', hret, ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]
      dsimp only
      have e1 : (NameScope.of pr l3 (read p m).program k' g' d').d = d' := rfl
      have e2 : (NameScope.of pr l3 p k' g' d').d = d' := rfl
      rw [e1, e2]
      simp only [List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      obtain ⟨j, bnd⟩ := x
      dsimp only [Function.comp]
      cases hj : d'.header.generics[j]? with
      | none => rfl
      | some hh =>
        dsimp only
        by_cases ty : Modules.isTypeId bnd = true
        · simp only [ty, ↓reduceIte]
        · by_cases hk : (hh.kind == "const") = true
          · simp only [ty, hk, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (XParam.c bnd) (bang_eq ((E.scopes k' g' d' hret).2.2.1 none hh.ty d'.site
              (InputTyping.constGenericMem (List.mem_of_getElem? hj) hk)))
          · simp only [ty, hk, Bool.false_eq_true, ↓reduceIte]
  · split
    · rename_i hk
      exact congrArg (fun t => [XParam.c g.name t])
        (bang_eq ((E.scopes n f d h).2.2.1 none g.ty d.site (InputTyping.constGenericMem hg hk)))
    · rfl

theorem intros_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) (r : DeclRef) :
    introductions (NameScope.of pr l3 (read p m).program n f d) r =
      introductions (NameScope.of pr l3 p n f d) r := by
  unfold introductions
  change (Modules.indexed d.header.generics).filter _ = (Modules.indexed d.header.generics).filter _
  refine List.filter_congr fun x hx => ?_
  obtain ⟨k, g⟩ := x
  have hg : g ∈ d.header.generics := (List.of_mem_zip hx).2
  dsimp only
  rcases group_agree C L h hg with ⟨ha, hb⟩ | ⟨r', k', g', d', hret, ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb]
    all_goals rfl

theorem findSome_mem {α β : Type} {f : α → Option β} {l : List α} {y : β}
    (h : l.findSome? f = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    split at h
    · rename_i b hb
      cases h
      exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨z, hz, e⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- Every const parameter of the expanded list has a known type. -/
theorem params_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) :
    ∀ x ∈ expandParams (NameScope.of pr l3 p n f d) d.header.generics, ∀ nm t, x = .c nm t →
      Known (key p m) t := by
  intro x hx nm t hc
  subst hc
  unfold expandParams at hx
  obtain ⟨head, mem, e⟩ := List.mem_map.mp hx
  unfold paramHeads at mem
  obtain ⟨⟨k, g⟩, hkg, mem⟩ := List.mem_flatMap.mp mem
  have hg : g ∈ d.header.generics := (List.of_mem_zip hkg).2
  dsimp only at mem
  split at mem
  · rcases group_agree C L h hg with ⟨_, hb⟩ | ⟨r, k', g', d', hret, _, hb⟩
    · rw [hb] at mem
      obtain ⟨b0, _, eq⟩ := List.mem_map.mp mem
      split at eq <;> subst eq <;> cases e
      exact known_u64
    · rw [hb] at mem
      rcases List.mem_append.mp mem with binder | member
      · obtain ⟨⟨j, b0⟩, _, eq⟩ := List.mem_map.mp binder
        dsimp only at eq
        cases hj : (NameScope.of pr l3 p k' g' d').d.header.generics[j]? with
        | none =>
          simp only [hj] at eq
          split at eq <;> subst eq <;> cases e
          exact known_u64
        | some hh =>
          simp only [hj] at eq
          split at eq
          · subst eq
            cases e
          · split at eq <;> subst eq <;> cases e
            · exact bang_written C L hret
                (InputTyping.constGenericMem (List.mem_of_getElem? hj) (by assumption))
            · exact known_u64
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp member
        subst eq
        cases e
  · split at mem
    · rename_i hk
      obtain rfl := List.mem_singleton.mp mem
      cases e
      exact bang_written C L h (InputTyping.constGenericMem hg hk)
    · split at mem <;> (obtain rfl := List.mem_singleton.mp mem; cases e)

theorem const_param_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) (name : String) :
    Known (key p m) ((constParamTy (NameScope.of pr l3 p n f d) name).getD Ty.u64) := by
  generalize hs : constParamTy (NameScope.of pr l3 p n f d) name = o
  cases o with
  | none => exact known_u64
  | some t =>
    unfold constParamTy at hs
    obtain ⟨x, hx, e⟩ := findSome_mem hs
    cases x with
    | c nm t' =>
      dsimp only at e
      split at e
      · cases e
        exact params_known C L h _ hx nm _ rfl
      · cases e
    | _ => cases e

/-- An empty written type elaborates to nothing. -/
theorem elab_nil (sc : NameScope) (pt : Point) (s : Site) : elabTy sc pt s [] = .error none := by
  first
    | rfl
    | simp [elabTy, shapeArgs, shapeItems]

end Kernel.L3.ModuleInput
