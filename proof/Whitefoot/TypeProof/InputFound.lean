import Whitefoot.TypeProof.InputReads
import Whitefoot.TypeProof.ModuleLookups
import Whitefoot.TypeProof.Names

/-! # What a covered lookup of a retained declaration finds (#1560)

A lookup's target is what a resolution of its path gives in the record of
its scope: a declaration that record sees in its own module, or one another
registered module's interface record declares. With `Lookups.reached`, and
for a variant the same placement of its enum's module shown here, a found
declaration is the target module's or a retained interface declaration,
and a found type name's identity is in `key`. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Domain)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Resolution -/

/-- A declaration record `f` of module `n` sees as module `k`'s: a
declaration of its own module the record sees, or one the interface record
of another registered module declares. -/
def Seen (p : Modules.Program) (n : ModId) (f : FileId) (k : ModId) (d : DeclView) : Prop :=
  (k = n ∧ d ∈ Modules.visibleDecls p n f) ∨
    (k ≠ n ∧ p.isRegistered k = true ∧ d ∈ (p.view k.interfaceFile).decls)

theorem domain_eq {a b : Domain} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem single_contains {x y : Domain} (h : [x].contains y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem seen_lookupIn {n : ModId} {f : FileId} {k : ModId} {name : String} {dom : Domain}
    {d : DeclView} (reg : k ≠ n → p.isRegistered k = true)
    (h : Modules.lookupIn p n f k name dom = some d) :
    Seen p n f k d ∧ d.name = name ∧ d.kind.domain = dom := by
  simp only [Modules.lookupIn] at h
  have test := List.find?_some h
  simp only [Bool.and_eq_true] at test
  have mem := List.mem_of_find?_eq_some h
  refine ⟨?_, eq_of_beq test.1, domain_eq test.2⟩
  split at mem
  · rename_i he
    exact .inl ⟨eq_of_beq he, mem⟩
  · rename_i ne
    have e : k ≠ n := fun e => ne (by rw [e]; simp)
    exact .inr ⟨e, reg e, mem⟩

theorem aliasDecl_lookupIn {n : ModId} {f : FileId} {k : ModId} {name : String}
    {doms : List Domain} {d : DeclView} (h : Modules.aliasDecl p n f k name doms = some d) :
    ∃ dom ∈ doms, Modules.lookupIn p n f k name dom = some d := by
  simp only [Modules.aliasDecl] at h
  exact List.mem_filterMap.mp (List.mem_of_find?_eq_some h)

theorem home_registered {n k : ModId} {a : Modules.AliasView} {s : Modules.AliasSlot}
    (home : Modules.aliasHome p n a = some (k, s)) : p.isRegistered k = true := by
  unfold Modules.aliasHome at home
  obtain ⟨_, _, slot⟩ := Option.bind_eq_some_iff.mp home
  try dsimp only at slot
  split at slot
  · rename_i whole
    cases slot
    exact (Bool.and_eq_true_iff.mp whole).2
  split at slot
  · rename_i registered
    cases slot
    exact registered
  obtain ⟨_, _, variant⟩ := Option.bind_eq_some_iff.mp slot
  try dsimp only at variant
  split at variant
  · rename_i registered
    cases variant
    exact registered
  · cases variant

theorem alias_decl {n : ModId} {f : FileId} {a : Modules.AliasView} {k : ModId} {name : String}
    {d : DeclView} (h : Modules.aliasTarget p n f a = .target (.decl (.decl k name) d)) :
    p.isRegistered k = true ∧ ∃ dom, Modules.lookupIn p n f k name dom = some d := by
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals refine ⟨home_registered (by assumption), ?_⟩
  all_goals obtain ⟨dom, _, hit⟩ := aliasDecl_lookupIn (by assumption)
  all_goals exact ⟨dom, hit⟩

theorem alias_variant {n : ModId} {f : FileId} {a : Modules.AliasView} {k : ModId} {name v : String}
    {d : DeclView} (h : Modules.aliasTarget p n f a = .target (.variant (.decl k name) d v)) :
    p.isRegistered k = true ∧ Modules.lookupIn p n f k name .typeName = some d := by
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals refine ⟨home_registered (by assumption), ?_⟩
  all_goals obtain ⟨dom, hdom, hit⟩ := aliasDecl_lookupIn (by assumption)
  all_goals simp only [List.mem_singleton] at hdom
  all_goals subst hdom
  all_goals exact hit

/-- The facts a resolution gives of a found declaration or variant. -/
def Located (p : Modules.Program) (n : ModId) (f : FileId) (md : Domain) (t : Modules.Target) : Prop :=
  ∀ k name d, (t = .decl (.decl k name) d ∨ ∃ v, t = .variant (.decl k name) d v) →
    Seen p n f k d ∧ d.name = name ∧ (d.kind.domain = md ∨ d.kind.domain = .typeName)

theorem name_located {n : ModId} {f : FileId} {md : Domain} {s : String} {t : Modules.Target}
    (h : Modules.resolveName pr p n f md s = some t) : Located p n f md t := by
  intro k name d ht
  rcases ht with rfl | ⟨v, rfl⟩
  · unfold Modules.resolveName at h
    split at h
    · split at h
      · rename_i t0 ht0
        split at h
        · rename_i hc
          cases h
          obtain ⟨reg, dom, hit⟩ := alias_decl ht0
          obtain ⟨seen, named, _⟩ := seen_lookupIn (fun _ => reg) hit
          exact ⟨seen, named, .inl (single_contains hc)⟩
        · cases h
      · cases h
    · split at h
      · rename_i d0 hd0
        cases h
        have test := List.find?_some hd0
        simp only [Bool.and_eq_true] at test
        exact ⟨.inl ⟨rfl, List.mem_of_find?_eq_some hd0⟩, eq_of_beq test.1, .inl (domain_eq test.2)⟩
      · split at h <;> cases h
  · unfold Modules.resolveName at h
    split at h
    · split at h
      · rename_i t0 ht0
        split at h
        · cases h
          obtain ⟨reg, hit⟩ := alias_variant ht0
          obtain ⟨seen, named, dom⟩ := seen_lookupIn (fun _ => reg) hit
          exact ⟨seen, named, .inr dom⟩
        · cases h
      · cases h
    · split at h
      · cases h
      · split at h <;> cases h

theorem prefix_registered {n : ModId} {f : FileId} {root : Modules.Root} {comps : List String}
    {k : ModId} (h : Modules.prefixModule p n f root comps = .module k) : p.isRegistered k = true := by
  simp only [Modules.prefixModule, Modules.registeredOr] at h
  repeat' split at h
  all_goals cases h
  all_goals assumption

theorem path_located {n : ModId} {f : FileId} {md : Domain} {q : Modules.Path} {t : Modules.Target}
    (h : Modules.resolvePath pr p n f md q = some t) : Located p n f md t := by
  unfold Modules.resolvePath at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact name_located h
  · split at h <;> try contradiction
    rename_i dest destEq
    split at h <;> try contradiction
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    intro k name d ht
    rcases ht with rfl | ⟨v, rfl⟩
    · cases he
      obtain ⟨seen, named, dom⟩ := seen_lookupIn (fun _ => prefix_registered destEq) ha
      exact ⟨seen, named, .inl dom⟩
    · cases he

theorem lookup_located {sc : NameScope} {u : NameUse} {t : Modules.Target} {c : DeclClass}
    (h : lookup sc u = .ok (.target t c)) {k : ModId} {name : String} {d : DeclView}
    (ht : t = .decl (.decl k name) d ∨ ∃ v, t = .variant (.decl k name) d v) :
    ∃ md ∈ u.domain.moduleDomains, Seen sc.p sc.m sc.f k d ∧ d.name = name ∧
      (d.kind.domain = md ∨ d.kind.domain = .typeName) := by
  have origin := lookupExtendsResolve sc u t c h
  split at origin
  · obtain ⟨md, hmd, hres⟩ := origin
    exact ⟨md, hmd, path_located hres k name d ht⟩
  · rcases origin with ⟨md, hmd, hres⟩ | ⟨_, rfl⟩
    · exact ⟨md, hmd, name_located hres k name d ht⟩
    · rcases ht with e | ⟨_, e⟩ <;> cases e

/-! ## Declarations in the restricted input -/

theorem decls_file {n : ModId} {f : FileId} {d : DeclView} (h : (f, d) ∈ moduleDecls p n) :
    f ∈ p.recordsOf n ∧ d ∈ (p.view f).decls := by
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
  cases e
  exact ⟨hg, hx⟩

theorem inventory_decls {n : ModId} {x : FileId × DeclView} (h : x ∈ Modules.inventory p n) :
    x ∈ moduleDecls p n := by
  simp only [Modules.inventory, List.mem_filter] at h
  exact h.1

theorem retained_decls {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    (f, d) ∈ moduleDecls p n := by
  rcases h with ⟨e, hd⟩ | ⟨_, hd⟩
  · exact e ▸ hd
  · exact inventory_decls (List.mem_filter.mp hd).1

theorem interface_of {k : ModId} {g : FileId} {d : DeclView} (hm : (g, d) ∈ moduleDecls p k)
    (hi : (Modules.isInterface g || p.isBundleModule k) = true) : (g, d) ∈ interfaceDecls p k := by
  refine List.mem_filter.mpr ⟨?_, hi⟩
  simp only [Modules.inventory, List.mem_filter]
  refine ⟨hm, ?_⟩
  rcases Bool.or_eq_true_iff.mp hi with hi | hi <;> simp [hi]

theorem visible_mem {n : ModId} {f : FileId} {d : DeclView} (hf : f ∈ p.recordsOf n)
    (h : d ∈ Modules.visibleDecls p n f) :
    ((Modules.isInterface f && !p.isBundleModule n) = true ∧ (f, d) ∈ moduleDecls p n) ∨
      ((Modules.isInterface f && !p.isBundleModule n) = false ∧ ∃ g, (g, d) ∈ Modules.inventory p n) := by
  unfold Modules.visibleDecls at h
  split at h
  · rename_i c
    exact .inl ⟨c, List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨d, h, rfl⟩⟩⟩
  · rename_i c
    obtain ⟨⟨g, a⟩, ha, e⟩ := List.mem_map.mp h
    cases e
    exact .inr ⟨by simpa only [Bool.not_eq_true] using c, g, ha⟩

theorem interface_recorded (S : SourceFormat p) {k : ModId} {d : DeclView}
    (reg : p.isRegistered k = true) (h : d ∈ (p.view k.interfaceFile).decls) :
    k.interfaceFile ∈ p.recordsOf k := by
  have file := S.interfaces k
  have nonempty : (p.view k.interfaceFile).decls.isEmpty = false := by
    cases e : (p.view k.interfaceFile).decls with
    | nil => rw [e] at h; contradiction
    | cons => rfl
  simpa [SourceRecord.interfaceRecorded, reg, nonempty] using file

/-! ## The module of a found variant

`Lookups.reached` places the module of a found declaration. A variant is
found through an alias or a bare name, and its enum's module is placed the
same way: the scope's module may name it, and in a bundle's own records the
bound unit holds it. -/

private theorem variant_name {n : ModId} {f : FileId} {dom : Domain} {x : String} {k : ModId}
    {name v : String} {d : DeclView}
    (h : Modules.resolveName pr p n f dom x = some (.variant (.decl k name) d v)) :
    p.mayName n k = true := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      simp only [Modules.aliasTarget] at ht
      repeat' split at ht
      all_goals cases ht
      all_goals grind only
    · contradiction
  · split at h
    · cases h
    · split at h <;> cases h

/-- A lookup finds a variant only of an enum in a module its scope may
name, as `WrittenCycles.lookup_decl` shows for a declaration. -/
theorem variant_may {sc : NameScope} {u : NameUse} {k : ModId} {name v : String} {d : DeclView}
    {c : DeclClass} (h : lookup sc u = .ok (.target (.variant (.decl k name) d v) c)) :
    sc.p.mayName sc.m k = true := by
  have hr := lookupExtendsResolve sc u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    unfold Modules.resolvePath at hp
    split at hp
    · obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact variant_name hp
    · split at hp
      · split at hp
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hp
          cases e
        · contradiction
      · contradiction
  · rcases hr with ⟨_, _, hn⟩ | extra
    · exact variant_name hn
    · grind only

/-- In a record of a unit module, a covered lookup finds a target of the
bound unit, as `bundle_found` shows for a declaration. -/
theorem found_inUnit {v : Modules.BoundUnit} (hu : Modules.boundUnit p = .ok v) {n : ModId}
    (hn : n ∈ v.modules) {f : FileId} (hf : f ∈ p.recordsOf n) {d : DeclView} {u : NameUse}
    (hcov : SourceRecord.roleCovered f (p.view f) u = true) {t : Modules.Target} {c : DeclClass}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target t c)) : t.inUnit v.modules := by
  have hr := lookupExtendsResolve (NameScope.of pr l3 p n f d) u _ _ hl
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    have hq : u.path.root = .here ∨ u.path ∈ (p.view f).references := by
      by_cases hroot : u.path.root = .here
      · exact .inl hroot
      · refine .inr (covered_ref hcov hroot fun hnil => ?_)
        rw [vacuous _ u hroot hnil] at hl
        cases hl
    exact Modules.path_selected hu hn hf hq hp
  · rcases hr with ⟨_, _, hres⟩ | ⟨_, e⟩
    · exact Modules.name_selected hu hn hf hres
    · subst e
      exact True.intro

/-- A covered lookup in a retained scope finds a variant only of an enum
of the target module or of a request, by `found_reached`'s route. -/
theorem variant_reached {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) {k : ModId} {name v : String}
    {d' : DeclView} {c : DeclClass}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.variant (.decl k name) d' v) c)) :
    k = m ∨ k ∈ (read p m).interfaces := by
  have hs := C.source
  have hmay : p.mayName n k = true := variant_may hl
  by_cases hk : k = n
  · rcases h with ⟨he, _⟩ | ⟨hn, _⟩
    · exact .inl (hk.trans he)
    · exact .inr (hk ▸ hn)
  · have hd : k ∈ p.deps n := dep_of hmay (beq_eq_false_iff_ne.mpr hk)
    rcases h with ⟨he, hfd⟩ | ⟨hn, _⟩
    · rw [he] at hd hk hl
      right
      cases hb : p.isBundleModule m
      · exact req_plain hb (deps_reach p hd) hk
      · obtain ⟨w, hu, hw⟩ := unit_ok hm
        obtain ⟨_, _, _, hunit⟩ := bundle_of hm hb
        have hkw : k ∈ w.modules :=
          found_inUnit hu (by rw [← hw]; exact hm) (mem_moduleDecls hfd).1 cov hl
        rw [← hw, hunit] at hkw
        exact req_bundle hs hb ((List.mem_cons.mp hkw).resolve_left hk) (deps_reach p hd) hk
    · exact (supply hs hm).near n hn k hd

/-- A declaration or variant a covered lookup of a retained declaration
finds in the target module or a request is the target module's, or one
the request's interface declares. -/
theorem found_placed {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    {t : Modules.Target} {c : DeclClass} {k : ModId} {name : String} {d' : DeclView}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target t c))
    (ht : t = .decl (.decl k name) d' ∨ ∃ v, t = .variant (.decl k name) d' v)
    (reach : k = m ∨ k ∈ (read p m).interfaces) :
    d'.name = name ∧ (∃ md ∈ u.domain.moduleDomains, d'.kind.domain = md ∨ d'.kind.domain = .typeName) ∧
      ((k = m ∧ ∃ g, (g, d') ∈ moduleDecls p m) ∨
        (k ≠ m ∧ k ∈ (read p m).interfaces ∧ ∃ g, (g, d') ∈ interfaceDecls p k)) := by
  obtain ⟨md, hmd, seen, named, dom⟩ := lookup_located hl ht
  refine ⟨named, ⟨md, hmd, dom⟩, ?_⟩
  change Seen p n f k d' at seen
  have hf := (decls_file (retained_decls h)).1
  rcases seen with ⟨e, vis⟩ | ⟨_, reg, mem⟩
  · rcases visible_mem hf vis with ⟨c1, hm⟩ | ⟨c1, g, hg⟩
    · by_cases km : k = m
      · refine .inl ⟨km, f, ?_⟩
        rw [← km, e]
        exact hm
      · refine .inr ⟨km, reach.resolve_left km, f, ?_⟩
        rw [e]
        refine interface_of hm ?_
        rw [Bool.and_eq_true] at c1
        simp [c1.1]
    · by_cases km : k = m
      · refine .inl ⟨km, g, ?_⟩
        rw [← km, e]
        exact inventory_decls hg
      · refine .inr ⟨km, reach.resolve_left km, g, ?_⟩
        rw [e]
        obtain ⟨_, hfd⟩ := h.resolve_left fun ⟨e', _⟩ => km (e.trans e')
        have pi : (Modules.isInterface f || p.isBundleModule n) = true := (List.mem_filter.mp hfd).2
        have hb : p.isBundleModule n = true := by
          revert c1 pi
          cases Modules.isInterface f <;> cases p.isBundleModule n <;> simp
        refine List.mem_filter.mpr ⟨hg, ?_⟩
        simp [hb]
  · have hrec := interface_recorded C.source reg mem
    have hm : (k.interfaceFile, d') ∈ moduleDecls p k :=
      List.mem_flatMap.mpr ⟨_, hrec, List.mem_map.mpr ⟨d', mem, rfl⟩⟩
    by_cases km : k = m
    · refine .inl ⟨km, k.interfaceFile, ?_⟩
      rw [← km]
      exact hm
    · exact .inr ⟨km, reach.resolve_left km, k.interfaceFile,
        interface_of hm (by simp [Modules.isInterface, Modules.ModId.interfaceFile])⟩

/-- A covered lookup of a retained declaration finds a declaration of the
target module, or one a requested module's interface declares. -/
theorem found_retained {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) {t : Modules.Target} {c : DeclClass}
    {k : ModId} {name : String} {d' : DeclView}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target t c))
    (ht : t = .decl (.decl k name) d') :
    d'.name = name ∧ (∃ md ∈ u.domain.moduleDomains, d'.kind.domain = md ∨ d'.kind.domain = .typeName) ∧
      ((k = m ∧ ∃ g, (g, d') ∈ moduleDecls p m) ∨
        (k ≠ m ∧ k ∈ (read p m).interfaces ∧ ∃ g, (g, d') ∈ interfaceDecls p k)) := by
  subst ht
  exact found_placed C h hl (.inl rfl) (L.reached n f d h u cov k name d' c hl)

/-- What `found_retained` gives of a declaration, for a variant's enum. -/
theorem variant_retained {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true) {t : Modules.Target} {c : DeclClass}
    {k : ModId} {name v : String} {d' : DeclView}
    (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target t c))
    (ht : t = .variant (.decl k name) d' v) :
    d'.name = name ∧ (∃ md ∈ u.domain.moduleDomains, d'.kind.domain = md ∨ d'.kind.domain = .typeName) ∧
      ((k = m ∧ ∃ g, (g, d') ∈ moduleDecls p m) ∨
        (k ≠ m ∧ k ∈ (read p m).interfaces ∧ ∃ g, (g, d') ∈ interfaceDecls p k)) := by
  subst ht
  exact found_placed C h hl (.inr ⟨v, rfl⟩) (variant_reached C hm h cov hl)

/-- A placed type name has an identity in `key`. -/
theorem placed_key {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {u : NameUse} (dom : u.domain.moduleDomains = [.typeName]) {k : ModId} {name : String}
    {d' : DeclView}
    (found : d'.name = name ∧ (∃ md ∈ u.domain.moduleDomains, d'.kind.domain = md ∨ d'.kind.domain = .typeName) ∧
      ((k = m ∧ ∃ g, (g, d') ∈ moduleDecls p m) ∨
        (k ≠ m ∧ k ∈ (read p m).interfaces ∧ ∃ g, (g, d') ∈ interfaceDecls p k))) :
    key p m (DeclId.ofRef p.stdRoot (.decl k name)) := by
  simp only [DeclId.ofRef]
  split
  · trivial
  · obtain ⟨named, ⟨md, hmd, hdom⟩, place⟩ := found
    rw [dom, List.mem_singleton] at hmd
    have tn : d'.kind.domain = .typeName := by
      rcases hdom with e | e
      · exact e.trans hmd
      · exact e
    rcases place with ⟨km, _⟩ | ⟨_, hk, _, hg⟩
    · exact Or.inl km
    · exact foundKey C L hk hg named tn

/-- A covered type-name lookup of a retained declaration finds an
identity in `key`. -/
theorem found_key {u0 : Modules.BoundUnit} (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {u : NameUse}
    (cov : SourceRecord.roleCovered f (p.view f) u = true)
    (dom : u.domain.moduleDomains = [.typeName]) {t : Modules.Target} {c : DeclClass} {r : DeclRef}
    {d' : DeclView} (hl : lookup (NameScope.of pr l3 p n f d) u = .ok (.target t c))
    (ht : t = .decl r d') :
    key p m (DeclId.ofRef p.stdRoot r) := by
  cases r with
  | prel => trivial
  | decl k name => exact placed_key C L dom (found_retained C L h cov hl ht)

end Kernel.L3.ModuleInput
