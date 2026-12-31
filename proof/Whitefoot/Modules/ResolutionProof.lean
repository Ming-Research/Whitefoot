module

public import Whitefoot.Modules.ClosedWorld

/-!
# A resolved name's declaration (part L13)

A record of the bound unit reads its own module's inventory and the
interface records of other modules of the unit, which are records of those
modules. So a declaration it finds is one of the named module's inventory,
and a path of a checked public signature names what clients can access.
-/

@[expose] public section


namespace Kernel.Modules

variable {p : Program} {pr : Params} {u : BoundUnit} {m n : ModId} {f : FileId}
  {dom : Domain} {name : String} {d : DeclView}

theorem interface_inventory (h : n.interfaceFile ∈ p.recordsOf n)
    (hd : d ∈ (p.view n.interfaceFile).decls) : (n.interfaceFile, d) ∈ inventory p n := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩
  simp [isInterface, ModId.interfaceFile]

theorem seen_inventory (hf : f ∈ p.recordsOf m) (hd : d ∈ visibleDecls p m f) :
    ∃ g, (g, d) ∈ inventory p m := by
  unfold visibleDecls at hd
  split at hd
  · rename_i iface
    refine ⟨f, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hf, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩⟩
    simp only [Bool.and_eq_true] at iface
    simp [iface.1]
  · obtain ⟨⟨g, x⟩, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨g, hx⟩

/-- What a record of the unit reads of a module it may name is in that
module's inventory. -/
theorem read_inventory (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hn : n ∈ u.modules)
    (hf : f ∈ p.recordsOf m) (allowed : p.mayName m n = true)
    (hd : d ∈ if n == m then visibleDecls p m f else (p.view n.interfaceFile).decls) :
    ∃ g, (g, d) ∈ inventory p n := by
  split at hd
  · rename_i same
    obtain rfl := eq_of_beq same
    exact seen_inventory hf hd
  · rename_i other
    exact ⟨_, interface_inventory
      (Selection.imported_interface hu hm hn (fun e => other (by simp [e])) allowed) hd⟩

theorem resolutionAtMostOne : ResolutionAtMostOne := by
  intro p u m f n name dom d₁ d₂ hu hm hn hf allowed once h₁ h₂
  obtain ⟨g₁, i₁⟩ := read_inventory hu hm hn hf allowed h₁.1
  obtain ⟨g₂, i₂⟩ := read_inventory hu hm hn hf allowed h₂.1
  exact congrArg Prod.snd (once _ i₁ _ i₂ (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm))

theorem domain_eq {a b : Domain} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ## Resolution finds declared functions, types and values -/

/-- A declaration of the unit's module `n` with the resolved name and
domain. -/
def DeclaredIn (p : Program) (ms : List ModId) (dom : Domain) (r : DeclRef) : Prop :=
  ∃ n name, r = .decl n name ∧ n ∈ ms ∧ ∃ x ∈ inventory p n, x.2.kind.domain = dom ∧ x.2.name = name

theorem lookup_declared (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hn : n ∈ u.modules)
    (hf : f ∈ p.recordsOf m) (allowed : p.mayName m n = true)
    (h : lookupIn p m f n name dom = some d) : DeclaredIn p u.modules dom (.decl n name) := by
  unfold lookupIn at h
  have ok := List.find?_some h
  obtain ⟨g, hg⟩ := read_inventory hu hm hn hf allowed (List.mem_of_find?_eq_some h)
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨n, name, rfl, hn, _, hg, domain_eq ok.2, ok.1⟩

private theorem aliasDecl_found {doms : List Domain} (h : aliasDecl p m f n name doms = some d) :
    ∃ dom, lookupIn p m f n name dom = some d := by
  obtain ⟨dom, _, h⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  exact ⟨dom, h⟩

private theorem lookup_domain (h : lookupIn p m f n name dom = some d) : d.kind.domain = dom := by
  unfold lookupIn at h
  have ok := List.find?_some h
  simp only [Bool.and_eq_true] at ok
  exact domain_eq ok.2

theorem alias_declared (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m)
    {al : AliasView} (ha : al ∈ (p.view f).aliases) {r : DeclRef}
    (h : aliasTarget p m f al = .target (.decl r d)) : DeclaredIn p u.modules d.kind.domain r := by
  have inside := alias_selected hu hm hf ha h
  have finish : ∀ {n name doms}, p.mayName m n = true → n ∈ u.modules →
      aliasDecl p m f n name doms = some d → DeclaredIn p u.modules d.kind.domain (.decl n name) := by
    intro n name doms allowed hn hd
    obtain ⟨dom, found⟩ := aliasDecl_found hd
    rw [lookup_domain found]
    exact lookup_declared hu hm hn hf allowed found
  unfold aliasTarget at h
  split at h
  · split at h <;> cases h
  next n slot home =>
    split at h
    · cases h
    next hn =>
      have allowed : p.mayName m n = true := by simpa using hn
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          next found =>
            split at h
            · cases h
              exact finish allowed inside found
            · cases h
          · cases h
        · split at h
          next found =>
            cases h
            exact finish allowed inside found
          · cases h
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h

/-- A path that resolves to a declaration names one of the unit's. -/
theorem path_declared (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m)
    {q : Path} (hq : q.root = Root.here ∨ q ∈ (p.view f).references m) {r : DeclRef}
    (h : resolvePath pr p m f dom q = some (.decl r d)) : DeclaredIn p u.modules dom r := by
  have inside := path_selected hu hm hf hq h
  unfold resolvePath at h
  split at h
  · obtain ⟨name, _, h⟩ := Option.bind_eq_some_iff.mp h
    unfold resolveName at h
    split at h
    next al hal =>
      split at h
      next t ht =>
        split at h
        next dm =>
          cases h
          have eq : dom = d.kind.domain := domain_eq (by simpa [Target.domains] using dm)
          rw [eq]
          exact alias_declared hu hm hf (List.mem_of_find?_eq_some hal) ht
        · cases h
      · cases h
    · split at h
      next x hx =>
        cases h
        have ok := List.find?_some hx
        obtain ⟨g, hg⟩ := seen_inventory hf (List.mem_of_find?_eq_some hx)
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        exact ⟨m, name, rfl, hm, _, hg, domain_eq ok.2, ok.1⟩
      · split at h <;> cases h
  · split at h
    next n hp =>
      split at h
      next allowed =>
        obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact lookup_declared hu hm inside hf allowed found
      · cases h
    · cases h

/-! ## Public signatures -/

theorem publicSignatureVisibleToClients : PublicSignatureVisibleToClients := by
  intro pr p m none d hd pub uf huf judged dom q t kind found bundle
  unfold mod14 at none
  have none := (List.append_eq_nil_iff.mp none).1
  unfold writtenMod14 at none
  rw [bundle] at none
  simp only [Bool.false_eq_true, ↓reduceIte] at none
  have here := List.flatMap_eq_nil_iff.mp none d hd
  simp only [pub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at here
  have use := List.filterMap_eq_nil_iff.mp here uf huf
  rw [judged] at use
  cases client : clientUse pr p m m.interfaceFile uf.1 with
  | true =>
    simp only [clientUse, kind, found, Option.map_some, Option.getD_some] at client
    exact client
  | false => simp [client] at use

end Kernel.Modules
