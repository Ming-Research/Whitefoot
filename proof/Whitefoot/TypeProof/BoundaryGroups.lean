import Whitefoot.TypeProof.BoundaryConsts
import Whitefoot.TypeProof.ArgumentHeads

/-! # The group introductions of an interface declaration and its definition (#1607)

`InterfaceGroupsQuiet` asks the group part of `constQuestions` of an interface
declaration to be empty where the definition's is. MOD-15 compares the two
generic lists position by position, so the introduction at one position of the
declaration names the interface the definition's does, and FN-3 checks each
binder's spelling against that one interface. This file reads that comparison
off `normalize`, the checks off `groupFaults`, and the one resolution off
`resolvePath`. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target Sig Path)

/-! ## The generic lists MOD-15 compares -/

theorem normalize_generic {res : Path → String} {s : Sig} {i : Nat} {g : Generic}
    (h : s.generics[i]? = some g) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  exact ⟨_, rfl, rfl⟩

/-- A group introduction normalizes to the identity of its interface's path
and one token for each binder. -/
theorem normalize_interface {res : Path → String} {s : Sig} {i : Nat} {g : Generic} {q : Path}
    (h : s.generics[i]? = some g) (bound : g.bound = none) (ty : g.ty = [])
    (group : g.group = some q) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind ∧
      N.bounds.head? = some (Modules.NTok.ident (res q)) := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  refine ⟨_, rfl, rfl, ?_⟩
  simp [Modules.Generic.ntoks, bound, ty, group, Modules.ntok, Modules.ntok0, Modules.TyW.toks]

/-- Two signatures with one normal form have, at each position of the first
generic list, a generic of the second with the same normal form. -/
theorem generics_align {res₁ res₂ : Path → String} {s₁ s₂ : Sig}
    (h : Modules.normalize res₁ s₁ = Modules.normalize res₂ s₂) {i : Nat} {g₁ : Generic}
    (h₁ : s₁.generics[i]? = some g₁) :
    ∃ g₂ N₁ N₂, s₂.generics[i]? = some g₂ ∧ (Modules.normalize res₁ s₁).generics[i]? = some N₁ ∧
      (Modules.normalize res₂ s₂).generics[i]? = some N₂ ∧ N₁ = N₂ := by
  obtain ⟨N₁, hN₁, _⟩ := normalize_generic (res := res₁) h₁
  have len : s₁.generics.length = s₂.generics.length := by
    have := congrArg (fun x => x.generics.length) h
    simpa [Modules.normalize] using this
  have lt : i < s₂.generics.length := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp h₁).1
  obtain ⟨g₂, h₂⟩ : ∃ g₂, s₂.generics[i]? = some g₂ := ⟨s₂.generics[i], List.getElem?_eq_getElem lt⟩
  obtain ⟨N₂, hN₂, _⟩ := normalize_generic (res := res₂) h₂
  refine ⟨g₂, N₁, N₂, h₂, hN₁, hN₂, ?_⟩
  have same : (Modules.normalize res₁ s₁).generics[i]? = (Modules.normalize res₂ s₂).generics[i]? := by
    rw [h]
  rw [hN₁, hN₂] at same
  exact Option.some.inj same


/-! ## What the source format gives a generic -/

/-- A function's generic list is read from its GRAM-2 parts. -/
theorem generic_shape {d : DeclView} (h : SourceRecord.shape d = true) (func : d.kind = .func)
    {g : Generic} (hg : g ∈ d.header.generics) : SourceRecord.genericParam g = true := by
  have gh : SourceRecord.genericHeader d = true := by
    cases e : SourceRecord.genericHeader d
    · simp [SourceRecord.shape, e] at h
    · rfl
  simp only [SourceRecord.genericHeader, func] at gh
  exact List.all_eq_true.mp gh g hg

/-- A group introduction writes the path of its interface and nothing else
before its binders. -/
theorem interface_param {g : Generic} (h : SourceRecord.genericParam g = true)
    (k : g.kind = "interface") : g.bound = none ∧ g.ty = [] ∧ ∃ q, g.group = some q := by
  unfold SourceRecord.genericParam at h
  split at h <;> simp_all

/-! ## One declaration for one identity -/

theorem domain_of_contains {x dom : Modules.Domain} (h : [x].contains dom = true) : x = dom := by
  cases x <;> cases dom <;> first | rfl | exact absurd h (by decide)

theorem domain_of_beq {x dom : Modules.Domain} (h : (x == dom) = true) : x = dom := by
  cases x <;> cases dom <;> first | rfl | contradiction

theorem kind_of_beq {x y : Modules.DeclKind} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem lookupIn_domain {p : Program} {m : ModId} {f : FileId} {n : ModId} {name : String}
    {dom : Modules.Domain} {d : DeclView} (h : Modules.lookupIn p m f n name dom = some d) :
    d.kind.domain = dom := by
  unfold Modules.lookupIn at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  exact domain_of_beq hp.2

theorem lookupIn_name {p : Program} {m : ModId} {f : FileId} {n : ModId} {name : String}
    {dom : Modules.Domain} {d : DeclView} (h : Modules.lookupIn p m f n name dom = some d) :
    d.name = name := by
  unfold Modules.lookupIn at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  exact eq_of_beq hp.1

theorem aliasDecl_lookup {p : Program} {m : ModId} {f : FileId} {n : ModId} {name : String}
    {doms : List Modules.Domain} {d : DeclView} (h : Modules.aliasDecl p m f n name doms = some d) :
    ∃ dom ∈ doms, Modules.lookupIn p m f n name dom = some d := by
  unfold Modules.aliasDecl at h
  obtain ⟨dom, hdom, hl⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  exact ⟨dom, hdom, hl⟩

theorem aliasTarget_found {p : Program} {m : ModId} {f : FileId} {a : Modules.AliasView}
    {r : DeclRef} {d : DeclView} (h : Modules.aliasTarget p m f a = .target (.decl r d)) :
    ∃ n name ds, r = .decl n name ∧ Modules.aliasDecl p m f n name ds = some d := by
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨_, _, _, rfl, by assumption⟩

theorem resolveName_found {pr : Params} {p : Program} {m : ModId} {f : FileId} {dom : Modules.Domain}
    {name : String} {r : DeclRef} {d : DeclView}
    (h : Modules.resolveName pr p m f dom name = some (.decl r d)) :
    ∃ n nm, r = .decl n nm ∧ Modules.lookupIn p m f n nm dom = some d := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h
      · rename_i hc
        cases h
        obtain ⟨n, nm, ds, rfl, hit⟩ := aliasTarget_found ht
        obtain ⟨dom', _, ok⟩ := aliasDecl_lookup hit
        have same : dom' = dom := (lookupIn_domain ok).symm.trans (domain_of_contains hc)
        subst same
        exact ⟨n, nm, rfl, ok⟩
      · cases h
    · cases h
  · split at h
    · rename_i x hx
      cases h
      refine ⟨m, name, rfl, ?_⟩
      unfold Modules.lookupIn
      simpa using hx
    · split at h <;> cases h

theorem resolvePath_found {pr : Params} {p : Program} {m : ModId} {f : FileId} {dom : Modules.Domain}
    {q : Path} {r : DeclRef} {d : DeclView}
    (h : Modules.resolvePath pr p m f dom q = some (.decl r d)) :
    ∃ n nm, r = .decl n nm ∧ Modules.lookupIn p m f n nm dom = some d := by
  unfold Modules.resolvePath at h
  split at h
  · exact resolveName_found h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨_, _, rfl, ha⟩

/-- A declaration a record sees of its own module is one of the module's
inventory. -/
theorem visible_inventory {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    (hf : f ∈ p.recordsOf m) (h : d ∈ Modules.visibleDecls p m f) :
    ∃ g, (g, d) ∈ Modules.inventory p m := by
  unfold Modules.visibleDecls at h
  split at h
  · rename_i side
    simp only [Bool.and_eq_true] at side
    refine ⟨f, ?_⟩
    unfold Modules.inventory
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨d, h, rfl⟩⟩
    · simp [side.1]
  · obtain ⟨⟨g, d'⟩, hg, rfl⟩ := List.mem_map.mp h
    exact ⟨g, hg⟩

/-- Two records of one module see one declaration of a spelling in a domain
when its inventory declares each spelling once. -/
theorem lookupIn_unique {p : Program} {m : ModId} {f₁ f₂ : FileId} {n : ModId} {name : String}
    {dom : Modules.Domain} {d₁ d₂ : DeclView} (once : Modules.InventoryOnce p m)
    (r₁ : f₁ ∈ p.recordsOf m) (r₂ : f₂ ∈ p.recordsOf m)
    (h₁ : Modules.lookupIn p m f₁ n name dom = some d₁)
    (h₂ : Modules.lookupIn p m f₂ n name dom = some d₂) : d₁ = d₂ := by
  by_cases hnm : (n == m) = true
  · have mem (f : FileId) (r : f ∈ p.recordsOf m) {d : DeclView}
        (h : Modules.lookupIn p m f n name dom = some d) : ∃ g, (g, d) ∈ Modules.inventory p m := by
      unfold Modules.lookupIn at h
      rw [if_pos hnm] at h
      exact visible_inventory r (List.mem_of_find?_eq_some h)
    obtain ⟨g₁, e₁⟩ := mem f₁ r₁ h₁
    obtain ⟨g₂, e₂⟩ := mem f₂ r₂ h₂
    have := once _ e₁ _ e₂ ((lookupIn_name h₁).trans (lookupIn_name h₂).symm)
      ((lookupIn_domain h₁).trans (lookupIn_domain h₂).symm)
    exact congrArg Prod.snd this
  · unfold Modules.lookupIn at h₁ h₂
    rw [if_neg hnm] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

theorem identity_of_resolve {pr : Params} {p : Program} {m : ModId} {f : FileId} {q : Path} {t : Target}
    (h : Modules.resolvePath pr p m f .typeName q = some t) : Modules.identity pr p m f q = t.text := by
  simp [Modules.identity, h]

/-- Two type paths of one module that resolve to declarations with one
identity resolve to one declaration. -/
theorem resolve_agree {pr : Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {q₁ q₂ : Path}
    {r₁ r₂ : DeclRef} {d₁ d₂ : DeclView} (once : Modules.InventoryOnce p m)
    (rec₁ : f₁ ∈ p.recordsOf m) (rec₂ : f₂ ∈ p.recordsOf m)
    (h₁ : Modules.resolvePath pr p m f₁ .typeName q₁ = some (.decl r₁ d₁))
    (h₂ : Modules.resolvePath pr p m f₂ .typeName q₂ = some (.decl r₂ d₂))
    (same : Modules.identity pr p m f₁ q₁ = Modules.identity pr p m f₂ q₂) : r₁ = r₂ ∧ d₁ = d₂ := by
  obtain ⟨n₁, nm₁, rfl, l₁⟩ := resolvePath_found h₁
  obtain ⟨n₂, nm₂, rfl, l₂⟩ := resolvePath_found h₂
  rw [identity_of_resolve h₁, identity_of_resolve h₂] at same
  have key : Modules.declarationKey n₁ nm₁ = Modules.declarationKey n₂ nm₂ := same
  obtain ⟨hn, hnm⟩ := Names.key_injective key
  subst hn
  subst hnm
  exact ⟨rfl, lookupIn_unique once rec₁ rec₂ l₁ l₂⟩

/-! ## What `groupFaults` leaves of an introduction -/

theorem groupInterface_found {pr : Params} {p : Program} {m : ModId} {f : FileId} {g : Generic}
    {i : DeclView} (h : groupInterface pr p m f g = some i) :
    ∃ q r, g.group = some q ∧ Modules.resolvePath pr p m f .typeName q = some (.decl r i) ∧
      i.kind = .interface := by
  unfold groupInterface at h
  cases hq : g.group with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    cases hres : Modules.resolvePath pr p m f .typeName q with
    | none => simp [hres] at h
    | some t =>
      cases t with
      | decl r d' =>
        simp only [hres] at h
        by_cases hk : (d'.kind == .interface) = true
        · rw [if_pos hk] at h
          cases h
          exact ⟨q, r, rfl, hres, kind_of_beq hk⟩
        · rw [if_neg hk] at h
          cases h
      | module n => simp [hres] at h
      | variant r d' v => simp [hres] at h
      | prelude name dom => simp [hres] at h

theorem group_checked {sc : NameScope} (h : groupFaults sc sc.d = []) {g : Generic}
    (hg : g ∈ sc.d.header.generics) {q : Path} (hq : g.group = some q) :
    ∃ i, groupInterface sc.pr sc.p sc.m sc.f g = some i ∧
      g.binders.length = (i.header.generics.filter (·.kind != "interface")).length ∧
      (i.header.generics.zip g.binders).any (fun (x, b) => (x.kind == "") != Modules.isTypeId b) = false := by
  unfold groupFaults at h
  dsimp only at h
  have gens := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have one := List.flatMap_eq_nil_iff.mp gens g hg
  simp only [hq] at one
  have part := (List.append_eq_nil_iff.mp one).2
  by_cases hf : (!(lookupFault sc (groupUse q none sc.d.site)).isEmpty) = true
  · rw [if_pos hf] at part
    simp [part] at hf
  · rw [if_neg hf] at part
    cases hi : groupInterface sc.pr sc.p sc.m sc.f g with
    | none => simp [hi] at part
    | some i =>
      refine ⟨i, rfl, ?_⟩
      simp only [hi] at part
      split at part
      · cases part
      · rename_i no
        have e := Bool.eq_false_iff.mpr no
        simp only [Bool.or_eq_false_iff] at e
        obtain ⟨⟨len, _⟩, kinds⟩ := e
        exact ⟨by simpa using len, kinds⟩

end L3
end Kernel
