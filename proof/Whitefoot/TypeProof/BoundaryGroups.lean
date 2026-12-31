module

public import Whitefoot.TypeProof.BoundaryConsts
public import Whitefoot.TypeProof.ArgumentHeads
public import Whitefoot.TypeProof.ModuleInputCompose

/-! # The group introductions of an interface declaration and its definition (#1607)

`InterfaceGroupsQuiet` asks the group part of `constQuestions` of an interface
declaration to be empty where the definition's is. MOD-15 compares the two
generic lists position by position, so the introduction at one position of the
declaration names the interface the definition's does, and FN-3 checks each
binder's spelling against that one interface. This file reads that comparison
off `normalize`, the checks off `groupFaults`, and the one resolution off
`resolvePath`. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target Sig)

/-! ## The generic lists MOD-15 compares -/

theorem normalize_generic {res : Modules.Path → String} {s : Sig} {i : Nat} {g : Generic}
    (h : s.generics[i]? = some g) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  exact ⟨_, rfl, rfl⟩

/-- A group introduction normalizes to the identity of its interface's path
and one token for each binder. -/
theorem normalize_interface {res : Modules.Path → String} {s : Sig} {i : Nat} {g : Generic} {q : Modules.Path}
    (h : s.generics[i]? = some g) (bound : g.bound = none) (ty : g.ty = [])
    (group : g.group = some q) :
    ∃ N, (Modules.normalize res s).generics[i]? = some N ∧ N.kind = g.kind ∧
      N.bounds.head? = some (Modules.NTok.ident (res q)) := by
  simp only [Modules.normalize, List.getElem?_map, h, Option.map_some]
  refine ⟨_, rfl, rfl, ?_⟩
  simp [Modules.Generic.ntoks, bound, ty, group, Modules.ntok, Modules.TyW.toks]

theorem generics_length {res₁ res₂ : Modules.Path → String} {s₁ s₂ : Sig}
    (h : Modules.normalize res₁ s₁ = Modules.normalize res₂ s₂) :
    s₁.generics.length = s₂.generics.length := by
  have := congrArg (fun x => x.generics.length) h
  simpa [Modules.normalize] using this

/-- Two signatures with one normal form have, at each position of the first
generic list, a generic of the second with the same normal form, whose kind
is the kind of both. -/
theorem generics_align {res₁ res₂ : Modules.Path → String} {s₁ s₂ : Sig}
    (h : Modules.normalize res₁ s₁ = Modules.normalize res₂ s₂) {i : Nat} {g₁ : Generic}
    (h₁ : s₁.generics[i]? = some g₁) :
    ∃ g₂ N, s₂.generics[i]? = some g₂ ∧ (Modules.normalize res₁ s₁).generics[i]? = some N ∧
      (Modules.normalize res₂ s₂).generics[i]? = some N ∧ N.kind = g₁.kind ∧ N.kind = g₂.kind := by
  obtain ⟨N₁, hN₁, k₁⟩ := normalize_generic (res := res₁) h₁
  have lt : i < s₂.generics.length := by
    rw [← generics_length h]
    exact (List.getElem?_eq_some_iff.mp h₁).1
  obtain ⟨g₂, h₂⟩ : ∃ g₂, s₂.generics[i]? = some g₂ := ⟨s₂.generics[i], List.getElem?_eq_getElem lt⟩
  obtain ⟨N₂, hN₂, k₂⟩ := normalize_generic (res := res₂) h₂
  have same : (Modules.normalize res₁ s₁).generics[i]? = (Modules.normalize res₂ s₂).generics[i]? := by
    rw [h]
  rw [hN₁, hN₂] at same
  have e : N₁ = N₂ := Option.some.inj same
  subst e
  exact ⟨g₂, N₁, h₂, hN₁, hN₂, k₁, k₂⟩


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
    {q : Modules.Path} {r : DeclRef} {d : DeclView}
    (h : Modules.resolvePath pr p m f dom q = some (.decl r d)) :
    ∃ n nm, r = .decl n nm ∧ Modules.lookupIn p m f n nm dom = some d := by
  unfold Modules.resolvePath at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact resolveName_found h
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
      simp only [hnm, ↓reduceIte] at h
      exact visible_inventory r (List.mem_of_find?_eq_some h)
    obtain ⟨g₁, e₁⟩ := mem f₁ r₁ h₁
    obtain ⟨g₂, e₂⟩ := mem f₂ r₂ h₂
    have := once _ e₁ _ e₂ ((lookupIn_name h₁).trans (lookupIn_name h₂).symm)
      ((lookupIn_domain h₁).trans (lookupIn_domain h₂).symm)
    exact congrArg Prod.snd this
  · unfold Modules.lookupIn at h₁ h₂
    simp only [hnm, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

theorem identity_of_resolve {pr : Params} {p : Program} {m : ModId} {f : FileId} {q : Modules.Path} {t : Target}
    (h : Modules.resolvePath pr p m f .typeName q = some t) : Modules.identity pr p m f q = t.text := by
  simp [Modules.identity, h]

/-- Two type paths of one module that resolve to declarations with one
identity resolve to one declaration. -/
theorem resolve_agree {pr : Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {q₁ q₂ : Modules.Path}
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
        · simp only [hk, ↓reduceIte] at h
          cases h
          exact ⟨q, r, rfl, hres, kind_of_beq hk⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      | module n => simp [hres] at h
      | variant r d' v => simp [hres] at h
      | prelude name dom => simp [hres] at h

theorem group_checked {sc : NameScope} (clean : groupFaults sc sc.d = []) {g : Generic}
    (mem : g ∈ sc.d.header.generics) {q : Modules.Path} (hq : g.group = some q) :
    ∃ i, groupInterface sc.pr sc.p sc.m sc.f g = some i ∧
      g.binders.length = (i.header.generics.filter (·.kind != "interface")).length ∧
      ((i.header.generics.zip g.binders).any fun (h, b) =>
        (h.kind == "") != Modules.isTypeId b) = false := by
  unfold groupFaults at clean
  have gs := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1).1
  have ok := (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp gs g mem)).2
  simp only [hq] at ok
  split at ok
  · rename_i ne
    simp [ok] at ne
  · cases hi : groupInterface sc.pr sc.p sc.m sc.f g with
    | none => simp [hi] at ok
    | some i =>
      refine ⟨i, rfl, ?_⟩
      simp only [hi] at ok
      split at ok
      · contradiction
      · rename_i h
        simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Bool.not_eq_true] at h
        exact ⟨Classical.byContradiction h.1.1.2, h.2⟩


/-! ## The const binders of a header are distinct -/

/-- A name a generic declares in its header, as `localDecls` writes it. -/
def headerLocal (site : Modules.Site) (name : String) (domain : Modules.Domain) (sort : Modules.LocalSort) :
    Modules.LocalName :=
  { name, domain := some domain, sort, pos := .header, site }

/-- The local names one generic declares. -/
def headerLocals (site : Modules.Site) (g : Generic) : List Modules.LocalName :=
  if g.kind == "interface" then
    g.binders.map fun b => headerLocal site b (Modules.groupBinder b).2 (Modules.groupBinder b).1
  else if g.kind == "const" then [headerLocal site g.name .value .constParam]
  else if g.kind == "fn" then [headerLocal site g.name .callable .fnParam]
  else [headerLocal site g.name .typeName .typeParam]

/-- The generics come first among a declaration's local names. -/
theorem localDecls_prefix (d : DeclView) :
    ∃ rest, d.localDecls = d.header.generics.flatMap (headerLocals d.site) ++ rest := by
  unfold Modules.DeclView.localDecls
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- A const declaration of a header. -/
def isConstHeader (l : LocalDecl) : Bool := l.cls == .constGeneric && l.scope == .header

theorem decl_header {l : Modules.LocalName} (h : l.pos = .header) :
    (Modules.LocalName.decl l).scope = .header ∧ (Modules.LocalName.decl l).cls = localClass l.sort ∧
      (Modules.LocalName.decl l).name = l.name := by
  simp [Modules.LocalName.decl, h]

theorem decl_cls (l : Modules.LocalName) : (Modules.LocalName.decl l).cls = localClass l.sort := by
  cases h : l.pos <;> simp [Modules.LocalName.decl, h]

theorem sort_beq (a b : Modules.LocalSort) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem headerLocal_name (site : Modules.Site) (n : String) (dom : Modules.Domain) (s : Modules.LocalSort) :
    (Modules.LocalName.decl (headerLocal site n dom s)).name = n :=
  (decl_header (l := headerLocal site n dom s) rfl).2.2

theorem headerLocal_const (site : Modules.Site) (n : String) (dom : Modules.Domain) (s : Modules.LocalSort) :
    isConstHeader (Modules.LocalName.decl (headerLocal site n dom s)) = (s == .constParam) := by
  obtain ⟨sc, cl, _⟩ := decl_header (l := headerLocal site n dom s) rfl
  unfold isConstHeader
  rw [sc, cl]
  show (localClass s == .constGeneric && ScopeKey.header == ScopeKey.header) = (s == .constParam)
  generalize s = x
  cases x <;> decide

theorem binder_const (site : Modules.Site) (b : String) :
    isConstHeader (Modules.LocalName.decl
      (headerLocal site b (Modules.groupBinder b).2 (Modules.groupBinder b).1)) = !Modules.isTypeId b := by
  rw [headerLocal_const, sort_beq]
  by_cases h : Modules.isTypeId b = true <;> simp [Modules.groupBinder, h]

/-- The const names one generic declares. -/
def constOf (g : Generic) : List String :=
  if g.kind == "interface" then g.binders.filter (!Modules.isTypeId ·)
  else if g.kind == "const" then [g.name] else []

theorem constBinders_eq (gs : List Generic) : constBinders gs = gs.flatMap constOf := rfl

theorem constBinders_append (as bs : List Generic) :
    constBinders (as ++ bs) = constBinders as ++ constBinders bs := by
  simp [constBinders, List.flatMap_append]

theorem binder_names (site : Modules.Site) : ∀ bs : List String,
    ((bs.map fun b => Modules.LocalName.decl
        (headerLocal site b (Modules.groupBinder b).2 (Modules.groupBinder b).1)).filter isConstHeader).map
      (·.name) = bs.filter (!Modules.isTypeId ·)
  | [] => rfl
  | b :: bs => by
    have ih := binder_names site bs
    simp only [List.map_cons, List.filter_cons, binder_const]
    by_cases ht : Modules.isTypeId b = true
    · simp [ht, ih]
    · simp [ht, ih, headerLocal_name]

theorem const_names_one (site : Modules.Site) (g : Generic) :
    (((headerLocals site g).map Modules.LocalName.decl).filter isConstHeader).map (·.name) = constOf g := by
  unfold headerLocals constOf
  by_cases hi : (g.kind == "interface") = true
  · simp only [hi, ↓reduceIte]
    rw [List.map_map]
    exact binder_names site g.binders
  · by_cases hc : (g.kind == "const") = true
    · simp [hi, hc, headerLocal_const, headerLocal_name, sort_beq]
    · by_cases hf : (g.kind == "fn") = true
      · simp [hi, hc, hf, headerLocal_const, sort_beq]
      · simp [hi, hc, hf, headerLocal_const, sort_beq]

theorem const_names (site : Modules.Site) : ∀ gs : List Generic,
    (((gs.flatMap (headerLocals site)).map Modules.LocalName.decl).filter isConstHeader).map (·.name) =
      constBinders gs
  | [] => rfl
  | g :: gs => by
    have ih := const_names site gs
    rw [constBinders_eq] at ih
    rw [constBinders_eq]
    simp only [List.flatMap_cons, List.map_append, List.filter_append]
    rw [const_names_one, ih]

/-- TYPE-6 condition 4 finds no earlier declaration of a spelling. -/
theorem redeclared_none {pr : Modules.Params} {l3 : L3Params} {stmts : List Modules.StmtW}
    {inv : List DeclView} {all : List LocalDecl} {k : Nat} {l : LocalDecl}
    (h : localCondition pr l3 stmts inv all k l = none) :
    redeclaredLocal (all.take k) l = none := by
  unfold localCondition at h
  try dsimp only at h
  repeat' split at h
  all_goals first | assumption | contradiction | simpa using h

theorem redeclared_names {earlier : List LocalDecl} {l x : LocalDecl}
    (none : redeclaredLocal earlier l = none) (mem : x ∈ earlier)
    (hx : isConstHeader x = true) (hl : isConstHeader l = true) : x.name ≠ l.name := by
  intro eq
  have := List.find?_eq_none.mp none x mem
  unfold isConstHeader at hx hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hx hl
  simp [eq, hx.1, hx.2, hl.1, hl.2, competes] at this

theorem local_faults_nil {pr : Modules.Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId}
    {d : DeclView} (inv : type6Inventory pr l3 p m = []) (mem : (f, d) ∈ moduleDecls p m) :
    recordLocalFaults pr l3 ((Modules.inventory p m).map (·.2)) d = [] := by
  unfold type6Inventory at inv
  try dsimp only at inv
  exact List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp inv).2 (f, d) mem

/-- A declaration's const binders are distinct, since TYPE-6 condition 4
rejects a second const declaration of one spelling in a header. -/
theorem constBinders_nodup {pr : Modules.Params} {l3 : L3Params} {decls : List DeclView} {d : DeclView}
    (ok : recordLocalFaults pr l3 decls d = []) : (constBinders d.header.generics).Nodup := by
  obtain ⟨rest, hrest⟩ := localDecls_prefix d
  let G := (d.header.generics.flatMap (headerLocals d.site)).map Modules.LocalName.decl
  have all : localsOf d = G ++ rest.map Modules.LocalName.decl := by
    unfold localsOf
    rw [hrest, List.map_append]
  have conds : ∀ k l, (localsOf d)[k]? = some l →
      localCondition pr l3 d.stmts decls (localsOf d) k l = none := by
    intro k l h
    have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2 (k, l) (indexed_iff.mpr h)
    simpa using this
  have pw : G.Pairwise fun x y => isConstHeader x = true → isConstHeader y = true → x.name ≠ y.name := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij sx sy
    have gj : (localsOf d)[j]? = some G[j] := by
      rw [all, List.getElem?_append_left hj]
      exact List.getElem?_eq_getElem hj
    have none := redeclared_none (conds j _ gj)
    have take : (localsOf d).take j = G.take j := by
      rw [all, List.take_append_of_le_length (Nat.le_of_lt hj)]
    rw [take] at none
    have mem : G[i] ∈ G.take j := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by rw [List.getElem?_take_of_lt hij]; exact List.getElem?_eq_getElem hi⟩
    exact redeclared_names none mem sx sy
  rw [← const_names d.site]
  unfold List.Nodup
  rw [List.pairwise_map]
  exact (pw.filter isConstHeader).imp_of_mem fun {a b} ha hb h =>
    h (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2

/-! ## The position of a const binder -/

theorem findIdx_of_nodup : ∀ {l : List String} {k : Nat} {b : String},
    l.Nodup → l[k]? = some b → l.findIdx (· == b) = k
  | [], k, b, _, h => by simp at h
  | x :: xs, 0, b, _, h => by
    have : x = b := by simpa using h
    subst this
    simp [List.findIdx_cons]
  | x :: xs, k + 1, b, nd, h => by
    have h' : xs[k]? = some b := by simpa using h
    have ne : (x == b) = false := by
      cases e : x == b
      · rfl
      · have := eq_of_beq e
        subst this
        exact absurd (List.mem_of_getElem? h') (List.nodup_cons.mp nd).1
    simp [List.findIdx_cons, ne, findIdx_of_nodup (List.nodup_cons.mp nd).2 h']

theorem constBinders_split {gs : List Generic} {i : Nat} {g : Generic} (h : gs[i]? = some g) :
    constBinders gs = constBinders (gs.take i) ++ constBinders [g] ++ constBinders (gs.drop (i + 1)) := by
  obtain ⟨hi, hg⟩ := List.getElem?_eq_some_iff.mp h
  have drop : gs.drop i = g :: gs.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, hg]
  calc constBinders gs = constBinders (gs.take i ++ gs.drop i) := by rw [List.take_append_drop]
    _ = _ := by
      rw [drop]
      simp [constBinders, List.flatMap_append, List.append_assoc]

theorem split_getElem {A C Z : List String} {j : Nat} (h : j < C.length) :
    (A ++ C ++ Z)[A.length + j]? = C[j]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simp

theorem constParamIndex_at {d : DeclView} (nd : (constBinders d.header.generics).Nodup)
    {i : Nat} {g : Generic} (h : d.header.generics[i]? = some g) {j : Nat} {b : String}
    (hb : (constBinders [g])[j]? = some b) :
    constParamIndex d b = (constBinders (d.header.generics.take i)).length + j := by
  have hj : j < (constBinders [g]).length := (List.getElem?_eq_some_iff.mp hb).1
  unfold constParamIndex
  apply findIdx_of_nodup nd
  rw [constBinders_split h, split_getElem hj]
  exact hb

theorem take_count {gsB gsD : List Generic} (len : gsB.length = gsD.length)
    (agree : ∀ (k : Nat) (gb gd : Generic), gsB[k]? = some gb → gsD[k]? = some gd →
      (constBinders [gb]).length = (constBinders [gd]).length) :
    ∀ i, (constBinders (gsB.take i)).length = (constBinders (gsD.take i)).length
  | 0 => rfl
  | i + 1 => by
    have ih := take_count len agree i
    rw [List.take_add_one, List.take_add_one]
    cases hb : gsB[i]? with
    | none =>
      have hd : gsD[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hb ⊢
        omega
      simp [hd, ih]
    | some gb =>
      have lt : i < gsD.length := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        omega
      have hd : gsD[i]? = some gsD[i] := List.getElem?_eq_getElem lt
      have := agree i gb _ hb hd
      simp only [hd, Option.toList_some, constBinders_append, List.length_append]
      rw [ih, this]

theorem args_agree {dI d : DeclView} {ρ : List CArg} (ndB : (constBinders dI.header.generics).Nodup)
    (ndD : (constBinders d.header.generics).Nodup) {i : Nat} {gb gd : Generic}
    (hb : dI.header.generics[i]? = some gb) (hd : d.header.generics[i]? = some gd)
    (cnt : (constBinders [gb]).length = (constBinders [gd]).length)
    (pre : (constBinders (dI.header.generics.take i)).length = (constBinders (d.header.generics.take i)).length) :
    (constBinders [gb]).map (fun b => CArg.subst ρ (.param (constParamIndex dI b))) =
      (constBinders [gd]).map (fun b => CArg.subst ρ (.param (constParamIndex d b))) := by
  apply List.ext_getElem (by simpa using cnt)
  intro j h₁ h₂
  have j₁ : j < (constBinders [gb]).length := by simpa using h₁
  have j₂ : j < (constBinders [gd]).length := by simpa using h₂
  simp only [List.getElem_map]
  rw [constParamIndex_at ndB hb (List.getElem?_eq_getElem j₁), constParamIndex_at ndD hd (List.getElem?_eq_getElem j₂),
    pre]

/-! ## One position of the two generic lists -/

theorem binder_pattern : ∀ (gens : List Generic) (bs : List String), bs.length ≤ gens.length →
    ((gens.zip bs).any fun (h, b) => (h.kind == "") != Modules.isTypeId b) = false →
    bs.map Modules.isTypeId = (gens.take bs.length).map (fun h => h.kind == "")
  | _, [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | g :: gens, b :: bs, h, ok => by
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at ok
    have ih := binder_pattern gens bs (by simpa using h) ok.2
    simp [ih, ok.1]

theorem filter_pattern : ∀ (bs cs : List String), bs.map Modules.isTypeId = cs.map Modules.isTypeId →
    (bs.filter (!Modules.isTypeId ·)).length = (cs.filter (!Modules.isTypeId ·)).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: bs, c :: cs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := filter_pattern bs cs h.2
    by_cases ht : Modules.isTypeId c = true
    · simp [h.1, ht, ih]
    · simp [h.1, ht, ih]

theorem kind_beq_interface {x : Modules.DeclKind} (h : x = .interface) : (x == .interface) = true := by
  subst h
  rfl

theorem groupScope_of {sc : NameScope} {g : Generic} {q : Modules.Path} {r : DeclRef} {i : DeclView}
    (hq : g.group = some q) (h : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.decl r i))
    (k : i.kind = .interface) : groupScope sc g = (scopeOf sc r i).map (r, ·) := by
  unfold groupScope
  simp only [hq, h, kind_beq_interface k, ↓reduceIte]

/-- What MOD-15's one normal form gives each position of two generic lists:
one kind, and for an introduction the one interface, the one scope it is
read in and one pattern of type and const binders. -/
theorem position_full {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {fb fd : FileId}
    {db dd : DeclView} (once : Modules.InventoryOnce p m) (recb : fb ∈ p.recordsOf m)
    (recd : fd ∈ p.recordsOf m)
    (cb : groupFaults (NameScope.of pr l3 p m fb db) db = [])
    (cd : groupFaults (NameScope.of pr l3 p m fd dd) dd = [])
    (kb : db.kind = .func) (kd : dd.kind = .func)
    (shb : SourceRecord.shape db = true) (shd : SourceRecord.shape dd = true)
    (h : Modules.normalize (Modules.identity pr p m fb) db.header =
      Modules.normalize (Modules.identity pr p m fd) dd.header)
    {i : Nat} {gb : Generic} (hb : db.header.generics[i]? = some gb) :
    ∃ gd, dd.header.generics[i]? = some gd ∧ gb.kind = gd.kind ∧
      (constBinders [gb]).length = (constBinders [gd]).length ∧
      (gb.kind = "interface" →
        groupScope (NameScope.of pr l3 p m fb db) gb = groupScope (NameScope.of pr l3 p m fd dd) gd ∧
          gb.binders.map Modules.isTypeId = gd.binders.map Modules.isTypeId) := by
  obtain ⟨gd, N, hd, hNb, hNd, nb, nd⟩ := generics_align h hb
  have kind : gb.kind = gd.kind := nb.symm.trans nd
  have mb : gb ∈ db.header.generics := List.mem_of_getElem? hb
  have md : gd ∈ dd.header.generics := List.mem_of_getElem? hd
  by_cases hk : gb.kind = "interface"
  · have hk' : gd.kind = "interface" := kind ▸ hk
    obtain ⟨bb, tb, qb, hqb⟩ := interface_param (generic_shape shb kb mb) hk
    obtain ⟨bd, td, qd, hqd⟩ := interface_param (generic_shape shd kd md) hk'
    obtain ⟨Nb, hNb', _, headb⟩ := normalize_interface (res := Modules.identity pr p m fb) hb bb tb hqb
    obtain ⟨Nd, hNd', _, headd⟩ := normalize_interface (res := Modules.identity pr p m fd) hd bd td hqd
    have eb : Nb = N := Option.some.inj (hNb'.symm.trans hNb)
    have ed : Nd = N := Option.some.inj (hNd'.symm.trans hNd)
    rw [eb] at headb
    rw [ed] at headd
    have ids : Modules.identity pr p m fb qb = Modules.identity pr p m fd qd :=
      Modules.NTok.ident.inj (Option.some.inj (headb.symm.trans headd))
    obtain ⟨ib, hib, lenb, patb⟩ := group_checked (sc := NameScope.of pr l3 p m fb db) cb mb hqb
    obtain ⟨id', hid, lend, patd⟩ := group_checked (sc := NameScope.of pr l3 p m fd dd) cd md hqd
    have hib' : groupInterface pr p m fb gb = some ib := hib
    have hid' : groupInterface pr p m fd gd = some id' := hid
    obtain ⟨qb', rb, hqb', resb, ikb⟩ := groupInterface_found hib'
    obtain ⟨qd', rd, hqd', resd, ikd⟩ := groupInterface_found hid'
    have e1 : qb' = qb := Option.some.inj (hqb'.symm.trans hqb)
    have e2 : qd' = qd := Option.some.inj (hqd'.symm.trans hqd)
    subst e1 e2
    obtain ⟨rr, dd'⟩ := resolve_agree once recb recd resb resd ids
    subst rr
    subst dd'
    have n_eq : gb.binders.length = gd.binders.length := by rw [lenb, lend]
    have pb := binder_pattern ib.header.generics gb.binders
      (lenb ▸ List.length_filter_le _ _) patb
    have pd := binder_pattern ib.header.generics gd.binders
      (lend ▸ List.length_filter_le _ _) patd
    have pat : gb.binders.map Modules.isTypeId = gd.binders.map Modules.isTypeId := by
      rw [pb, pd, n_eq]
    refine ⟨gd, hd, kind, ?_, fun _ => ?_⟩
    · have := filter_pattern _ _ pat
      simpa [constBinders, hk, hk'] using this
    · refine ⟨?_, pat⟩
      rw [groupScope_of (sc := NameScope.of pr l3 p m fb db) hqb resb ikb,
        groupScope_of (sc := NameScope.of pr l3 p m fd dd) hqd resd ikb]
      rfl
  · refine ⟨gd, hd, kind, ?_, fun h => absurd h hk⟩
    by_cases hc : gb.kind = "const" <;> simp [constBinders, ← kind, hk, hc]

theorem position_aligned {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {fb fd : FileId}
    {db dd : DeclView} (once : Modules.InventoryOnce p m) (recb : fb ∈ p.recordsOf m)
    (recd : fd ∈ p.recordsOf m)
    (cb : groupFaults (NameScope.of pr l3 p m fb db) db = [])
    (cd : groupFaults (NameScope.of pr l3 p m fd dd) dd = [])
    (kb : db.kind = .func) (kd : dd.kind = .func)
    (shb : SourceRecord.shape db = true) (shd : SourceRecord.shape dd = true)
    (h : Modules.normalize (Modules.identity pr p m fb) db.header =
      Modules.normalize (Modules.identity pr p m fd) dd.header)
    {i : Nat} {gb : Generic} (hb : db.header.generics[i]? = some gb) :
    ∃ gd, dd.header.generics[i]? = some gd ∧ gb.kind = gd.kind ∧
      (constBinders [gb]).length = (constBinders [gd]).length ∧
      (gb.kind = "interface" →
        groupScope (NameScope.of pr l3 p m fb db) gb = groupScope (NameScope.of pr l3 p m fd dd) gd) := by
  obtain ⟨gd, hd, kind, cnt, group⟩ := position_full once recb recd cb cd kb kd shb shd h hb
  exact ⟨gd, hd, kind, cnt, fun k => (group k).1⟩

/-! ## The group part -/

/-- One generic's contribution to `groupQuestions`. -/
def groupOne (sc : NameScope) (ρ : List CArg) (g : Generic) : List Modules.Rejection :=
  if g.kind != "interface" then [] else
  match groupScope sc g with
  | none => []
  | some (_, isc) =>
    let args := (constBinders [g]).map fun b => CArg.subst ρ (.param (constParamIndex sc.d b))
    localConstQuestions isc args

theorem groupQuestions_eq (sc : NameScope) (ρ : List CArg) :
    groupQuestions sc ρ = sc.d.header.generics.flatMap (groupOne sc ρ) := rfl

theorem groupOne_agree {sb sd : NameScope} {gb gd : Generic} {ρ : List CArg} (kind : gb.kind = gd.kind)
    (scope : gb.kind = "interface" → groupScope sb gb = groupScope sd gd)
    (args : gb.kind = "interface" →
      (constBinders [gb]).map (fun b => CArg.subst ρ (.param (constParamIndex sb.d b))) =
        (constBinders [gd]).map (fun b => CArg.subst ρ (.param (constParamIndex sd.d b))))
    (q : groupOne sd ρ gd = []) : groupOne sb ρ gb = [] := by
  by_cases hk : gb.kind = "interface"
  · have hk' : gd.kind = "interface" := kind ▸ hk
    have sc := scope hk
    have ar := args hk
    unfold groupOne at q ⊢
    simp only [hk, hk', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at q ⊢
    rw [sc]
    cases hs : groupScope sd gd with
    | none => rfl
    | some x =>
      obtain ⟨r, isc⟩ := x
      simp only [hs] at q ⊢
      rw [ar]
      exact q
  · unfold groupOne
    simp [hk]

theorem recordOf_decl {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls p m) : f ∈ p.recordsOf m := by
  obtain ⟨g, hg, e⟩ := List.mem_flatMap.mp h
  obtain ⟨d', _, e'⟩ := List.mem_map.mp e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, _⟩ := e'
  exact hg

theorem decl_of_decl {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls p m) : d ∈ (p.view f).decls := by
  obtain ⟨g, hg, e⟩ := List.mem_flatMap.mp h
  obtain ⟨d', hd', e'⟩ := List.mem_map.mp e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact hd'

/-- (g) The interface declaration's group introductions ask no question at a
literal vector at which the definition's ask none. -/
theorem interfaceGroupsQuiet : InterfaceGroupsQuiet := by
  intro pr l3 sel p u m f d dI pair ρ _ _ quiet
  have reports := (moduleReportSources pr l3 sel p u pair.pass m pair.unit).2
  have once := inventoryConditionsGiveOnce pr l3 p m reports.inventory
  have recD := recordOf_decl pair.defined
  have recB := recordOf_decl pair.declared
  have cleanD := (ArgumentExpansion.clean (reports.declarations f d pair.defined).arguments).groups
  have cleanB := (ArgumentExpansion.clean (reports.declarations m.interfaceFile dI pair.declared).arguments).groups
  have ndD := constBinders_nodup (local_faults_nil reports.inventory pair.defined)
  have ndB := constBinders_nodup (local_faults_nil reports.inventory pair.declared)
  have shD := pair.pass.source.shape f d (decl_of_decl pair.defined)
  have shB := pair.pass.source.shape m.interfaceFile dI (decl_of_decl pair.declared)
  have aligned : ∀ {i gb}, dI.header.generics[i]? = some gb → ∃ gd, d.header.generics[i]? = some gd ∧
      gb.kind = gd.kind ∧ (constBinders [gb]).length = (constBinders [gd]).length ∧
      (gb.kind = "interface" →
        groupScope (NameScope.of pr l3 p m m.interfaceFile dI) gb = groupScope (NameScope.of pr l3 p m f d) gd) :=
    fun hb => position_aligned once recB recD cleanB cleanD pair.declaredFunc pair.func shB shD pair.headers hb
  have lens : dI.header.generics.length = d.header.generics.length := generics_length pair.headers
  have agree : ∀ (k : Nat) (gb gd : Generic), dI.header.generics[k]? = some gb → d.header.generics[k]? = some gd →
      (constBinders [gb]).length = (constBinders [gd]).length := by
    intro k gb gd hb hd
    obtain ⟨gd', hd', _, cnt, _⟩ := aligned hb
    rw [hd] at hd'
    cases hd'
    exact cnt
  rw [groupQuestions_eq] at quiet ⊢
  rw [List.flatMap_eq_nil_iff] at quiet ⊢
  intro gb mb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mb
  have hi' : dI.header.generics[i]? = some gb := hi
  obtain ⟨gd, hd, kind, cnt, scope⟩ := aligned hi'
  have md : gd ∈ d.header.generics := List.mem_of_getElem? hd
  exact groupOne_agree (sb := NameScope.of pr l3 p m m.interfaceFile dI) (sd := NameScope.of pr l3 p m f d)
    kind scope (fun _ => args_agree ndB ndD hi' hd cnt (take_count lens agree i)) (quiet gd md)

end L3
end Kernel
