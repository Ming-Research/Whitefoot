module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.Sources
public import Whitefoot.TypeProof.Calls
public import Whitefoot.TypeProof.Names
public import Whitefoot.TypeProof.ConstSources

/-! # A defined function's interface declaration and its definition (#1554)

Under MOD-15 a defined function's interface declaration, which callers
read, asks no failed const question at a literal vector at which its
definition asks none (`BoundaryConstsQuiet`). This file locates the two
declarations (`boundaryPair`) and derives the statement from two of the
pair, the cover of its local questions' slots and its group part
(`boundaryConstsQuiet_of`). `interfaceSlotsCovered` of `BoundarySlots.lean`
proves the cover, `interfaceGroupsQuiet` of `BoundaryGroups.lean` the group
part, and `BoundaryTypes.lean` composes them. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Rejection)

variable {pr : Params} {l3 : L3Params} {p : Program}

/-! ## Locating the pair -/

private theorem mem_insertBy {α : Type} {lt : α → α → Bool} {x a : α} {ys : List α}
    (h : x ∈ Modules.insertBy lt a ys) : x = a ∨ x ∈ ys := by
  induction ys with
  | nil => simpa [Modules.insertBy] using h
  | cons y ys ih =>
    simp only [Modules.insertBy] at h
    split at h
    · rcases List.mem_cons.mp h with eq | tail
      · rw [eq]
        exact .inr List.mem_cons_self
      · rcases ih tail with eq | inner
        · exact .inl eq
        · exact .inr (List.mem_cons_of_mem _ inner)
    · rcases List.mem_cons.mp h with eq | tail
      · exact .inl eq
      · exact .inr tail

private theorem mem_sortBy {α : Type} {lt : α → α → Bool} {x : α} {l : List α}
    (h : x ∈ Modules.sortBy lt l) : x ∈ l := by
  induction l with
  | nil => simp [Modules.sortBy] at h
  | cons a l ih =>
    simp only [Modules.sortBy, List.foldr_cons] at h
    rcases mem_insertBy h with eq | rest
    · rw [eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih rest)

/-- A registered module's one interface record is `module.wfm`. -/
private theorem interfaceRecord {m : ModId} {f : FileId} (graph : p.isBundleModule m = false)
    (hf : f ∈ p.recordsOf m) (iface : Modules.isInterface f = true) : f = m.interfaceFile := by
  simp only [Modules.Program.recordsOf, graph, Bool.false_eq_true, ↓reduceIte] at hf
  rcases List.mem_append.mp hf with first | impl
  · split at first
    · exact List.mem_singleton.mp first
    · cases first
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp impl
    have wf := (List.mem_filter.mp (mem_sortBy hn)).2
    have name : n = "module.wfm" := by simpa [Modules.isInterface] using iface
    rw [name] at wf
    exact absurd wf (by decide +kernel)

private theorem moduleDecls_mem {m : ModId} {f : FileId} {d : DeclView} (h : (f, d) ∈ moduleDecls p m) :
    f ∈ p.recordsOf m ∧ d ∈ (p.view f).decls := by
  obtain ⟨g, hg, inner⟩ := List.mem_flatMap.mp h
  obtain ⟨e, he, eq⟩ := List.mem_map.mp inner
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨hg, he⟩

private theorem func_kind {k : Modules.DeclKind} (h : (k == .func) = true) : k = .func := by
  cases k <;> first | rfl | cases h

/-- MOD-7 holds of the source records of an accepted unit's module. -/
private theorem moduleForms {sel : Modules.Select} {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u)
    {m : ModId} (hm : m ∈ p.unitModules) : Modules.mod7 p m = [] := by
  have reports := moduleReportSources pr l3 sel p u pass
  have all := cleanJudgments (u := u) pass.raw.selects pass.raw.verdict m (reports m hm).1
  have forms : Modules.mod7 (p.typed pr l3) m = [] :=
    all Modules.mod7Judgment (List.mem_append_left _ (by simp [Modules.chapter5Judgments]))
  rwa [← ReportModules.mod7, roundTrip pr l3 p pass.source] at forms

/-- An interface record's function item writes no body [MOD-7]. -/
private theorem interfaceBodiless {m : ModId} {fi : FileId} {dI : DeclView}
    (forms : Modules.mod7 p m = []) (hf : fi ∈ p.recordsOf m) (iface : p.isInterfaceOf m fi = true)
    (hd : dI ∈ (p.view fi).decls) (func : dI.kind = .func) : dI.body = false := by
  have quiet := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp forms fi hf) dI
    (List.mem_filter.mpr ⟨hd, by rw [func]; rfl⟩)
  simp only [iface, ↓reduceIte] at quiet
  cases h : dI.body
  · rfl
  · simp [h] at quiet

/-- MOD-15 compares an interface declaration with the definition
`definitionOf` finds, its first: it reports every later one. -/
private theorem definitionHeader {m n : ModId} {f : FileId} {d dI : DeclView}
    (graph : p.isBundleModule m = false) (clean : Modules.mod15 pr p m = [])
    (listed : dI ∈ (p.view m.interfaceFile).decls) (func : dI.kind = .func)
    (found : Modules.definitionOf p (.decl m dI.name) = some (n, f, d)) :
    Modules.normalize (Modules.identity pr p m m.interfaceFile) dI.header =
      Modules.normalize (Modules.identity pr p m f) d.header := by
  obtain ⟨_, hf, hd, name, kind, body⟩ := definitionRecord found
  let defs := (p.implRecords m).flatMap fun file =>
    ((p.view file).decls.filter fun x => x.kind == .func && x.body).map (file, ·)
  have member : (f, d) ∈ defs.filter (·.2.name == dI.name) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩⟩, ?_⟩
    · rw [kind, body]
      rfl
    · exact beq_iff_eq.mpr name
  simp only [Modules.mod15, graph, Bool.false_eq_true, ↓reduceIte] at clean
  have checked := List.flatMap_eq_nil_iff.mp clean dI (List.mem_filter.mpr ⟨listed, by rw [func]; rfl⟩)
  cases bodies : defs.filter (·.2.name == dI.name) with
  | nil =>
    rw [bodies] at member
    contradiction
  | cons first more =>
    rw [bodies] at member
    unfold defs at bodies
    simp only [bodies] at checked
    obtain ⟨same, rest⟩ := List.append_eq_nil_iff.mp checked
    obtain rfl := List.map_eq_nil_iff.mp rest
    have firstEq := List.mem_singleton.mp member
    subst first
    split at same
    · rename_i agree
      exact of_decide_eq_true agree
    · contradiction

/-- (a) The scope a caller reads for a defined function and the scope of
its definition: one declaration, or the module's interface declaration,
which writes no body, and the definition MOD-15 compares with it. -/
theorem boundaryPair {sel : Modules.Select} {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u)
    (clean : ∀ m ∈ p.unitModules, Modules.mod15 pr p m = [])
    {r : DeclRef} {sc sb : NameScope} (scope : ScopeOf pr l3 p r sc) (defined : Defined pr l3 p r sc)
    (hb : boundaryScope pr l3 p r = some sb) :
    ∃ m ∈ p.unitModules, ∃ f d fi dI, sc = NameScope.of pr l3 p m f d ∧ sb = NameScope.of pr l3 p m fi dI ∧
      (f, d) ∈ moduleDecls p m ∧ (fi, dI) ∈ moduleDecls p m ∧ d.kind = .func ∧ d.body = true ∧
      dI.kind = .func ∧ dI.name = d.name ∧
      ((fi, dI) = (f, d) ∨
        (fi = m.interfaceFile ∧ p.isBundleModule m = false ∧ dI.body = false ∧
          Modules.normalize (Modules.identity pr p m fi) dI.header =
            Modules.normalize (Modules.identity pr p m f) d.header)) := by
  obtain ⟨m, hm, f₀, d₀, _, _, rfl, -⟩ := scope
  obtain ⟨n, f, d, found, rfl⟩ := defined
  obtain ⟨nm, hf, hd, name, kind, body⟩ := definitionRecord found
  cases nm
  have hb' : ((Modules.inventory p m).find? fun x => x.2.name == d₀.name && x.2.kind == .func).bind
      (fun x => some (NameScope.of pr l3 p m x.1 x.2)) = some sb := hb
  cases hfind : (Modules.inventory p m).find? (fun x => x.2.name == d₀.name && x.2.kind == .func) with
  | none =>
    rw [hfind] at hb'
    cases hb'
  | some x =>
    rw [hfind] at hb'
    obtain ⟨fi, dI⟩ := x
    have sbEq : sb = NameScope.of pr l3 p m fi dI := (Option.some.inj hb').symm
    have listedB := List.mem_of_find?_eq_some hfind
    have props := List.find?_some hfind
    simp only [Bool.and_eq_true] at props
    have nameB : dI.name = d₀.name := beq_iff_eq.mp props.1
    have kindB : dI.kind = .func := func_kind props.2
    have inv := (inventorySources.2 pr l3 sel p u pass).2.2.2 m hm
    have once := inventoryConditionsGiveOnce pr l3 p m inv.1
    have memD : (f, d) ∈ moduleDecls p m :=
      List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
    have memB : (fi, dI) ∈ moduleDecls p m := by
      have filtered := listedB
      unfold Modules.inventory at filtered
      exact (List.mem_filter.mp filtered).1
    refine ⟨m, hm, f, d, fi, dI, rfl, sbEq, memD, memB, kind, body, kindB, nameB.trans name.symm, ?_⟩
    by_cases side : Modules.isInterface fi = true ∧ p.isBundleModule m = false
    · obtain ⟨iface, graph⟩ := side
      obtain ⟨fiRec, hdI⟩ := moduleDecls_mem memB
      have fiEq := interfaceRecord graph fiRec iface
      subst fiEq
      have bodyless := interfaceBodiless (moduleForms pass hm) fiRec
        (by simp [Modules.Program.isInterfaceOf, iface, graph]) hdI kindB
      refine .inr ⟨rfl, graph, bodyless, ?_⟩
      have found' : Modules.definitionOf p (.decl m dI.name) = some (m, f, d) := by
        rw [nameB]
        exact found
      exact definitionHeader graph (clean m hm) hdI kindB found'
    · left
      have dInv : (f, d) ∈ Modules.inventory p m := by
        apply List.mem_filter.mpr
        refine ⟨memD, ?_⟩
        show (Modules.isInterface f || p.isBundleModule m || d.kind != .func ||
          !(((moduleDecls p m).filter fun x =>
              Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func).any
            fun y => y.2.name == d.name)) = true
        cases hdecl : ((moduleDecls p m).filter fun x =>
            Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func).any fun y => y.2.name == d.name
        · simp
        · exfalso
          obtain ⟨y, hy, yname⟩ := List.any_eq_true.mp hdecl
          obtain ⟨ymem, yprops⟩ := List.mem_filter.mp hy
          simp only [Bool.and_eq_true] at yprops
          obtain ⟨⟨yiface, ygraph⟩, ykind⟩ := yprops
          have graph : p.isBundleModule m = false := by simpa using ygraph
          have yInv : y ∈ Modules.inventory p m := by
            apply List.mem_filter.mpr
            refine ⟨ymem, ?_⟩
            simp [yiface]
          have nameEq : y.2.name = dI.name := by rw [beq_iff_eq.mp yname, nameB, name]
          have domEq : y.2.kind.domain = dI.kind.domain := by rw [func_kind ykind, kindB]
          have same := once y yInv (fi, dI) listedB nameEq domEq
          subst same
          exact side ⟨yiface, graph⟩
      have nameEq : dI.name = d.name := nameB.trans name.symm
      have domEq : dI.kind.domain = d.kind.domain := by rw [kindB, kind]
      exact once (fi, dI) listedB (f, d) dInv nameEq domEq

/-- A module has one body of a name. TYPE-6 rejects a second one the
inventory lists, and MOD-15 a second definition of an interface function. -/
theorem bodyOnce {sel : Modules.Select} {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u)
    {m : ModId} {f g : FileId} {d e : DeclView} (hm : m ∈ p.unitModules)
    (hf : f ∈ p.implRecords m) (hg : g ∈ p.implRecords m)
    (hd : d ∈ (p.view f).decls) (he : e ∈ (p.view g).decls)
    (kd : d.kind = .func) (ke : e.kind = .func) (bd : d.body = true) (be : e.body = true)
    (name : d.name = e.name) : (f, d) = (g, e) := by
  have inv := (inventorySources.2 pr l3 sel p u pass).2.2.2 m hm
  have listed {h : FileId} {x : DeclView} (hh : h ∈ p.implRecords m) (hx : x ∈ (p.view h).decls) :
      (h, x) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨h, (List.mem_filter.mp hh).1, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  cases declared : ((moduleDecls p m).filter fun x =>
      Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func).any fun y => y.2.name == d.name with
  | false =>
    have kept {h : FileId} {x : DeclView} (mem : (h, x) ∈ moduleDecls p m) (same : x.name = d.name) :
        (h, x) ∈ Modules.inventory p m := by
      refine List.mem_filter.mpr ⟨mem, ?_⟩
      show (Modules.isInterface h || p.isBundleModule m || x.kind != .func ||
        !(((moduleDecls p m).filter fun x =>
            Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func).any
          fun y => y.2.name == x.name)) = true
      rw [same, declared]
      simp
    exact inventoryConditionsGiveOnce pr l3 p m inv.1 _ (kept (listed hf hd) rfl) _
      (kept (listed hg he) name.symm) name (by rw [kd, ke])
  | true =>
    obtain ⟨⟨file, dI⟩, hy, yname⟩ := List.any_eq_true.mp declared
    obtain ⟨ymem, yprops⟩ := List.mem_filter.mp hy
    simp only [Bool.and_eq_true] at yprops
    obtain ⟨⟨iface, ygraph⟩, ykind⟩ := yprops
    have graph : p.isBundleModule m = false := by simpa using ygraph
    have named : dI.name = d.name := beq_iff_eq.mp yname
    obtain ⟨home, hdI⟩ := moduleDecls_mem ymem
    have fileEq := interfaceRecord graph home iface
    subst fileEq
    have clean := inv.2.1
    let defs := (p.implRecords m).flatMap fun file =>
      ((p.view file).decls.filter fun x => x.kind == .func && x.body).map (file, ·)
    have member {h : FileId} {x : DeclView} (hh : h ∈ p.implRecords m) (hx : x ∈ (p.view h).decls)
        (kind : x.kind = .func) (body : x.body = true) (same : x.name = dI.name) :
        (h, x) ∈ defs.filter (·.2.name == dI.name) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩⟩, ?_⟩
      · rw [kind, body]
        rfl
      · exact beq_iff_eq.mpr same
    have one := member hf hd kd bd named.symm
    have two := member hg he ke be (name.symm.trans named.symm)
    simp only [Modules.mod15, graph, Bool.false_eq_true, ↓reduceIte] at clean
    have checked := List.flatMap_eq_nil_iff.mp clean dI (List.mem_filter.mpr ⟨hdI, ykind⟩)
    cases bodies : defs.filter (·.2.name == dI.name) with
    | nil =>
      rw [bodies] at one
      contradiction
    | cons first more =>
      rw [bodies] at one two
      unfold defs at bodies
      simp only [bodies] at checked
      obtain ⟨_, rest⟩ := List.append_eq_nil_iff.mp checked
      obtain rfl := List.map_eq_nil_iff.mp rest
      exact (List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm

/-- So each body is the definition of its name. -/
theorem definitionOfBody {sel : Modules.Select} {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u)
    {m : ModId} {f : FileId} {d : DeclView} (hm : m ∈ p.unitModules) (hf : f ∈ p.implRecords m)
    (hd : d ∈ (p.view f).decls) (kind : d.kind = .func) (body : d.body = true) :
    Modules.definitionOf p (.decl m d.name) = some (m, f, d) := by
  cases found : Modules.definitionOf p (.decl m d.name) with
  | none =>
    rw [Modules.definitionOf] at found
    have absent := List.find?_eq_none.mp
      (Option.map_eq_none_iff.mp (List.findSome?_eq_none_iff.mp found f hf)) d hd
    have hit : (d.name == d.name && d.kind == .func && d.body) = true := by
      rw [beq_self_eq_true d.name, kind, body]
      rfl
    exact (absent hit).elim
  | some x =>
    obtain ⟨n, g, e⟩ := x
    obtain ⟨rfl, hg, he, name, ke, be⟩ := definitionRecord found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (bodyOnce pass hm hf hg hd he kind ke body be name.symm)
    rfl

/-! ## (d) Decoding a normalized stream -/

/-- Two lists related element by element. -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} : R a b → Pointwise R l₁ l₂ →
      Pointwise R (a :: l₁) (b :: l₂)

/-- Two lists whose images concatenate to one stream correspond element by
element, when every image is nonempty, every list's stream is one that may
follow an image, and an image followed by such a stream equals another
image followed by such a stream only where the two images are equal. -/
theorem pointwise_of_flatMap {α β γ : Type} {f : α → List γ} {g : β → List γ} (follows : List γ → Prop)
    (startF : ∀ l : List α, follows (l.flatMap f)) (startG : ∀ l : List β, follows (l.flatMap g))
    (cut : ∀ a b r s, follows r → follows s → f a ++ r = g b ++ s → f a = g b)
    (nonemptyF : ∀ a, f a ≠ []) (nonemptyG : ∀ b, g b ≠ []) :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.flatMap f = l₂.flatMap g → Pointwise (fun a b => f a = g b) l₁ l₂
  | [], [], _ => .nil
  | [], b :: _, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (nonemptyG b)
  | a :: _, [], h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (nonemptyF a)
  | a :: l₁, b :: l₂, h => by
    simp only [List.flatMap_cons] at h
    have head := cut a b _ _ (startF l₁) (startG l₂) h
    rw [head] at h
    exact .cons head (pointwise_of_flatMap follows startF startG cut nonemptyF nonemptyG (List.append_cancel_left h))

/-! ## (e) The reports of an accepted module -/

/-- (e) In an accepted unit, a const argument's name at a root token of a
module's declaration finds what it names: a failed lookup would be a
staged report of the module [CONST-1]. -/
theorem constNameFound {sel : Modules.Select} {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u)
    {m : ModId} (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m)
    {root tok : Nat} {pt : Point} {w : Modules.TyW} {s : Modules.Site} {c : Modules.ConstW}
    (hroot : d.constRoots[root]? = some (pt, w, s)) (htok : w[tok]? = some (.const c))
    {n : String} {site : Modules.Site}
    (named : (c.left = .name n ∧ site = (d.sitesAt root tok s).left.getD (d.sitesAt root tok s).argument) ∨
      (∃ op mode, c.op = some (op, mode, .name n) ∧
        site = (d.sitesAt root tok s).right.getD (d.sitesAt root tok s).argument)) :
    ∃ x, lookup (NameScope.of pr l3 p m f d) (constNameUse n pt site) = .ok x := by
  have lookups := (constArgumentSources pr l3 p m hm f d hd).1
  rw [(moduleReportSources pr l3 sel p u pass m hm).2.staged] at lookups
  cases h : lookup (NameScope.of pr l3 p m f d) (constNameUse n pt site) with
  | ok x => exact ⟨x, rfl⟩
  | error miss =>
    obtain ⟨_, _, mem⟩ := lookups root tok pt w s c hroot htok n site named miss h
    cases mem

/-! ## The questions of one slot -/

/-- The question `localConstQuestions` asks of one slot at `ρ`. -/
def slotQuestion (ρ : List CArg) (slot : ConstSlot) : Option Rejection :=
  let c := slot.value
  let site := slot.sites.argument
  if (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic slot.source slot.point site) then
    (elabConst slot.source slot.point site c).toOption.bind fun a =>
      if a.inputsReady ρ then
        (const4Fault slot.source slot.point site slot.receiver c (a.subst ρ)).map fun bad =>
          { bad with site := slot.sites.instanceSite.getD site }
      else none
  else none

theorem localConstQuestions_eq (sc : NameScope) (ρ : List CArg) :
    localConstQuestions sc ρ = (sc.d.constSlots sc).filterMap (slotQuestion ρ) := rfl

/-- A scope asks no local question when each slot of it that asks one has
a slot of a quiet scope that asks one too. -/
theorem localQuiet_of_cover {sb sc : NameScope} {ρ : List CArg}
    (cover : ∀ b ∈ sb.d.constSlots sb, (slotQuestion ρ b).isSome = true →
      ∃ c ∈ sc.d.constSlots sc, (slotQuestion ρ c).isSome = true)
    (quiet : localConstQuestions sc ρ = []) : localConstQuestions sb ρ = [] := by
  rw [localConstQuestions_eq] at quiet ⊢
  apply List.filterMap_eq_nil_iff.mpr
  intro b hb
  cases h : slotQuestion ρ b with
  | none => rfl
  | some r =>
    obtain ⟨c, hc, fires⟩ := cover b hb (by rw [h]; rfl)
    rw [List.filterMap_eq_nil_iff.mp quiet c hc] at fires
    cases fires


/-- The group part of `constQuestions`: each group introduction's interface
asked at the values of its const binders. -/
def groupQuestions (sc : NameScope) (ρ : List CArg) : List Rejection :=
  sc.d.header.generics.flatMap fun g =>
    if g.kind != "interface" then [] else
    match groupScope sc g with
    | none => []
    | some (_, isc) =>
      let args := (constBinders [g]).map fun b => CArg.subst ρ (.param (constParamIndex sc.d b))
      localConstQuestions isc args

theorem constQuestions_eq (sc : NameScope) (ρ : List CArg) :
    constQuestions sc ρ = localConstQuestions sc ρ ++ groupQuestions sc ρ := rfl

/-! ## The interface declaration and its definition -/

/-- A defined function's interface declaration `dI`, which `module.wfm`
writes without a body, and the definition `d` that MOD-15 compares with it,
in an accepted unit. -/
structure InterfacePair (pr : Params) (l3 : L3Params) (sel : Modules.Select) (p : Program)
    (u : Modules.BoundUnit) (m : ModId) (f : FileId) (d dI : DeclView) : Prop where
  pass : ModulesPass pr l3 sel p u
  unit : m ∈ p.unitModules
  defined : (f, d) ∈ moduleDecls p m
  declared : (m.interfaceFile, dI) ∈ moduleDecls p m
  func : d.kind = .func
  body : d.body = true
  declaredFunc : dI.kind = .func
  named : dI.name = d.name
  graph : p.isBundleModule m = false
  bodyless : dI.body = false
  headers : Modules.normalize (Modules.identity pr p m m.interfaceFile) dI.header =
    Modules.normalize (Modules.identity pr p m f) d.header

/-- (f) Each slot of the interface declaration that asks a question at a
literal vector of the definition's length has a slot of the definition that
asks one. `rootsCorrespond` and `takeItems_rel` of `BoundaryRoots.lean`
relate the two declarations' written types token by token and item by item,
`BoundaryScopes.lean` gives related tokens one meaning in the two scopes, and
`interfaceSlotsCovered` of `BoundarySlots.lean` walks their slots together. -/
def InterfaceSlotsCovered : Prop :=
  ∀ pr l3 sel p u m f d dI, InterfacePair pr l3 sel p u m f d dI →
    ∀ ρ : List CArg, ρ.length = (constBinders d.header.generics).length → (∀ c ∈ ρ, ∃ n, c = .lit n) →
      let sb := NameScope.of pr l3 p m m.interfaceFile dI
      let sc := NameScope.of pr l3 p m f d
      ∀ b ∈ sb.d.constSlots sb, (slotQuestion ρ b).isSome = true →
        ∃ c ∈ sc.d.constSlots sc, (slotQuestion ρ c).isSome = true

/-- (g) The interface declaration's group introductions ask no question at a
literal vector at which the definition's ask none. -/
def InterfaceGroupsQuiet : Prop :=
  ∀ pr l3 sel p u m f d dI, InterfacePair pr l3 sel p u m f d dI →
    ∀ ρ : List CArg, ρ.length = (constBinders d.header.generics).length → (∀ c ∈ ρ, ∃ n, c = .lit n) →
      groupQuestions (NameScope.of pr l3 p m f d) ρ = [] →
        groupQuestions (NameScope.of pr l3 p m m.interfaceFile dI) ρ = []

end L3

/-- #1554. Under MOD-15 a defined function's interface declaration asks no
failed const question at a literal vector at which its definition asks
none, given the slot cover and the group part of an interface pair. -/
theorem boundaryConstsQuiet_of (cover : L3.InterfaceSlotsCovered) (groups : L3.InterfaceGroupsQuiet) :
    BoundaryConstsQuiet := by
  intro pr l3 sel p u pass clean r sc sb scope defined hb ρ len lits quiet
  obtain ⟨m, hm, f, d, fi, dI, rfl, rfl, memD, memB, kind, body, kindB, named, pair⟩ :=
    L3.boundaryPair pass clean scope defined hb
  rcases pair with same | ⟨rfl, graph, bodyless, headers⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact quiet
  · have both : L3.InterfacePair pr l3 sel p u m f d dI :=
      ⟨pass, hm, memD, memB, kind, body, kindB, named, graph, bodyless, headers⟩
    rw [L3.constQuestions_eq] at quiet ⊢
    obtain ⟨localQ, groupQ⟩ := List.append_eq_nil_iff.mp quiet
    have localB := L3.localQuiet_of_cover (cover pr l3 sel p u m f d dI both ρ len lits) localQ
    have groupB := groups pr l3 sel p u m f d dI both ρ len lits groupQ
    rw [localB, groupB]
    all_goals rfl

end Kernel
