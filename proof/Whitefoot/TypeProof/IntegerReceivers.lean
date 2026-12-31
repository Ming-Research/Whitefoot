module

public import Whitefoot.TypeProof.FullTypes
public import Whitefoot.TypeProof.InputDeclReports
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.SelectedItems
public import Whitefoot.TypeProof.SelectedNames

/-! # The type of a const parameter

CONST-1 rejects a const parameter declared with a type other than an integer
type. A const argument is written for a const parameter of a declaration of
the unit, for a capacity or for a const parameter of a prelude function, so
in an accepted program each is read at an integer type. -/

@[expose] public section


namespace Kernel.L3.IntegerReceivers

open Modules (Params ModId FileId DeclView)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select}
  {u v : Modules.BoundUnit} {sc : NameScope} {ty : Ty} {name : String}

/-- A declaration of the unit, read in its own record. -/
structure Listed (pr : Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop where
  home : sc.m ∈ p.unitModules
  decl : (sc.f, sc.d) ∈ moduleDecls p sc.m
  source : sc = NameScope.of pr l3 p sc.m sc.f sc.d

theorem Listed.unit (h : Listed pr l3 p sc) (bound : Modules.boundUnit p = .ok v) :
    Selection.InUnit v sc := by
  obtain ⟨hm, hd, eq⟩ := h
  have same : sc.p = p := congrArg NameScope.p eq
  obtain ⟨file, hf, h⟩ := List.mem_flatMap.mp hd
  obtain ⟨decl, mem, pair⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  simp only [Modules.Program.unitModules, bound] at hm
  exact ⟨same ▸ bound, hm, same ▸ hf, same ▸ mem⟩

theorem Listed.of (h : Selection.InUnit v sc) (eq : sc = NameScope.of pr l3 p sc.m sc.f sc.d) :
    Listed pr l3 p sc := by
  have same : sc.p = p := congrArg NameScope.p eq
  have bound : Modules.boundUnit p = .ok v := same ▸ h.formed
  have file : sc.f ∈ p.recordsOf sc.m := same ▸ h.file
  have decl : sc.d ∈ (p.view sc.f).decls := same ▸ h.decl
  refine ⟨?_, List.mem_flatMap.mpr ⟨sc.f, file, List.mem_map.mpr ⟨sc.d, decl, rfl⟩⟩, eq⟩
  simp only [Modules.Program.unitModules, bound]
  exact h.home

/-- The scope of a declaration found from a unit declaration is read in the
same program. -/
private theorem source_of (h : Listed pr l3 p sc) {r : Modules.DeclRef} {d : DeclView} {dst : NameScope}
    (get : scopeOf sc r d = some dst) : dst = NameScope.of pr l3 p dst.m dst.f dst.d := by
  obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp get
  have ePr : sc.pr = pr := congrArg NameScope.pr h.source
  have eL3 : sc.l3 = l3 := congrArg NameScope.l3 h.source
  have eP : sc.p = p := congrArg NameScope.p h.source
  rw [ePr, eL3, eP]
  rfl

/-- The declared type of a const parameter of an accepted program. -/
theorem written (passed : ModulesPass pr l3 sel p u) (h : Listed pr l3 p sc) {g : Modules.Generic}
    (hg : g ∈ sc.d.header.generics) (kind : (g.kind == "const") = true) :
    (elabTy! sc none g.ty).intRange?.isSome = true := by
  have reports := (moduleReportSources pr l3 sel p u passed sc.m h.home).2
  have staged := reports.staged
  simp only [moduleStaged, ModuleChecks.staged, List.append_eq_nil_iff] at staged
  have per := staged.1.1.1.1
  rw [ModuleInput.perDecl_eq, List.flatMap_eq_nil_iff] at per
  have own := per (sc.f, sc.d) h.decl
  simp only [ModuleInput.declReports, List.append_eq_nil_iff] at own
  have clean := own.2
  have typing := (reports.declarations sc.f sc.d h.decl).typing
  rw [← h.source] at clean typing
  unfold constParamFaults at clean
  have one := List.flatMap_eq_nil_iff.mp clean g (List.mem_filter.mpr ⟨hg, kind⟩)
  have quiet : TypingState.NoReport (TCtx.of sc _) none sc.d.site g.ty :=
    (headerElabs typing).2.2.2 (sc.d.site, g.ty)
      (List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, kind⟩, rfl⟩))
  try dsimp only at one
  cases read : elabTy sc none sc.d.site g.ty with
  | error e =>
    cases e with
    | none => simp [read] at one
    | some r => exact (quiet r (by simp only [TCtx.of, formTy, read])).elim
  | ok t =>
    have at_ := elabTy_at_site read default
    simp only [elabTy!, at_]
    cases int : t.intRange?.isSome with
    | true => rfl
    | false => simp [read, int] at one

/-- Every const parameter of a unit declaration has an integer type, one an
interface introduction supplies included. -/
theorem param (passed : ModulesPass pr l3 sel p u) (h : Listed pr l3 p sc)
    (mem : XParam.c name ty ∈ expandParams sc sc.d.header.generics) : ty.intRange?.isSome = true := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  obtain ⟨hd, mem, e⟩ := List.mem_map.mp mem
  unfold paramHeads at mem
  obtain ⟨⟨i, g⟩, hg, h'⟩ := List.mem_flatMap.mp mem
  have hg := (List.of_mem_zip hg).2
  dsimp only at h'
  split at h'
  · cases src : groupScope sc g with
    | none =>
      rw [src] at h'
      obtain ⟨b, _, eq⟩ := List.mem_map.mp h'
      split at eq <;> subst eq <;> cases e
      rfl
    | some pair =>
      obtain ⟨r, dst⟩ := pair
      have unit := (h.unit bound).member hg src
      have other : Listed pr l3 p dst := by
        refine .of unit ?_
        unfold groupScope at src
        split at src
        · split at src
          · split at src
            · obtain ⟨dst', get, eq⟩ := Option.map_eq_some_iff.mp src
              cases eq
              exact source_of h get
            · cases src
          · cases src
        · cases src
      rw [src] at h'
      rcases List.mem_append.mp h' with binder | member
      · obtain ⟨⟨j, b⟩, _, eq⟩ := List.mem_map.mp binder
        dsimp only at eq
        cases atIndex : dst.d.header.generics[j]? with
        | none =>
          simp only [atIndex] at eq
          split at eq <;> subst eq <;> cases e
          rfl
        | some x =>
          simp only [atIndex] at eq
          split at eq
          · subst eq
            cases e
          · split at eq <;> subst eq <;> cases e
            · exact written passed other (List.mem_iff_getElem?.mpr ⟨j, atIndex⟩) (by assumption)
            · rfl
      · obtain ⟨⟨_, _⟩, _, eq⟩ := List.mem_map.mp member
        subst eq
        cases e
  · split at h'
    · rename_i kind
      obtain rfl := List.mem_singleton.mp h'
      cases e
      exact written passed h hg kind
    · split at h' <;> (obtain rfl := List.mem_singleton.mp h'; cases e)

def preludeIntegers (n : String) (sig : Modules.Sig) : Bool :=
  (expandParams (preludeScope n sig) sig.generics).all fun
    | .c _ ty => ty.intRange?.isSome
    | _ => true

private theorem prelude_integers :
    (Prelude.functions.all fun f => preludeIntegers f.name f.header) = true := by
  decide +kernel

/-- A const argument of an accepted program is written for a parameter of an
integer type. -/
theorem receives (passed : ModulesPass pr l3 sel p u) (h : Listed pr l3 p sc) {dom : Modules.Domain}
    {q : Modules.Path} (path : q ∈ sc.d.paths) {j : Nat} (receiver : ReceivesConst sc dom q j ty) :
    ty.intRange?.isSome = true := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  unfold ReceivesConst at receiver
  split at receiver
  · rename_i r d target
    obtain ⟨dst, name, scope, entry⟩ := receiver
    have home := (h.unit bound).path path target
    have unit : Selection.InUnit v dst :=
      (h.unit bound).scope (r := r) (by cases r <;> exact home) scope
    exact param passed (.of unit (source_of h scope)) (name := name) (by
      obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
      exact List.mem_of_getElem? entry)
  · rename_i n _ target
    split at receiver
    · obtain ⟨_, _, _, _, rfl⟩ := receiver
      rfl
    · obtain ⟨sig, name, get, entry⟩ := receiver
      change Prelude.signature n = some sig at get
      unfold Prelude.signature Prelude.function? at get
      obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp get
      have named : f.name = n := by simpa using List.find?_some found
      subst named
      have all := List.all_eq_true.mp prelude_integers f (List.mem_of_find?_eq_some found)
      exact List.all_eq_true.mp all _ (List.mem_of_getElem? entry)
  all_goals cases receiver

/-- The same for a written const argument, whose application names its head
among the declaration's own paths. -/
theorem supplied (passed : ModulesPass pr l3 sel p u) (h : Listed pr l3 p sc) {slot : ConstSlot}
    (use : WrittenConst sc slot ty) : ty.intRange?.isSome = true := by
  obtain ⟨_, pt, s, dom, q, items, app, _, _, receiver⟩ := use
  refine receives passed h ?_ receiver
  obtain ⟨w, pre, rest, tail, root, _, _, head⟩ := app
  have mem := List.mem_of_getElem? root
  rcases head with ⟨_, eq⟩ | ⟨_, eq, _⟩
  · exact Selection.written_root_path mem (t := .fnArg q items.length) (by simp [eq]) rfl
  · exact Selection.written_root_path mem (t := .name q items.length) (by simp [eq]) rfl

end Kernel.L3.IntegerReceivers
