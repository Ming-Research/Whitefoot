import Whitefoot.TypeProof.Finite
import Whitefoot.TypeProof.Subst
import Whitefoot.Chapter6Statements
import Whitefoot.Modules.Selection

/-! # Finiteness of owned part types

A step from a nominal commutes with substitution. A path can also
reach a type parameter and then continue inside its actual argument.
-/

namespace Kernel.L3

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {t u : Ty}

namespace PartTypes

private def Fields (p : PartsCell) : Prop := p = .fieldsOwned ∨ p = .payloadFieldsOwned

private theorem named_not_fields {r : TypeRow} (h : namedRow id [] = some r) :
    ¬ Fields r.parts := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;> unfold Fields <;> decide

/-- Only a runtime capacity can be absent. Such a row selects no fields. -/
private theorem field_domain (decls : Declarations inv) (arity : Arity inv id ts cs fs)
    (cell : Fields (rowOf inv (.named id ts cs fs)).parts) :
    ∃ d, inv.find? id = some d ∧ ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped ts.length cs.length f.ty := by
  obtain ⟨d, hd, types, hc⟩ := arity
  rcases hc with consts | ⟨rfl, r, s, hr, _⟩
  · refine ⟨d, hd, ?_⟩
    rw [types, consts]
    exact decls.2.2.2 id d (find_mem hd)
  · rw [rowOf, hr] at cell
    exact (named_not_fields hr cell).elim

theorem step_cases (edge : u ∈ ownedStepTys inv (.named id ts cs fs)) :
    (Fields (rowOf inv (.named id ts cs fs)).parts ∧
      u ∈ declFieldTys inv (.named id ts cs fs) ts cs fs) ∨
    u ∈ ts ∨ ∃ v ∈ ts, u = v.option := by
  rw [ownedStepTys] at edge
  cases e : (rowOf inv (.named id ts cs fs)).parts <;> rw [e, partsStepTys] at edge
  case fieldsOwned => exact .inl ⟨.inl rfl, edge⟩
  case payloadFieldsOwned => exact .inl ⟨.inr rfl, edge⟩
  case elementsOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case contentOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case entriesOwned =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp edge
    exact .inr (.inr ⟨v, List.mem_of_mem_take hv, rfl⟩)
  all_goals cases edge

private theorem option_arity (program : ProgramInventory inv) (x : Ty) :
    Arity inv (.prelude "Option") [x] [] := by
  obtain ⟨own, eq⟩ := program
  let d : Decl :=
    { kind := .enum, tparams := [.none],
      variants := [{ name := "None" }, { name := "Some", fields := [{ name := "value", ty := .param 0 }] }] }
  refine ⟨d, ?_, rfl, .inl rfl⟩
  unfold Inventory.find?
  rw [eq]
  rfl

variable {n c : Nat}

private theorem step_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (edge : u ∈ ownedStepTys inv t) :
    Applied inv u ∧ Scoped n c u := by
  cases t with
  | named i us ds gs =>
    obtain ⟨arity, args⟩ := applied_named.mp ok.1
    obtain ⟨types, consts⟩ := scoped_named.mp ok.2
    rcases step_cases edge with ⟨cell, field⟩ | mem | ⟨v, hv, rfl⟩
    · obtain ⟨d, hd, fields⟩ := field_domain decls arity cell
      simp only [declFieldTys, Inventory.declOf, hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      exact ⟨(fields f hf).1.subst args ds, (fields f hf).2.subst types consts⟩
    · exact ⟨args _ mem, types _ mem⟩
    · exact ⟨applied_named.mpr ⟨option_arity decls.1 v, by simpa using args v hv⟩,
        scoped_named.mpr ⟨by simpa using types v hv, by simp⟩⟩
  | _ => cases edge

theorem ownedPart_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (path : OwnedPart inv t u) :
    Applied inv u ∧ Scoped n c u := by
  unfold OwnedPart at path
  induction path with
  | refl => exact ok
  | step _ _ _ edge _ ih => exact ih (step_applied decls ok edge)

/-- Only the fields case needs scope. All other nonempty cells take a
prefix of the type arguments, possibly wrapping its elements in Option. -/
theorem ownedStep_subst (decls : Declarations inv) (ok : Applied inv (.named id ts cs fs))
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    ownedStepTys inv ((Ty.named id ts cs fs).subst σ ρ φ) =
      (ownedStepTys inv (.named id ts cs fs)).map (Ty.subst σ ρ φ) := by
  have row : rowOf inv (.named id (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ)) (FnTy.substList σ ρ φ fs)) =
      rowOf inv (.named id ts cs fs) := by simp only [rowOf, namedRow_map]
  have fields (cell : Fields (rowOf inv (.named id ts cs fs)).parts) :
      declFieldTys inv (.named id (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ)) (FnTy.substList σ ρ φ fs))
          (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ)) =
        (declFieldTys inv (.named id ts cs fs) ts cs fs).map (Ty.subst σ ρ φ) := by
    obtain ⟨d, hd, domain⟩ := field_domain decls (applied_named.mp ok).1 cell
    simp only [declFieldTys, Inventory.declOf, hd, List.map_map]
    exact List.map_congr_left fun f hf => (subst_comp σ ρ φ (domain f hf).2).symm
  simp only [Ty.subst, substList_eq_map, ownedStepTys, row]
  cases e : (rowOf inv (.named id ts cs fs)).parts
  case fieldsOwned => exact fields (.inl e)
  case payloadFieldsOwned => exact fields (.inr e)
  all_goals cases ts <;> rfl

theorem ownedPart_subst (decls : Declarations inv) (ok : Applied inv t ∧ Scoped n c t)
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (path : OwnedPart inv (t.subst σ ρ φ) u) :
    ∃ v, OwnedPart inv t v ∧ (u = v.subst σ ρ φ ∨
      ∃ j, v = .param j ∧ OwnedPart inv (σ.getD j (.param j)) u) := by
  unfold OwnedPart at path
  generalize eq : Ty.subst σ ρ φ t = start at path
  induction path generalizing t with
  | refl => exact ⟨t, Reach.refl _, .inl eq.symm⟩
  | step x y z edge rest ih =>
    subst x
    cases t with
    | param j =>
      exact ⟨_, Reach.refl _, .inr ⟨j, rfl, Reach.step _ _ _ edge rest⟩⟩
    | named i us ds gs =>
      rw [ownedStep_subst decls ok.1] at edge
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp edge
      obtain ⟨w, hw, choice⟩ := ih (step_applied decls ok hv) ev
      exact ⟨w, Reach.step _ _ _ hv hw, choice⟩
    | _ => simp [Ty.subst, ownedStepTys] at edge

/-! ## Fixed declarations and finite covers -/

theorem option_step (program : ProgramInventory inv) (t : Ty) :
    ownedStepTys inv t.option = [t] := by
  rcases inv with ⟨ds⟩
  obtain ⟨own, eq⟩ := program
  dsimp only at eq
  subst ds
  rfl

/-- The fixed fields are parameters, integers, or nominal leaves.
A shared handle does not own the state it reaches. -/
private def fixedField : Ty → Bool
  | .param _ | .int .. | .named (.prelude "Bool") .. |
    .named (.prelude "Shared") .. | .named (.prelude "SharedRead") .. => true
  | _ => false

theorem fixed_step (program : ProgramInventory inv) {d : Decl} {f : Field}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) :
    f.ty.subst ts cs fs ∈ ts ∨ ownedStepTys inv (f.ty.subst ts cs fs) = [] := by
  have table : (Prelude.decls ++ Host.decls).all
      (fun p => p.2.allFields.all fun a => fixedField a.ty) = true := by rfl
  have shape : fixedField f.ty = true :=
    List.all_eq_true.mp (List.all_eq_true.mp table _ hd) f hf
  rcases inv with ⟨ds⟩
  obtain ⟨own, eq⟩ := program
  dsimp only at eq
  subst ds
  generalize f.ty = x at shape ⊢
  unfold fixedField at shape
  split at shape <;> subst_vars <;> first | contradiction | exact .inr rfl | skip
  rename_i j
  by_cases hj : j < ts.length
  · exact .inl (getD_mem hj (.param j))
  · right
    simp only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
      Option.getD_none, ownedStepTys]

/-- A step that can continue outside the arguments comes from a program
field, or from the Option around the entry of a map. -/
theorem child (program : ProgramInventory inv) (edge : u ∈ ownedStepTys inv (.named id ts cs fs)) :
    u ∈ ts ∨ (∃ v ∈ ts, u = v.option) ∨ ownedStepTys inv u = [] ∨
      ∃ m name d, id = .program m name ∧ inv.find? id = some d ∧
        ∃ f ∈ d.allFields, u = f.ty.subst ts cs fs := by
  rcases step_cases edge with ⟨_, field⟩ | mem | entry
  · simp only [declFieldTys, Inventory.declOf] at field
    cases hd : inv.find? id with
    | none => simp [hd] at field
    | some d =>
      rw [hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      have mem := find_mem hd
      obtain ⟨own, eq⟩ := program
      rw [eq] at mem
      rcases List.mem_append.mp mem with fixed | source
      · rcases fixed_step (inv := inv) (ts := ts) (cs := cs) ⟨own, eq⟩ fixed hf with arg | leaf
        · exact .inl arg
        · exact .inr (.inr (.inl leaf))
      · obtain ⟨⟨m, name, decl⟩, _, e⟩ := List.mem_map.mp source
        exact .inr (.inr (.inr ⟨m, name, d, (congrArg Prod.fst e).symm, rfl, f, hf, rfl⟩))
  · exact .inl mem
  · exact .inr (.inl entry)

private theorem leaf_eq (leaf : ownedStepTys inv t = []) (path : OwnedPart inv t u) : u = t := by
  cases path with
  | refl => rfl
  | step _ _ _ edge _ => simp [leaf] at edge

private theorem leaf_cover (leaf : ownedStepTys inv t = []) : Cover (OwnedPart inv t) :=
  ⟨[t], fun _ path => List.mem_singleton.mpr (leaf_eq leaf path)⟩

private theorem mem_cover {xs : List Ty} : Cover (fun x => x ∈ xs) :=
  ⟨xs, fun _ h => h⟩

/-- Close a family of projected terms under the table. Entry wrappers
add one layer. A terminal field need only be counted among the immediate
children, so its type need not have an argument representation. -/
private theorem projected_cover (program : ProgramInventory inv) {P : Ty → Prop}
    (finite : Cover P)
    (args : ∀ i us ds gs, P (.named i us ds gs) → ∀ x ∈ us, P x)
    (fields : ∀ m name us ds gs d, P (.named (.program m name) us ds gs) →
      inv.find? (.program m name) = some d → ∀ f ∈ d.allFields,
        P (f.ty.subst us ds gs) ∨ ownedStepTys inv (f.ty.subst us ds gs) = [])
    (root : P t) : Cover (OwnedPart inv t) := by
  let Q := fun x => P x ∨ ∃ v, P v ∧ v.option = x
  have finiteQ : Cover Q := finite.union (finite.map Ty.option)
  have step (x y : Ty) (hx : Q x) (edge : y ∈ ownedStepTys inv x) :
      Q y ∨ ownedStepTys inv y = [] := by
    rcases hx with hp | ⟨v, hv, rfl⟩
    · cases x with
      | named i us ds gs =>
        rcases child program edge with mem | ⟨v, hv, rfl⟩ | leaf | ⟨m, name, d, rfl, hd, f, hf, rfl⟩
        · exact .inl (.inl (args i us ds gs hp y mem))
        · exact .inl (.inr ⟨v, args i us ds gs hp v hv, rfl⟩)
        · exact .inr leaf
        · exact (fields m name us ds gs d hp hd f hf).imp Or.inl (fun leaf => leaf)
      | _ => cases edge
    · rw [option_step program] at edge
      exact .inl (.inl ((List.mem_singleton.mp edge).symm ▸ hv))
  have children := finiteQ.flatMap (R := fun x y => y ∈ ownedStepTys inv x)
    (fun _ _ => mem_cover)
  apply (finiteQ.union children).mono
  intro u path
  have ht : Q t := .inl root
  clear root
  unfold OwnedPart at path
  induction path with
  | refl => exact .inl ht
  | step x y z edge rest ih =>
    rcases step x y ht edge with hy | leaf
    · exact ih hy
    · exact .inr ⟨x, ht, (leaf_eq leaf rest).symm ▸ edge⟩

private theorem lift_cover (decls : Declarations inv) (ok : Applied inv t ∧ Scoped ts.length cs.length t)
    (finite : Cover (OwnedPart inv t)) (args : ∀ x ∈ ts, Cover (OwnedPart inv x)) :
    Cover (OwnedPart inv (t.subst ts cs fs)) := by
  have below := (mem_cover (xs := ts)).flatMap (R := OwnedPart inv) args
  apply ((finite.map (Ty.subst ts cs fs)).union below).mono
  intro x path
  obtain ⟨v, hv, exactPart | ⟨j, rfl, rest⟩⟩ := ownedPart_subst decls ok ts cs fs path
  · exact .inl ⟨v, hv, exactPart.symm⟩
  · have bound := (ownedPart_applied decls ok hv).2.1 j (by simp [Ty.paramsIn])
    exact .inr ⟨_, getD_mem bound (.param j), rest⟩

private theorem from_children (above : ∀ x ∈ ownedStepTys inv t, Cover (OwnedPart inv x)) :
    Cover (OwnedPart inv t) := by
  have below := (mem_cover (xs := ownedStepTys inv t)).flatMap (R := OwnedPart inv) above
  have self : Cover (fun x => x = t) := ⟨[t], fun _ e => List.mem_singleton.mpr e⟩
  apply (self.union below).mono
  intro x path
  cases path with
  | refl => exact .inl rfl
  | step _ y _ edge rest => exact .inr ⟨y, edge, rest⟩

/-- Only program nominals need a formal root. A fixed declaration goes
directly to smaller arguments, their entry wrappers, or leaves. -/
private theorem all_parts (decls : Declarations inv)
    (formal : ∀ m name us ds gs, Arity inv (.program m name) us ds gs →
      ∃ root : Ty, (Applied inv root ∧ Scoped us.length ds.length root) ∧
        Cover (OwnedPart inv root) ∧ root.subst us ds gs = .named (.program m name) us ds gs)
    (ok : Applied inv t) : Cover (OwnedPart inv t) := by
  induction t using tyInduction with
  | named i us ds gs ih =>
    obtain ⟨arity, args⟩ := applied_named.mp ok
    have smaller (x : Ty) (hx : x ∈ us) := ih x hx (args x hx)
    by_cases own : ∃ m name, i = .program m name
    · obtain ⟨m, name, rfl⟩ := own
      obtain ⟨root, domain, finite, eq⟩ := formal m name us ds gs arity
      rw [← eq]
      exact lift_cover decls domain finite smaller
    · apply from_children
      intro x edge
      rcases child decls.1 edge with mem | ⟨v, hv, rfl⟩ | leaf | ⟨m, name, _, e, _⟩
      · exact smaller x mem
      · apply from_children
        rw [option_step decls.1]
        simpa using smaller v hv
      · exact leaf_cover leaf
      · exact (own ⟨m, name, e⟩).elim
  | _ => exact leaf_cover rfl

/-! ## From an inventory entry to its declaration -/

open Modules (ModId FileId DeclView Program Params)

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {name : String}

private def Nominal (d : DeclView) : Prop := d.kind = .struct ∨ d.kind = .enum

private theorem nominal_iff (d : DeclView) :
    (d.kind == .struct || d.kind == .enum) = true ↔ Nominal d := by
  unfold Nominal
  cases d.kind <;> decide

theorem nominal_source {d : DeclView} {file : FileId} :
    (m, file, d) ∈ p.nominals ↔
      m ∈ p.unitModules ∧ (file, d) ∈ moduleDecls p m ∧ (d.kind = .struct ∨ d.kind = .enum) := by
  unfold Modules.Program.nominals nominalsFrom
  constructor
  · intro h
    obtain ⟨_, hm, mem⟩ := List.mem_flatMap.mp h
    obtain ⟨_, hx, eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨List.mem_eraseDups.mp hm, (List.mem_filter.mp hx).1,
      (nominal_iff _).mp (List.mem_filter.mp hx).2⟩
  · rintro ⟨hm, mem, kind⟩
    exact List.mem_flatMap.mpr ⟨m, List.mem_eraseDups.mpr hm,
      List.mem_map.mpr ⟨(file, d), List.mem_filter.mpr ⟨mem, (nominal_iff d).mpr kind⟩, rfl⟩⟩

private theorem scope_nominal {file : FileId} {d : DeclView} (hm : m ∈ p.unitModules)
    (hd : (file, d) ∈ moduleDecls p m) (kind : Nominal d) :
    ScopeOf pr l3 p (.decl m d.name) (NameScope.of pr l3 p m file d) :=
  ⟨m, hm, file, d, hd, .inr kind, rfl, rfl⟩

/-- A demand carries the declaring scope used to read its fields. -/
theorem scope_of_demand {a : Argument} {d : NominalDemand} (h : Demands pr l3 p a d) :
    ScopeOf pr l3 p (.decl d.scope.m d.scope.d.name) d.scope := by
  obtain ⟨hm, hd, kind⟩ := nominal_source.mp h.1
  rw [h.2.1]
  exact scope_nominal hm hd kind

/-- A program row keeps the identity and declaring record of the nominal
from which it was elaborated. -/
theorem program_entry {d : Decl}
    (found : (Inventory.ofProgram pr l3 p).find? (.program m name) = some d) :
    DeclId.ofRef p.stdRoot (.decl m name) = .program m name ∧
      ∃ file dv, (m, file, dv) ∈ p.nominals ∧ dv.name = name ∧
        d = elaborate (NameScope.of pr l3 p m file dv) dv := by
  have mem := find_mem found
  rw [Inventory.ofProgram, Inventory.ofNominals] at mem
  rcases List.mem_append.mp mem with fixed | own
  · have table : (Prelude.decls ++ Host.decls).all
        (fun x => match x.1 with | .program .. => false | _ => true) = true := by rfl
    have bad : false = true := List.all_eq_true.mp table _ fixed
    contradiction
  · obtain ⟨⟨n, file, decl⟩, hd, eq⟩ := List.mem_filterMap.mp own
    have ref : DeclId.ofRef p.stdRoot (.decl n decl.name) = .program n decl.name ∨
        ∃ s, DeclId.ofRef p.stdRoot (.decl n decl.name) = .host s := by
      simp only [DeclId.ofRef]
      split
      · right
        exact ⟨_, rfl⟩
      · left
        rfl
    dsimp only at eq
    rcases ref with h | ⟨_, h⟩ <;> rw [h] at eq <;> cases eq
    exact ⟨h, file, decl, hd, rfl, rfl⟩

private theorem program_source {d : Decl}
    (found : (Inventory.ofProgram pr l3 p).find? (.program m name) = some d) :
    DeclId.ofRef p.stdRoot (.decl m name) = .program m name ∧ m ∈ p.unitModules ∧
      ∃ sc, ScopeOf pr l3 p (.decl m name) sc ∧ Nominal sc.d ∧ d = elaborate sc sc.d := by
  obtain ⟨ref, file, decl, hd, rfl, rfl⟩ := program_entry found
  obtain ⟨hm, source, kind⟩ := nominal_source.mp hd
  exact ⟨ref, hm, _, scope_nominal hm source kind, kind, rfl⟩

theorem unique_decl {ds : List (DeclId × Decl)} {d e : Decl}
    (nd : (ds.map Prod.fst).Nodup) (hd : (id, d) ∈ ds) (he : (id, e) ∈ ds) : d = e := by
  induction ds with
  | nil => cases hd
  | cons entry ds ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hd with first | rest
    · subst entry
      rcases List.mem_cons.mp he with eq | tail
      · exact (congrArg Prod.snd eq).symm
      · exact (nd.1 (List.mem_map.mpr ⟨(id, e), tail, rfl⟩)).elim
    · rcases List.mem_cons.mp he with first | tail
      · subst entry
        exact (nd.1 (List.mem_map.mpr ⟨(id, d), rest, rfl⟩)).elim
      · exact ih nd.2 rest tail

/-- Keep the full header, including functions erased by typePart, for
every program application that can supply a field. -/
private def Ready (pr : Params) (l3 : L3Params) (p : Program) (a : Argument) : Prop :=
  ∀ m name xs, Subterm a (.nominal (.program m name) xs) → ∀ d,
    (Inventory.ofProgram pr l3 p).find? (.program m name) = some d →
    ∃ sc, ScopeOf pr l3 p (.decl m name) sc ∧ d = elaborate sc sc.d ∧
      xs.map Argument.kind = header sc

private theorem fits_source (decls : Declarations (Inventory.ofProgram pr l3 p))
    {sc : NameScope} (prEq : sc.pr = pr) (l3Eq : sc.l3 = l3) (pEq : sc.p = p)
    {xs : List Argument} (fits : fitsNominal sc (.program m name) xs = true)
    {d : Decl} (found : (Inventory.ofProgram pr l3 p).find? (.program m name) = some d) :
    ∃ dst, ScopeOf pr l3 p (.decl m name) dst ∧ d = elaborate dst dst.d ∧
      xs.map Argument.kind = header dst := by
  obtain ⟨ref, hm, _⟩ := program_source found
  have noCapacity : hasRuntimeCapacity (.program m name) = false := by rfl
  simp only [fitsNominal, nominalHeader, constructionHeader, inventoryScope, prEq, l3Eq, pEq, noCapacity,
    Bool.and_false, Bool.or_false] at fits
  cases get : (Modules.inventory p m).find? (fun x =>
      x.2.name == name && (x.2.kind == .struct || x.2.kind == .enum)) with
  | none => simp [get] at fits
  | some entry =>
    obtain ⟨file, decl⟩ := entry
    have hd := List.mem_of_find?_eq_some get
    have matched := List.find?_some get
    simp only [Bool.and_eq_true, beq_iff_eq, nominal_iff] at matched
    have source : (file, decl) ∈ moduleDecls p m := (List.mem_filter.mp hd).1
    obtain ⟨rfl, kind⟩ := matched
    let dst := NameScope.of pr l3 p m file decl
    refine ⟨dst, scope_nominal hm source kind, ?_, ?_⟩
    · apply unique_decl decls.2.1.1 (find_mem found)
      apply List.mem_append.mpr
      right
      exact List.mem_filterMap.mpr ⟨(m, file, decl), nominal_source.mpr ⟨hm, source, kind⟩,
        by simp only [ref, dst, NameScope.of]⟩
    · simpa [get, dst] using fits

theorem formal_actual {P : Argument → Prop} (ea : ExpandedArguments) {ks : List Kind} {xs : List Argument}
    (kinds : xs.map Argument.kind = ks) (ready : ∀ x ∈ xs, P x)
    (k : Kind) (j : Nat) (pos : (ordinal? ks k j).isSome = true) :
    ∃ b, substitute xs (.formal k j) = some b ∧ P b := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp pos
  have num := ea.2.1 ks
  have index := (num.2.2.1 i k j).mp hi
  have bound := (List.getElem?_eq_some_iff.mp index).1
  rw [num.1, ← kinds, List.length_map] at bound
  refine ⟨xs[i], ?_, ready _ (List.getElem_mem bound)⟩
  exact (num.2.2.2 xs kinds _ (List.mem_of_getElem? index)).trans
    (List.getElem?_eq_getElem bound)

private theorem ready_const (c : CArg) : Ready pr l3 p (.constant c) := by
  intro m n ys sub
  induction c with
  | op _ _ _ left right =>
    cases sub with
    | left _ _ _ _ h => exact left h
    | right _ _ _ _ h => exact right h
  | _ => cases sub

/-- Successfully expanded arguments have a substitution at a matching
header. Nested applications keep their own headers. -/
private theorem instantiate (ea : ExpandedArguments) (decls : Declarations (Inventory.ofProgram pr l3 p))
    {sc : NameScope} (prEq : sc.pr = pr) (l3Eq : sc.l3 = l3) (pEq : sc.p = p)
    {xs : List Argument} (kinds : xs.map Argument.kind = header sc)
    (ready : ∀ x ∈ xs, Ready pr l3 p x) (a : Argument) :
    Projectable sc a →
    ∃ b, substitute xs a = some b ∧ Ready pr l3 p b := by
  refine @Argument.rec
    (fun x => Projectable sc x →
      ∃ b, substitute xs x = some b ∧ Ready pr l3 p b)
    (fun ys => (∀ x ∈ ys, Projectable sc x) →
      ∃ zs, substituteList xs ys = some zs ∧ zs.map Argument.kind = ys.map Argument.kind ∧
        ∀ z ∈ zs, Ready pr l3 p z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro j
    exact fun h => formal_actual ea kinds ready .ty j (h _ (.self _))
  · intro j
    exact fun h => formal_actual ea kinds ready .fn j (h _ (.self _))
  · exact fun c _ => ⟨_, rfl, ready_const _⟩
  · exact fun _ _ _ => ⟨_, rfl, by intro _ _ _ sub; cases sub⟩
  · exact fun _ _ => ⟨_, rfl, by intro _ _ _ sub; cases sub⟩
  · exact fun _ => ⟨_, rfl, by intro _ _ _ sub; cases sub⟩
  · intro i ys ih full
    obtain ⟨zs, eq, same, prepared⟩ := ih fun x hx b hb =>
      full b (.nominal _ _ _ _ hx hb)
    refine ⟨.nominal i zs, by simp [substitute, eq], ?_⟩
    intro m n us sub d found
    cases sub with
    | self =>
      rw [same]
      exact fits_source decls prEq l3Eq pEq (full _ (.self _)) found
    | nominal _ _ z _ mem nested => exact prepared z mem m n us nested d found
  · intro r ys ih full
    obtain ⟨zs, eq, _, prepared⟩ := ih fun x hx b hb =>
      full b (.function _ _ _ _ hx hb)
    refine ⟨.function r zs, by simp [substitute, eq], ?_⟩
    intro m n us sub
    cases sub with
    | function _ _ z _ mem nested => exact prepared z mem m n us nested
  · exact fun _ => ⟨[], rfl, rfl, by simp⟩
  · intro x ys head tail full
    rw [List.forall_mem_cons] at full
    obtain ⟨b, hb, rb⟩ := head full.1
    obtain ⟨zs, hz, same, rz⟩ := tail full.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz],
      by simp only [List.map_cons, same, (ea.2.2.2.1 xs x b hb).1],
      List.forall_mem_cons.mpr ⟨rb, rz⟩⟩

private def Projected (pr : Params) (l3 : L3Params) (p : Program) (t : Ty) : Prop :=
  ∃ a, FieldGenerated pr l3 p a ∧ Ready pr l3 p a ∧ typePart a = some t

private theorem projected_finite (finite : FiniteSet (FieldGenerated pr l3 p)) :
    Cover (Projected pr l3 p) := by
  apply (finite.cover.map fun a => (typePart a).getD .unit).mono
  rintro x ⟨a, ha, _, eq⟩
  exact ⟨a, ha, by simp [eq]⟩

private theorem projected_named (h : Projected pr l3 p (.named id ts cs fs)) :
    ∃ xs, FieldGenerated pr l3 p (.nominal id xs) ∧ Ready pr l3 p (.nominal id xs) ∧
      ts = typeParts xs ∧ cs = constants xs := by
  obtain ⟨a, gen, prepared, eq⟩ := h
  cases a <;> simp [typePart] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨_, gen, prepared, rfl, rfl⟩

theorem mem_typeParts {xs : List Argument} (h : t ∈ typeParts xs) :
    ∃ x ∈ xs, typePart x = some t := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [typeParts, List.mem_append] at h
    rcases h with head | tail
    · exact ⟨a, List.mem_cons_self, by simpa using head⟩
    · obtain ⟨x, hx, eq⟩ := ih tail
      exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

private theorem projected_args (h : Projected pr l3 p (.named id ts cs fs)) (mem : t ∈ ts) :
    Projected pr l3 p t := by
  obtain ⟨xs, gen, prepared, rfl, rfl⟩ := projected_named h
  obtain ⟨a, ha, eq⟩ := mem_typeParts mem
  refine ⟨a, .part _ _ gen (.nominal _ _ _ _ ha (.self _)), ?_, eq⟩
  intro m n ys sub
  exact prepared m n ys (.nominal _ _ _ _ ha sub)

/-! ## Formal instances -/

private def formals (ks : List Kind) : List Argument :=
  (positions ks).map fun x => .formal x.kind x.index

theorem fnParts_append (xs ys : List Argument) :
    fnParts (xs ++ ys) = fnParts xs ++ fnParts ys := by
  induction xs <;> simp [fnParts, *, List.append_assoc]

theorem typeParts_append (xs ys : List Argument) :
    typeParts (xs ++ ys) = typeParts xs ++ typeParts ys := by
  induction xs <;> simp [typeParts, *, List.append_assoc]

private theorem formal_parts (ea : ExpandedArguments) (ks : List Kind) :
    (formals ks).map Argument.kind = ks ∧
    typeParts (formals ks) = (List.range (ks.count .ty)).map Ty.param ∧
    constants (formals ks) = (List.range (ks.count .const)).map CArg.param ∧
    fnParts (formals ks) = (List.range (ks.count .fn)).map FnTy.param := by
  have num := ea.2.1 ks
  have first (i : Nat) (hi : i ≤ ks.length) :
      ((formals ks).take i).map Argument.kind = ks.take i ∧
      typeParts ((formals ks).take i) = (List.range ((ks.take i).count .ty)).map Ty.param ∧
      constants ((formals ks).take i) = (List.range ((ks.take i).count .const)).map CArg.param ∧
      fnParts ((formals ks).take i) = (List.range ((ks.take i).count .fn)).map FnTy.param := by
    induction i with
    | zero => simp [typeParts, constants, fnParts]
    | succ i ih =>
      obtain ⟨kinds, types, consts, fns⟩ := ih (Nat.le_of_succ_le hi)
      have lt : i < ks.length := hi
      have get := List.getElem?_eq_getElem lt
      have at_i : (formals ks)[i]? = some (.formal ks[i] ((ks.take i).count ks[i])) := by
        rw [formals, List.getElem?_map, num.2.1 i _ get]
        rfl
      simp only [List.take_add_one, get, at_i, Option.toList_some, List.map_append,
        typeParts_append, fnParts_append, kinds, types, fns, List.count_append]
      unfold constants at consts ⊢
      rw [List.filterMap_append, consts]
      generalize ks[i] = k
      cases k <;> simp [Argument.formal, Argument.kind, typeParts, typePart, fnParts, fnPart,
        List.range_succ]
  have len : (formals ks).length = ks.length := by simp [formals, num.1]
  simpa only [List.take_length, List.take_of_length_le (Nat.le_of_eq len)] using
    first ks.length (Nat.le_refl _)

theorem indexed_snd {α : Type} (xs : List α) :
    (Modules.indexed xs).map Prod.snd = xs := by
  apply List.ext_getElem
  · simp [Modules.indexed]
  · intro i _ _
    simp [Modules.indexed, List.getElem_zip]

theorem binder_count {α : Type} {xs : List α} {f : α → ParamHead} {b : α → String}
    {bs : List String} (eq : xs.map b = bs)
    (kind : ∀ x, (f x).kind = if Modules.isTypeId (b x) then .ty else .const) :
    ((xs.map f).map ParamHead.kind).count .const = (bs.filter (!Modules.isTypeId ·)).length ∧
    ((xs.map f).map ParamHead.kind).count .ty = (bs.filter Modules.isTypeId).length := by
  subst bs
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, kind, List.filter_cons, List.count_cons]
    cases Modules.isTypeId (b x) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, ih.1, ih.2] <;> exact ⟨rfl, rfl⟩

theorem count_indexed {α : Type} {k : Kind} (xs : List α) (f : Nat × α → List ParamHead)
    (g : α → List String) (eq : ∀ i, ∀ x ∈ xs, ((f (i, x)).map ParamHead.kind).count k = (g x).length) :
    (((Modules.indexed xs).flatMap f).map ParamHead.kind).count k = (xs.flatMap g).length := by
  conv => rhs; rw [← indexed_snd xs]
  have all : ∀ y ∈ Modules.indexed xs, y.2 ∈ xs := by
    intro y h
    have mem := List.mem_map_of_mem (f := Prod.snd) h
    rwa [indexed_snd] at mem
  generalize Modules.indexed xs = ys at all ⊢
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨i, x⟩ := y
    rw [List.flatMap_cons, List.map_append, List.count_append, eq i x (all _ List.mem_cons_self),
      ih (fun y h => all y (List.mem_cons_of_mem _ h)), List.map_cons,
      List.flatMap_cons, List.length_append]

theorem header_consts (sc : NameScope) :
    (header sc).count .const = (elaborate sc sc.d).cparams := by
  unfold header paramHeads
  change _ = (constBinders sc.d.header.generics).length
  unfold constBinders
  apply count_indexed
  intro i g _
  dsimp only
  by_cases group : (g.kind == "interface") = true
  · simp only [ite_eq_left group]
    cases scope : groupScope sc g with
    | none =>
      refine (binder_count (b := fun s => s) (List.map_id _) ?_).1
      intro b
      split <;> rfl
    | some pair =>
      obtain ⟨r, dst⟩ := pair
      rw [List.map_append, List.count_append]
      refine (congr (congrArg Nat.add ?_) ?_).trans (Nat.add_zero _)
      · refine (binder_count (indexed_snd _) ?_).1
        rintro ⟨j, b⟩
        dsimp only
        repeat' split
        all_goals rfl
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map, ParamHead.kind]
  · simp only [ite_eq_right group]
    repeat' split
    all_goals rfl

theorem header_types (sc : NameScope) :
    (header sc).count .ty = (elaborate sc sc.d).tparams.length := by
  change (header sc).count .ty = (boundsOf sc sc.d).length
  rw [header_eq]
  unfold boundsOf
  generalize expandParams sc sc.d.header.generics = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, kindOf, List.count_cons, List.filterMap_cons,
      List.length_cons, ih] <;> rfl

theorem header_fns (sc : NameScope) :
    (header sc).count .fn = (elaborate sc sc.d).fparams := rfl

/-- No declaration outside the program has a function parameter. -/
private theorem fixed_fns : (Prelude.decls ++ Host.decls).all (·.2.fparams == 0) = true := by rfl

private theorem fixed_arity (decls : Declarations (Inventory.ofProgram pr l3 p))
    {id : DeclId} {d : Decl} {hdr : ConstructionHeader} {g : Decl → ConstructionHeader}
    (found : (Inventory.ofProgram pr l3 p).find? id = some d)
    (h : ((Inventory.of []).find? id).map g = some hdr)
    (kinds : ∀ e, (g e).kinds = List.replicate e.tparams.length Kind.ty ++ List.replicate e.cparams Kind.const) :
    hdr.kinds.count .ty = d.tparams.length ∧ hdr.kinds.count .const = d.cparams ∧
      hdr.kinds.count .fn = d.fparams := by
  obtain ⟨e, get, rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := find_mem get
  have same : d = e := by
    apply unique_decl decls.2.1.1 (find_mem found)
    rw [Inventory.ofProgram, Inventory.ofNominals]
    simp only [Inventory.of, List.map_nil, List.append_nil] at mem
    exact List.mem_append_left _ mem
  subst same
  have none : d.fparams = 0 := by
    simp only [Inventory.of, List.map_nil, List.append_nil] at mem
    simpa using List.all_eq_true.mp fixed_fns _ mem
  rw [kinds, none]
  simp [List.count_append, List.count_replicate]

/-- A construction header counts the parameters of the declaration the
inventory gives for the same identity. -/
theorem construction_arity (decls : Declarations (Inventory.ofProgram pr l3 p))
    {sc : NameScope} (prEq : sc.pr = pr) (l3Eq : sc.l3 = l3) (pEq : sc.p = p)
    {id : DeclId} {d : Decl} {hdr : ConstructionHeader}
    (found : (Inventory.ofProgram pr l3 p).find? id = some d)
    (h : constructionHeader sc id = some hdr) :
    hdr.kinds.count .ty = d.tparams.length ∧ hdr.kinds.count .const = d.cparams ∧
      hdr.kinds.count .fn = d.fparams := by
  cases id with
  | prelude n =>
    simp only [constructionHeader] at h
    exact fixed_arity decls found h fun _ => rfl
  | host n =>
    simp only [constructionHeader] at h
    exact fixed_arity decls found h fun _ => rfl
  | program m' name' =>
    obtain ⟨ref, hm, _⟩ := program_source found
    simp only [constructionHeader, inventoryScope, prEq, l3Eq, pEq] at h
    cases get : (Modules.inventory p m').find? (fun x =>
        x.2.name == name' && (x.2.kind == .struct || x.2.kind == .enum)) with
    | none => simp [get] at h
    | some entry =>
      obtain ⟨file, decl⟩ := entry
      have hd := List.mem_of_find?_eq_some get
      have matched := List.find?_some get
      simp only [Bool.and_eq_true, beq_iff_eq, nominal_iff] at matched
      have source : (file, decl) ∈ moduleDecls p m' := (List.mem_filter.mp hd).1
      obtain ⟨rfl, kind⟩ := matched
      have same : d = elaborate (NameScope.of pr l3 p m' file decl) decl := by
        apply unique_decl decls.2.1.1 (find_mem found)
        apply List.mem_append.mpr
        right
        exact List.mem_filterMap.mpr ⟨(m', file, decl), nominal_source.mpr ⟨hm, source, kind⟩,
          by simp only [ref, NameScope.of]⟩
      simp [get] at h
      rw [← h, same]
      exact ⟨header_types _, header_consts _, header_fns _⟩

theorem vars_subst (us : List Ty) (ds : List CArg) (gs : List FnTy) :
    Ty.substList us ds gs ((List.range us.length).map Ty.param) = us ∧
    ((List.range ds.length).map CArg.param).map (CArg.subst ds) = ds ∧
    FnTy.substList us ds gs ((List.range gs.length).map FnTy.param) = gs := by
  rw [substList_eq_map, fnSubstList_eq_map]
  refine ⟨?_, ?_, ?_⟩ <;> apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp
  · intro i _ hi
    simp [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp
  · intro i _ hi
    simp [FnTy.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem seed (ea : ExpandedArguments) (arity : Arity (Inventory.ofProgram pr l3 p)
    (.program m name) ts cs fs) :
    ∃ root : Ty, (Applied (Inventory.ofProgram pr l3 p) root ∧ Scoped ts.length cs.length root) ∧
      Projected pr l3 p root ∧ root.subst ts cs fs = .named (.program m name) ts cs fs := by
  obtain ⟨d, found, ht, hc, hf⟩ := arity
  have consts : cs.length = d.cparams := by
    rcases hc with eq | ⟨_, r, _, e, _⟩
    · exact eq
    · cases e
  obtain ⟨_, _, sc, source, kind, rfl⟩ := program_source found
  obtain ⟨kinds, types, vals, funs⟩ := formal_parts ea (header sc)
  rw [header_types, ← ht] at types
  rw [header_consts, ← consts] at vals
  rw [header_fns, ← hf] at funs
  refine ⟨.named (.program m name) ((List.range ts.length).map Ty.param)
    ((List.range cs.length).map CArg.param) ((List.range fs.length).map FnTy.param),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [applied_named]
    refine ⟨⟨_, found, by simpa using ht, .inl (by simpa using consts), by simpa using hf⟩, ?_,
      by simp [AppliedFn]⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs]
  · rw [scoped_named]
    refine ⟨?_, ?_, by simp [ScopedFn]⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      simpa [Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs] using List.mem_range.mp hj
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mp hj
  · refine ⟨.nominal (.program m name) (formals (header sc)), .nominal _ _ _ source kind, ?_,
      by simp [typePart, types, vals, funs]⟩
    intro m' n ys sub decl get
    cases sub with
    | self =>
      rw [found] at get
      cases get
      exact ⟨sc, source, rfl, kinds⟩
    | nominal _ _ x _ mem nested =>
      obtain ⟨pos, _, rfl⟩ := List.mem_map.mp mem
      cases hk : pos.kind <;> rw [hk, Argument.formal] at nested <;> cases nested
  · rw [Ty.subst, (vars_subst ts cs fs).1, (vars_subst ts cs fs).2.1, (vars_subst ts cs fs).2.2]

/-! ## Sites on written types

Lookup ignores the site but a rejection can retain it. Compare successes,
including the memo returned by a successful binding expansion. -/

open Modules (Site TyW DeclRef)

theorem const_site (lr : LookupByRoleOnly) (sc : NameScope) (pt : Point)
    (s t : Site) (c : Modules.ConstW) :
    (elabConst sc pt s c).toOption = (elabConst sc pt t c).toOption := by
  have term (a : Modules.CTerm) :
      (elabCTerm sc pt s a).toOption = (elabCTerm sc pt t a).toOption := by
    cases a with
    | num => rfl
    | name n =>
      rw [elabCTerm, elabCTerm, lr sc (constNameUse n pt s) (constNameUse n pt t) rfl rfl rfl rfl]
      cases lookup sc (constNameUse n pt t) with
      | error => rfl
      | ok x =>
        cases x with
        | «local» => rfl
        | target dst _ => cases dst <;> rfl
  have left := term c.left
  unfold elabConst
  cases a : elabCTerm sc pt s c.left <;> cases b : elabCTerm sc pt t c.left <;>
    simp [a, b, Except.toOption] at left <;> try rfl
  subst_vars
  cases c.op with
  | none => rfl
  | some pair =>
    obtain ⟨o, mode, r⟩ := pair
    have right := term r
    dsimp only
    cases x : elabCTerm sc pt s r <;> cases y : elabCTerm sc pt t r <;>
      simp [x, y, Except.toOption] at right <;> subst_vars <;> rfl

private def Same {α : Type} (a b : ItemElab α) : Prop :=
  ∀ memo, (a.run memo).toOption = (b.run memo).toOption

private theorem same {α : Type} (a : ItemElab α) : Same a a := fun _ => rfl

private theorem same_bind {α β : Type} {a b : ItemElab α} {f g : α → ItemElab β}
    (head : Same a b) (tail : ∀ x, Same (f x) (g x)) : Same (a >>= f) (b >>= g) := by
  intro memo
  have eq := head memo
  change (a.run memo >>= fun x => (f x.1).run x.2).toOption =
    (b.run memo >>= fun y => (g y.1).run y.2).toOption
  cases x : a.run memo <;> cases y : b.run memo <;>
    simp [x, y, Except.toOption] at eq <;> try rfl
  subst_vars
  exact tail _ _

private theorem items_site (lr : LookupByRoleOnly)
    (binding : DeclRef → DeclView → ItemElab (List TArg)) (sc : NameScope) (pt : Point)
    (s t : Site) (inside : Bool) (fuel n : Nat) (w : TyW) :
    Same (shapeItems binding sc pt s inside fuel n w)
      (shapeItems binding sc pt t inside fuel n w) := by
  induction fuel generalizing inside n w with
  | zero => cases n <;> exact same _
  | succ fuel ih =>
    cases n with
    | zero => exact same _
    | succ n =>
      cases w with
      | nil => exact same _
      | cons tok rest =>
        rw [shapeItems.eq_def binding sc pt s, shapeItems.eq_def binding sc pt t]
        cases tok with
        | const c =>
          dsimp only
          have eq := const_site lr sc pt s t c
          cases x : elabConst sc pt s c <;> cases y : elabConst sc pt t c <;>
            simp [x, y, Except.toOption] at eq <;> subst_vars
          · exact fun _ => rfl
          · exact same_bind (same _) (fun _ => same_bind (ih _ _ _) (fun _ => same _))
        | prim kw =>
          dsimp only
          cases primTy kw
          · exact same _
          · exact same_bind (ih _ _ _) (fun _ => same _)
        | run =>
          dsimp only
          apply same_bind (ih _ _ _)
          rintro ⟨es, r⟩
          exact same_bind (ih _ _ _) (fun _ => same _)
        | fnArg q k a =>
          dsimp only
          split
          · split
            · exact ih _ _ _
            · exact same _
          · exact same _
        | name q k =>
          have group : groupTarget sc pt s q = groupTarget sc pt t q := by
            unfold groupTarget
            rw [lr sc (groupUse q pt s) (groupUse q pt t) rfl rfl rfl rfl]
          dsimp only
          rw [group, lr sc (typeNameUse q pt s) (typeNameUse q pt t) rfl rfl rfl rfl]
          split
          · split
            · exact same _
            · apply same_bind (same _)
              intro xs
              exact same_bind (ih _ _ _) (fun _ => same _)
          · split
            · split
              · exact same _
              · exact same_bind (ih _ _ _) (fun _ => same _)
            · exact same _
          · split
            · exact fun _ => rfl
            · apply same_bind (ih _ _ _)
              rintro ⟨as, r⟩
              exact same_bind (ih _ _ _) (fun _ => same _)

theorem type_site (lr : LookupByRoleOnly) (sc : NameScope) (pt : Point)
    (s t : Site) (w : TyW) :
    (elabTy sc pt s w).toOption = (elabTy sc pt t w).toOption := by
  have args (binding : DeclRef → DeclView → ItemElab (List TArg)) :
      let read := fun site => (shapeItems binding sc pt site false (w.length + 1) 1 w).run []
      ((read s).map Prod.fst).toOption = ((read t).map Prod.fst).toOption := by
    have eq := items_site lr binding sc pt s t false (w.length + 1) 1 w []
    dsimp only
    cases x : (shapeItems binding sc pt s false (w.length + 1) 1 w).run [] <;>
      cases y : (shapeItems binding sc pt t false (w.length + 1) 1 w).run [] <;>
      simp [x, y, Except.toOption] at eq <;> subst_vars <;> rfl
  have eq : (shapeArgs sc pt s false 1 w).toOption = (shapeArgs sc pt t false 1 w).toOption := by
    unfold shapeArgs
    apply args
  unfold elabTy
  cases x : shapeArgs sc pt s false 1 w <;> cases y : shapeArgs sc pt t false 1 w <;>
    simp [x, y, Except.toOption] at eq <;> subst_vars <;> rfl

/-- A single type item projects to the type that expansion read, including
its arguments after group expansion. -/
theorem expanded_type {enc : Encoding} (faithful : EncodingFaithful enc)
    {sc : NameScope} {s : Site} {ys : List Argument} {w : TyW}
    (exp : Expands sc none s [w] ys)
    (single : expandItemAt (FullArguments.bound sc.p + 1) sc none s w = pure (.ok [.ty t])) :
    ∃ a ∈ ys, typePart a = some t := by
  obtain ⟨xs, hx, types, _⟩ := faithful.2.2.2.2.1 _ _ _ _ _ exp
  have eq : expandArgs sc none s [w] = (some [.ty t], []) := by
    simp only [expandArgs, expandArgsAt, List.mapM_cons, List.mapM_nil, single]
    all_goals rfl
  rw [eq] at hx
  cases hx
  apply mem_typeParts
  rw [← types]
  exact List.mem_cons_self

theorem bind_result {α β : Type} {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : ((a >>= b).run []).map Prod.fst = .ok y) :
    ∃ v memo, ((b v).run memo).map Prod.fst = .ok y := by
  change ((a.run [] >>= fun x => (b x.1).run x.2).map Prod.fst) = .ok y at ok
  cases h : a.run [] with
  | error => rw [h] at ok; cases ok
  | ok pair =>
    rw [h] at ok
    exact ⟨pair.1, pair.2, ok⟩

private theorem primitive {kw : String} (eq : primTy kw = some (.named id ts cs fs)) : False := by
  unfold primTy at eq
  obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.mp eq
  split at e <;> cases e

/-- The identity a type name's target gives the nominal type it
elaborates (`namedTy`). -/
def TargetNames (sc : NameScope) (id : DeclId) : Modules.Target → Prop
  | .decl r _ => id = DeclId.ofRef sc.p.stdRoot r
  | .prelude n _ => id = .prelude n
  | _ => False

theorem namedTy_target {dst : Modules.Target} {cls : DeclClass} {args : List TArg} {sc : NameScope}
    (h : namedTy (.target dst cls) args sc = .named id ts cs fs) : TargetNames sc id dst := by
  cases dst with
  | decl r d =>
    show id = DeclId.ofRef sc.p.stdRoot r
    first
    | (simp only [namedTy, Ty.named.injEq] at h; exact h.1.symm)
    | exact (Ty.named.inj h).1.symm
  | prelude n dom =>
    show id = .prelude n
    by_cases hn : n = "Run"
    · subst hn
      first | (simp [namedTy] at h; done) | cases h
    · simp only [namedTy, Ty.named.injEq] at h
      exact h.1.symm
  | module n => first | (simp [namedTy] at h; done) | cases h
  | variant r d n => first | (simp [namedTy] at h; done) | cases h

/-- A nominal field starts with a name of a target, and is not one of
the two run spellings whose wrapper referentItems removes. The target
gives the type's identity. -/
theorem named_head {sc : NameScope} {s : Site} {w : TyW}
    (read : elabTy sc none s w = .ok (.named id ts cs fs)) :
    ∃ q k rest dst cls, w = .name q k :: rest ∧
      lookup sc (typeNameUse q none s) = .ok (.target dst cls) ∧ referentItems sc none s w = [w] ∧
      TargetNames sc id dst := by
  have arg : shapeArgs sc none s false 1 w = .ok ([.ty (.named id ts cs fs)], []) := by
    unfold elabTy at read
    split at read <;> cases read
    assumption
  let P := ∃ q k rest dst cls, w = Modules.WTok.name q k :: rest ∧
      lookup sc (typeNameUse q none s) = .ok (.target dst cls) ∧ referentItems sc none s w = [w] ∧
      TargetNames sc id dst
  suffices ∀ binding : DeclRef → DeclView → ItemElab (List TArg),
      ((shapeItems binding sc none s false (w.length + 1) 1 w).run []).map Prod.fst =
        .ok ([.ty (.named id ts cs fs)], []) → P by
    unfold shapeArgs at arg
    exact this _ arg
  intro binding ok
  unfold P
  cases w with
  | nil => cases ok
  | cons tok rest =>
    rw [shapeItems.eq_def] at ok
    cases tok <;> dsimp only at ok
    case const c =>
      split at ok <;> cases ok
    case prim kw =>
      cases hp : primTy kw <;> rw [hp] at ok
      · cases ok
      · cases ok
        exact (primitive hp).elim
    case fnArg =>
      split at ok <;> cases ok
    case run =>
      obtain ⟨⟨es, tail⟩, memo, out⟩ := bind_result ok
      cases es with
      | nil => cases out
      | cons a es => cases es <;> cases a <;> cases out
    case name q k =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      cases e : lookup sc (typeNameUse q none s) <;> rw [e] at ok
      · cases ok
      rename_i found
      obtain ⟨⟨as, tail⟩, memo, out⟩ := bind_result ok
      change Except.ok ([TArg.ty (namedTy found as sc)], tail) =
        (Except.ok ([TArg.ty (.named id ts cs fs)], []) : Except (Option Modules.Rejection) _) at out
      simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, TArg.ty.injEq] at out
      cases found with
      | «local» => cases out.1.1
      | target dst cls =>
        refine ⟨q, k, rest, dst, cls, rfl, e, ?_, namedTy_target out.1.1⟩
        rw [referentItems, e]
        split <;> try rfl
        have eq := out.1.1
        simp_all [namedTy]

/-! ## Group names and type names -/

theorem candidate_mem (x : Found) (xs acc : List Found)
    (mem : x ∈ xs.foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => exact .inl mem
  | cons y ys ih =>
    rw [List.foldl_cons] at mem
    rcases ih _ mem with here | rest
    · split at here
      · exact .inl here
      · rcases List.mem_append.mp here with old | last
        · exact .inl old
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp last)))
    · exact .inr (List.mem_cons_of_mem _ rest)

private theorem nominal_candidate {sc : NameScope} {n : String} {dst : Modules.Target} {c : DeclClass}
    (mem : Found.target dst c ∈ moduleCandidates sc .nominal n) :
    Modules.resolveName sc.pr sc.p sc.m sc.f .typeName n = some dst ∧
      c ∈ targetClasses sc.pr sc.l3 dst := by
  simp only [moduleCandidates, NameDomain.moduleDomains, List.append_nil] at mem
  have orig := (candidate_mem _ _ [] mem).resolve_left (by simp)
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp orig
  obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
  cases he
  obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
  obtain rfl := List.mem_singleton.mp hm
  exact ⟨found, (List.mem_filter.mp hcl).1⟩

def resolved (sc : NameScope) (q : Modules.Path) : Option Modules.Target :=
  match q.single? with
  | some n => Modules.resolveName sc.pr sc.p sc.m sc.f .typeName n
  | none => Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q

theorem single_nonlabel {sc : NameScope} {u : NameUse} {n : String} {x : Found}
    (dom : (u.domain == .label) = false) (hs : u.path.single? = some n)
    (get : lookup sc u = .ok x) : sc.candidates u = [x] := by
  unfold lookup at get
  simp only [hs, dom, Bool.false_eq_true, ↓reduceIte] at get
  split at get
  · cases get
    assumption
  · split at get <;> cases get

theorem single_nominal {sc : NameScope} {u : NameUse} {n : String} {x : Found}
    (dom : u.domain = .nominal) (hs : u.path.single? = some n)
    (get : lookup sc u = .ok x) : sc.candidates u = [x] :=
  single_nonlabel (by rw [dom] <;> rfl) hs get

theorem target_source {sc : NameScope} {u : NameUse}
    (dom : u.domain = .nominal) {dst : Modules.Target} {c : DeclClass}
    (get : lookup sc u = .ok (.target dst c)) :
    resolved sc u.path = some dst ∧ c ∈ targetClasses sc.pr sc.l3 dst ∧ c ∈ u.admits := by
  unfold resolved
  cases hs : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [hs, dom, NameDomain.moduleDomains] at get ⊢
    split at get <;> cases get
    rename_i eq
    have mem : Found.target dst c ∈ [Found.target dst c] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
    cases he
    obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
    obtain rfl := List.mem_singleton.mp hm
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hcl
    exact ⟨found, h1, by simpa using h2⟩
  | some n =>
    have alone := single_nominal dom hs get
    have mem : Found.target dst c ∈ sc.candidates u := by rw [alone]; simp
    simp only [NameScope.candidates, hs, dom] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | moduleCand
    · obtain ⟨l, _, he⟩ := List.mem_map.mp loc
      cases he
    · have valid := nominal_candidate moduleCand
      exact ⟨valid.1, valid.2, by simpa [Found.cls] using adm⟩

/-- A type and a group read the same nominal target. A declaration
cannot have both an ordinary type class and a group class. -/
theorem ordinary_target {sc : NameScope}
    {q : Modules.Path} {pt : Point} {s : Site} {dst : Modules.Target} {c : DeclClass}
    (get : lookup sc (typeNameUse q pt s) = .ok (.target dst c)) :
    groupTarget sc pt s q = none := by
  have type := target_source rfl get
  unfold groupTarget
  cases h : lookup sc (groupUse q pt s) with
  | error => rfl
  | ok found =>
    cases found with
    | «local» => rfl
    | target t cls =>
      have group := target_source rfl h
      have same : dst = t := Option.some.inj (type.1.symm.trans group.1)
      subst dst
      cases t with
      | decl r d =>
        have ct : c ∈ kindClasses d.kind := type.2.1
        have cg : cls ∈ kindClasses d.kind := group.2.1
        have atype : c ∈ [DeclClass.genericType, .nominalType] := type.2.2
        have agroup : cls ∈ [DeclClass.interface, .binding] := group.2.2
        cases hd : d.kind <;> simp [hd, kindClasses] at ct cg <;>
          simp_all <;> rfl
      | _ => rfl

private theorem read_field (ea : ExpandedArguments) (lr : LookupByRoleOnly)
    {sc : NameScope} {s : Site} {w : TyW} {ys : List Argument}
    (exp : Expands sc none s (referentItems sc none s w) ys) :
    (∀ us ds gs, ownedStepTys inv ((elabTy! sc none w).subst us ds gs) = []) ∨
    (∃ j, elabTy! sc none w = .param j) ∨ ∃ a ∈ ys, typePart a = some (elabTy! sc none w) := by
  unfold elabTy!
  cases e : elabTy sc none default w with
  | error => exact .inl (fun _ _ => rfl)
  | ok x =>
    cases x with
    | param j => exact .inr (.inl ⟨j, rfl⟩)
    | named i us ds gs =>
      have read : elabTy sc none s w = .ok (.named i us ds gs) := by
        have eq := type_site lr sc none default s w
        rw [e] at eq
        cases h : elabTy sc none s w <;> rw [h] at eq <;> cases eq
        rfl
      obtain ⟨q, k, rest, dst, cls, rfl, get, body, -⟩ := named_head read
      rw [body] at exp
      obtain ⟨_, faithful⟩ := ea.2.2.2.2.2
      refine .inr (.inr (expanded_type faithful exp ?_))
      simp [expandItemAt, ordinary_target get, read]
      all_goals rfl
    | _ => exact .inl (fun _ _ => rfl)

/-! ## Written fields -/

theorem written_field {sc : NameScope} {f : Field}
    (hf : f ∈ (elaborate sc sc.d).allFields) :
    ∃ x ∈ sc.d.fields, WrittenItem sc none x.site x.ty ∧ f.ty = elabTy! sc none x.ty := by
  have source : ∃ x ∈ sc.d.fields, f.ty = elabTy! sc none x.ty := by
    simp only [Decl.allFields, elaborate, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hf
    rcases hf with ⟨x, ⟨hx, _⟩, rfl⟩ | ⟨v, ⟨name, _, rfl⟩, mem⟩
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact ⟨x, (List.mem_filter.mp hx).1, rfl⟩
  obtain ⟨x, hx, eq⟩ := source
  refine ⟨x, hx, .inl ?_, eq⟩
  have mem : ((none : Point), x.ty, x.site) ∈ sc.d.fields.map
      (fun y => ((none : Point), y.ty, y.site)) := List.mem_map.mpr ⟨x, hx, rfl⟩
  simp only [expansionItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, mem, or_true, true_or]

private theorem projected_fields (ea : ExpandedArguments) (lr : LookupByRoleOnly)
    (formed : Formed pr l3 p)
    {d : Decl} (h : Projected pr l3 p (.named (.program m name) ts cs fs))
    (found : (Inventory.ofProgram pr l3 p).find? (.program m name) = some d)
    {f : Field} (hf : f ∈ d.allFields) :
    Projected pr l3 p (f.ty.subst ts cs fs) ∨
      ownedStepTys (Inventory.ofProgram pr l3 p) (f.ty.subst ts cs fs) = [] := by
  obtain ⟨xs, gen, prepared, rfl, rfl⟩ := projected_named h
  obtain ⟨sc, src, rfl, kinds⟩ := prepared m name xs (.self _) d found
  obtain ⟨x, _, item, eq⟩ := written_field hf
  have checked : ApplicationChecks sc ∧ sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p := by
    obtain ⟨mod, hm, file, decl, hd, _, _, rfl⟩ := src
    exact ⟨(ea.1 pr l3 p mod hm (formed.arguments mod hm).1).2 file decl hd, rfl, rfl, rfl⟩
  obtain ⟨checks, prEq, l3Eq, pEq⟩ := checked
  have args : ArgumentsPass sc.pr sc.l3 sc.p := by
    rw [prEq, l3Eq, pEq]
    exact formed.arguments
  have source : SourceFormat sc.p := by rw [pEq]; exact formed.source
  obtain ⟨ys, hy, _⟩ := (checks.complete args source.shape).1 none x.site x.ty item
  rw [eq]
  rcases read_field (inv := Inventory.ofProgram pr l3 p) ea lr hy with
    leaf | ⟨j, param⟩ | ⟨a, ha, part⟩
  · exact .inr (leaf _ _)
  · rw [param, Ty.subst]
    by_cases hj : j < (typeParts xs).length
    · exact .inl (projected_args (id := .program m name) (cs := constants xs)
        ⟨_, gen, prepared, rfl⟩ (getD_mem hj (.param j)))
    · right
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none, ownedStepTys]
  have use : ArgumentUse sc x.site a := .inr (.inl ⟨none, x.ty, item, ys, hy, ha⟩)
  have ready (v : Argument) (hv : v ∈ xs) : Ready pr l3 p v :=
    fun i n us sub => prepared i n us (.nominal _ _ _ _ hv sub)
  have mem : (sc.f, sc.d) ∈ moduleDecls sc.p sc.m := by
    obtain ⟨mod, _, file, decl, hd, _, _, rfl⟩ := src
    exact hd
  have scope := source.useBindings (sc := sc) (source.genericParams (sc := sc) mem) x.site a
  have projected := (checks.kinds args).uses.projection _ _ use scope
  obtain ⟨b, hb, rb⟩ := instantiate ea formed.declarations prEq l3Eq pEq kinds ready a projected
  refine .inl ⟨b, .field m name sc xs x.site a b src gen (.inr use) hb, rb, ?_⟩
  rw [(ea.2.2.2.1 xs a b hb).2, part, Option.map_some]

end PartTypes
end Kernel.L3

namespace Kernel
open L3.PartTypes

/-- Part 13e. Finite field generation covers the parts of a formal
instance. Substitution adds only paths inside the actual arguments. -/
theorem partTypesFromFields_of (ea : ExpandedArguments) (lr : LookupByRoleOnly) :
    PartTypesFromFields := by
  intro pr l3 p formed finite t applied
  apply L3.Cover.finiteSet
  refine all_parts formed.declarations ?_ applied
  intro m name us ds gs arity
  obtain ⟨root, ok, gen, eq⟩ := seed ea arity
  refine ⟨root, ok, projected_cover formed.declarations.1 (projected_finite finite) ?_ ?_ gen, eq⟩
  · exact fun _ _ _ h _ mem => projected_args h mem
  · exact fun _ _ _ _ _ h hd _ hf => projected_fields ea lr formed h hd hf

end Kernel
