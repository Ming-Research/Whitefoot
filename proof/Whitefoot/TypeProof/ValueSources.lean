import Whitefoot.TypeProof.Arguments
import Whitefoot.TypeProof.ModuleInputCompose
import Whitefoot.TypeProof.Names
import Whitefoot.TypeProof.RootBoundary
import Whitefoot.TypeProof.RootProjection
import Whitefoot.TypeProof.RootReceivers
import Whitefoot.TypeProof.RootRows
import Whitefoot.TypeProof.ScopeTypes

/-! # Types of the values of a reachable instance

A value's type keeps the open type its declaration records, which lies in
the declaration's domain, and the same type at the instance. What the closed
type satisfies is left open here: the view asks that its nominals are
requested, and a successful entry also asks that it is concrete. The supply
of written arguments, signatures, constants and fields is the same for both. -/

namespace Kernel.L3.RootValues

open Modules (Params DeclRef CallW ExprW StmtW)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {start : DeclRef}
  {Q : Ty → Prop} {C : NameScope → Instance → CArg → Prop}
  {i : Instance} {sc : NameScope} {t : Ty} {a b : Argument} {s : Modules.Site}
  {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}

/-- Keep the open type for projection and substitution, and what holds of
the closed type at this instance. -/
structure InstanceType (pr : Params) (l3 : L3Params) (p : Modules.Program) (Q : Ty → Prop)
    (sc : NameScope) (i : Instance) (t : Ty) : Prop where
  domain : Scope.domain sc (Inventory.ofProgram pr l3 p) t
  closed : Q (AtInstance i t)

/-- Where a type of a reachable instance is written before substitution: in
its body, in a type its signature or a constant infers, in its own arguments,
or in a field of a nominal it requests. -/
inductive Supplier (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) (b : Argument) :
    Prop where
  | written (sc : NameScope) (s : Modules.Site) (a : Argument) : Defined pr l3 p i.fn sc →
      Use sc s a → substitute i.args a = some b → Supplier pr l3 p i b
  | inferred (s : Modules.Site) : Inferred pr l3 p i s b → Supplier pr l3 p i b
  | argument (sc : NameScope) : boundaryScope pr l3 p i.fn = some sc → b ∈ i.args → Supplier pr l3 p i b
  | nested (parent : NominalDemand) (s : Modules.Site) (a : Argument) : Requested pr l3 p i parent →
      Use parent.scope s a → substitute parent.args a = some b → Supplier pr l3 p i b

/-- What one accepted program and its entry give the value types: the checks
of the program, the complete arguments of its reachable instances, and that
`Q` and `C` hold of supplied types and consts and pass to their parts. -/
structure Supply (pr : Params) (l3 : L3Params) (p : Modules.Program) (start : DeclRef)
    (Q : Ty → Prop) (C : NameScope → Instance → CArg → Prop) : Prop where
  passed : ∃ sel u, ModulesPass pr l3 sel p u
  inputs : ExternalResults pr l3 p
  arguments : ArgumentsPass pr l3 p
  applications : UnitApplications pr l3 p
  decls : Declarations (Inventory.ofProgram pr l3 p)
  fields : FieldProjection pr l3 p
  types : BoundaryConstTypes
  entry : Entry pr l3 p start
  literal : ∀ {i}, Reachable pr l3 p start i → closedArgs i.args = true
  applied : ∀ {i}, Reachable pr l3 p start i →
    ∀ t ∈ keyTypes i.args, Applied (Inventory.ofProgram pr l3 p) t
  kinds : ∀ {i sc}, Reachable pr l3 p start i →
    Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc →
    i.args.map Argument.kind = header sc
  full : ∀ {i d}, Reachable pr l3 p start i → Requested pr l3 p i d →
    fullArgument d.scope [] d.term = true
  actual : ∀ {i a t}, Reachable pr l3 p start i → Supplier pr l3 p i a → typePart a = some t →
    Applied (Inventory.ofProgram pr l3 p) t → Scoped 0 0 t → Q t
  const : ∀ {i sc s a}, Reachable pr l3 p start i → Defined pr l3 p i.fn sc →
    Use sc s (.constant a) → ConstScoped (Scope.ncOf sc) a → C sc i a
  constScoped : ∀ {sc i a}, C sc i a → ConstScoped (Scope.ncOf sc) a
  builders : ∀ sc i, RootRows.Builders (Inventory.ofProgram pr l3 p)
    (InstanceType pr l3 p Q sc i) (C sc i)
  arg : ∀ {id ts cs fs t}, Q (.named id ts cs fs) → t ∈ ts → Q t
  run : ∀ {b t}, Q (.run b t) → Q t
  constArg : ∀ {sc i id ts cs fs a}, InstanceType pr l3 p Q sc i (.named id ts cs fs) → a ∈ cs → C sc i a
  needed : ∀ {m n ts cs fs}, Q (.named (.program m n) ts cs fs) →
    ∃ a, Needed pr l3 p start a ∧ typePart a = some (.named (.program m n) ts cs fs)

theorem Supply.atInstance (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (kinds : i.args.map Argument.kind = header sc)
    (h : Scope.domain sc (Inventory.ofProgram pr l3 p) t) :
    Applied (Inventory.ofProgram pr l3 p) (AtInstance i t) ∧ Scoped 0 0 (AtInstance i t) :=
  applied_at (facts.literal reach) (facts.applied reach) kinds h

/-- Substitution commutes with the projection of a supplied argument. -/
theorem Supply.supplied (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (kinds : i.args.map Argument.kind = header sc)
    (dom : Scope.domain sc (Inventory.ofProgram pr l3 p) t) (src : Supplier pr l3 p i b)
    (proj : typePart a = some t) (sub : substitute i.args a = some b) :
    InstanceType pr l3 p Q sc i t := by
  obtain ⟨app, scope⟩ := facts.atInstance reach kinds dom
  have part : typePart b = some (AtInstance i t) := by
    rw [(argumentSubstitution _ _ _ sub).2, proj]
    rfl
  exact ⟨dom, facts.actual reach src part app scope⟩

theorem Supply.argument (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (defined : Defined pr l3 p i.fn sc) (items : Scope.Items sc (Inventory.ofProgram pr l3 p))
    (used : ArgumentUse sc s a) (proj : typePart a = some t) : InstanceType pr l3 p Q sc i t := by
  have kinds := facts.kinds reach (.inl defined)
  obtain ⟨b, sub⟩ := substitute_exists kinds (items.full s a used)
  exact facts.supplied reach kinds (items.valid s a used t proj)
    (.written sc s a defined (.inr used) sub) proj sub

theorem Supply.typeArg (facts : Supply pr l3 p start Q C)
    (h : InstanceType pr l3 p Q sc i (.named id ts cs fs)) (ht : t ∈ ts) :
    InstanceType pr l3 p Q sc i t := by
  refine ⟨⟨(applied_named.mp h.domain.1).2.1 _ ht, (scoped_named.mp h.domain.2).1 _ ht⟩, ?_⟩
  have closed := h.closed
  rw [AtInstance, Ty.subst, substList_eq_map] at closed
  exact facts.arg closed (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-! ## Selection at the full request of the receiver -/

/-- The declaration found by field lookup is the one that supplied the
request. Uniqueness here concerns the declaration, not its arguments. -/
theorem Supply.programField (facts : Supply pr l3 p start Q C) {m n decl f}
    (parent : Q (.named (.program m n) ts cs fs))
    (found : (Inventory.ofProgram pr l3 p).find? (.program m n) = some decl) (mem : f ∈ decl.allFields)
    (applied : Applied (Inventory.ofProgram pr l3 p) (f.ty.subst ts cs fs))
    (scope : Scoped 0 0 (f.ty.subst ts cs fs)) : Q (f.ty.subst ts cs fs) := by
  obtain ⟨_, ⟨j, demand, reach, requested, rfl⟩, part⟩ := facts.needed parent
  simp only [NominalDemand.term, typePart, Option.some.injEq, Ty.named.injEq, DeclId.program.injEq] at part
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := part
  obtain ⟨_, source⟩ := requested_source requested
  have kinds := requested_header inventoryConditionsGiveOnce facts.arguments source
    (facts.full reach requested)
  have eq : decl = elaborate demand.scope demand.scope.d := by
    have ref := (PartTypes.program_entry found).1
    apply PartTypes.unique_decl facts.decls.2.1.1 (find_mem found)
    apply List.mem_append.mpr
    right
    refine List.mem_filterMap.mpr ⟨_, source.1, ?_⟩
    dsimp only
    rw [ref, ← source.2.1]
  rw [eq] at mem
  have fields := facts.fields _ _ _ source.1
  dsimp only at fields
  rw [← source.2.1] at fields
  obtain ⟨w, _, a, b, _, _, use, _, sub, proj⟩ := fields demand.args kinds f mem
  exact facts.actual reach (.nested demand _ a requested use sub) proj applied scope

theorem Supply.field (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (kinds : i.args.map Argument.kind = header sc) {name variant u ro owner}
    (ready : InstanceType pr l3 p Q sc i t)
        (get : fieldOf (Inventory.ofProgram pr l3 p) t name variant = some (u, ro, owner)) :
    InstanceType pr l3 p Q sc i u := by
  cases t with
  | named d us ds gas =>
    obtain ⟨⟨decl, hd, nt, nc, nf⟩, _⟩ := applied_named.mp ready.domain.1
    obtain ⟨f, mem, rfl⟩ := Scope.field_mem hd get
    have row := find_mem hd
    obtain ⟨own, decls⟩ := facts.decls.1
    rw [decls] at row
    rcases List.mem_append.mp row with fixed | program
    · exact RootRows.template (facts.builders sc i) (fun _ hx => facts.typeArg ready hx)
        (fun _ hx => facts.constArg ready hx)
        (Nat.le_of_eq nt.symm) (RootRows.fixedField facts.decls.1 fixed mem ds.length)
    obtain ⟨⟨m, n, decl'⟩, _, eq⟩ := List.mem_map.mp program
    have head : d = .program m n := (congrArg Prod.fst eq).symm
    subst d
    have domain := Scope.field facts.decls ready.domain get
    obtain ⟨app, inScope⟩ := facts.atInstance reach kinds domain
    refine ⟨domain, ?_⟩
    rcases nc with count | ⟨_, _, _, bad, _⟩
    · obtain ⟨openField, fns⟩ := (facts.decls.2.2.2 _ _ (find_mem hd) f mem).2
      rw [← nt, ← count] at openField
      rw [← nf] at fns
      have receiver := ready.closed
      rw [AtInstance, Ty.subst, substList_eq_map, fnSubstList_eq_map] at receiver
      rw [AtInstance, subst_comp _ _ _ openField fns] at app inScope ⊢
      exact facts.programField receiver hd mem app inScope
    · cases bad
  | _ => cases get

theorem Supply.rules (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (kinds : i.args.map Argument.kind = header sc) :
    Scope.Rules (Inventory.ofProgram pr l3 p) (InstanceType pr l3 p Q sc i) := by
  refine ⟨(facts.builders sc i).unit, (facts.builders sc i).int 64 false rfl, ?_, ?_,
    fun h get => facts.field reach kinds h get⟩
  · intro d u us ds gas ready
    exact facts.typeArg ready List.mem_cons_self
  · intro b u ready
    have closed := ready.closed
    rw [AtInstance, Ty.subst] at closed
    exact ⟨ArgumentType.run.mp ready.domain, facts.run closed⟩

/-! ## External results at a written expression -/

theorem external {m f d} (given : ExternalResults pr l3 p)
    (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {j : Nat} {s : StmtW} {x : ExprW} (pos : (j, s) ∈ Modules.indexed d.stmts)
    (mem : x ∈ s.exprs) :
    externalAt (typeDecl (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2 j x = true := by
  unfold ExternalResults externalResults at given
  have decl := List.all_eq_true.mp (List.all_eq_true.mp given m hm) (f, d) hd
  have stmts := (Bool.and_eq_true_iff.mp decl).2
  exact List.all_eq_true.mp (List.all_eq_true.mp stmts (j, s) pos) x mem

variable {last : TCtx} {j : Nat} {c : CallW}

def Actuals (P : Ty → Prop) (C : CArg → Prop) (sc : NameScope) (j : Nat) (c : CallW) : Prop :=
  ∀ xs, (expandArgs sc (some j) c.site c.targs).1 = some xs →
    (∀ u ∈ XArg.types xs, P u) ∧ ∀ a ∈ XArg.consts xs, C a

/-- The declaration's own reports, even when the caller is in a
different module. -/
structure Reading (pr : Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop where
  checked : CheckedScope sc (Inventory.ofProgram pr l3 p)
  items : Scope.Items sc (Inventory.ofProgram pr l3 p)
  reports : DeclarationReports sc
  shape : SourceRecord.shape sc.d = true
  program : sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p

theorem Supply.reading (facts : Supply pr l3 p start Q C) {m f d} (home : m ∈ p.unitModules)
    (mem : (f, d) ∈ moduleDecls p m) : Reading pr l3 p (NameScope.of pr l3 p m f d) := by
  obtain ⟨sel, u, passed⟩ := facts.passed
  have checked := Names.checkedScope home (facts.arguments m home).1 mem
  have reports := (moduleReportSources _ _ sel _ u passed m home).2.declarations f d mem
  obtain ⟨_, _, fd⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, hd, eq⟩ := List.mem_map.mp fd
  cases eq
  exact ⟨checked, Scope.itemsOf (facts.applications m home f d mem) facts.arguments passed.source checked, reports,
    passed.source.shape _ _ hd, rfl, rfl, rfl⟩

/-- Either declaration of a reachable function is one a module of the unit reads. -/
theorem Supply.scope (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (atDecl : Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc) :
    ScopeOf pr l3 p i.fn sc := by
  obtain ⟨_, _, passed⟩ := facts.passed
  obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
  rcases atDecl with body | hb
  · exact reachable_definition_scope bound facts.entry reach body
  · have home : GeneratedProof.SelectedHead p (.function i.fn) := by
      intro m n eq
      exact reachable_module bound facts.entry reach m n (GeneratedProof.Head.function.inj eq)
    exact GeneratedProof.boundary_scope home hb

theorem Supply.atScope (facts : Supply pr l3 p start Q C) {r} (scope : ScopeOf pr l3 p r sc) :
    Reading pr l3 p sc := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  exact facts.reading hm hd

theorem Reading.clean (reading : Reading pr l3 p sc) : writtenType8Faults sc
    (Inventory.ofProgram pr l3 p) = [] := by
  rw [reading.checked.2.2.2.2.2]
  exact (Scope.argumentChecks reading.reports.arguments).2

/-! ## Declaration types and the element of a reference -/

/-- Even with an implementation in a different record, the inventory
contains the function. It drops a definition only for an interface
declaration with the same name. -/
theorem bodyBoundary {r} (body : Defined pr l3 p r sc) :
    ∃ dst, boundaryScope pr l3 p r = some dst := by
  obtain ⟨m, f, d, h, rfl⟩ := body
  cases r with
  | prel => cases h
  | decl n name =>
    obtain ⟨same, hf, hd, named, kind, _⟩ := definitionRecord h
    subst m name
    have mem : (f, d) ∈ moduleDecls p n :=
      List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
    let declared := (moduleDecls p n).filter fun x =>
      Modules.isInterface x.1 && !p.isBundleModule n && x.2.kind == .func
    have hit : ∃ x ∈ Modules.inventory p n, (x.2.name == d.name && x.2.kind == .func) = true := by
      cases hdcl : declared.any (·.2.name == d.name) with
      | false =>
        refine ⟨(f,d), List.mem_filter.mpr ⟨mem, ?_⟩, by simp [kind]; rfl⟩
        change (_ || !(declared.any (·.2.name == d.name))) = true
        simp [hdcl]
      | true =>
        obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp hdcl
        obtain ⟨written, ok⟩ := List.mem_filter.mp hx
        obtain ⟨i, fn⟩ := Bool.and_eq_true_iff.mp ok
        have intf := (Bool.and_eq_true_iff.mp i).1
        exact ⟨x, List.mem_filter.mpr ⟨written, by simp [intf]⟩, Bool.and_eq_true_iff.mpr ⟨eq, fn⟩⟩
    rw [boundaryScope]
    cases found : (Modules.inventory p n).find? (fun x => x.2.name == d.name && x.2.kind == .func) with
    | none =>
      obtain ⟨x, hx, ok⟩ := hit
      have no := List.find?_eq_none.mp found x hx
      simp [ok] at no
    | some fd =>
      obtain ⟨file, decl⟩ := fd
      exact ⟨NameScope.of pr l3 p n file decl, by simp [inventoryScope, found]⟩

/-- A type parameter's actual is a subterm of the full call. It need
not be the type of any separate expression in the callee. -/
theorem Supply.param (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (atDecl : Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc)
    (k : Nat) (dom : Scope.domain sc (Inventory.ofProgram pr l3 p) (.param k)) :
        InstanceType pr l3 p Q sc i (.param k) := by
  have kinds := facts.kinds reach atDecl
  have someBoundary : ∃ dst, boundaryScope pr l3 p i.fn = some dst :=
    atDecl.elim bodyBoundary (fun h => ⟨sc, h⟩)
  obtain ⟨dst, hb⟩ := someBoundary
  have bound : k < (typeParts i.args).length := by
    rw [(argument_counts i.args).1, kinds, PartTypes.header_types]
    exact dom.2.1 k (by simp [Ty.paramsIn])
  have part : AtInstance i (.param k) ∈ typeParts i.args := getD_mem bound (.param k)
  obtain ⟨a, ha, proj⟩ := PartTypes.mem_typeParts part
  obtain ⟨app, scope⟩ := facts.atInstance reach kinds dom
  exact ⟨dom, facts.actual reach (.argument dst hb ha) proj app scope⟩

open Modules (Param TyW Site)

variable {s : Site} {w : TyW} {x : Param}

private theorem paramOfReferent {P : Ty → Prop}
    (unwrap : ∀ {b u}, P (.run b u) → P u)
    (h : Scope.Referent P (elabTy! sc none x.ty))
    (position : (x.kind == "&") = false → ∀ b u, elabTy sc none s x.ty ≠ .ok (.run b u)) :
    Scope.Has P (paramMT sc x) := by
  have ordinary (owned : (x.kind == "&") = false) (b : Bool) (u : Ty)
      (eq : elabTy! sc none x.ty = .run b u) : False := by
    apply position owned b u
    have same := PartTypes.type_site sc none default s x.ty
    unfold elabTy! at eq
    cases get : elabTy sc none default x.ty <;> rw [get] at eq <;> cases eq
    rw [get] at same
    cases a : elabTy sc none s x.ty <;> rw [a] at same <;> cases same
    rfl
  unfold paramMT
  cases read : declaredTy sc x.ty with
  | none => trivial
  | some t =>
  have same := declaredTy_some read
  rw [same] at h
  dsimp only
  split
  · rcases h with h | ⟨b, u, rfl, elem⟩
    · cases t <;> first | exact h | exact unwrap h
    · exact elem
  · rename_i owned
    rcases h with h | ⟨b, u, rfl, _⟩
    · exact h
    · exact (ordinary (by simpa using owned) b u same).elim

/-- An interface result or function formal is checked in its own
signature, including when the value is subsequently discarded. -/
theorem Reading.resultNoRun (reading : Reading pr l3 p sc)
    (mem : (s, x, true) ∈ sc.d.signatureTypeRoots) (b : Bool) (u : Ty) :
    elabTy sc none s x.ty ≠ .ok (.run b u) := by
  intro ok
  have clean := reading.clean
  unfold writtenType8Faults at clean
  simp only [List.append_eq_nil_iff] at clean
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  have test := List.flatMap_eq_nil_iff.mp clean.1.1.2 _ (Scope.indexedMem get)
  have form := form_of_elab ok
  cases b <;> simp [signatureType8Faults, form, type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at test
  all_goals split at test <;> cases test

/-- A header type names only function parameters of its header. -/
theorem Reading.headerFns (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (mem : x ∈ sc.d.header.params ++ sc.d.header.results) :
    Scope.Has (fun t => ∀ k ∈ t.fnParams, k < (header sc).count .fn) (paramMT sc x) := by
  let P := fun t : Ty => ∀ k ∈ t.fnParams, k < (header sc).count .fn
  have written := Scope.headerItem x mem
  refine paramOfReferent (P := P) (s := sc.d.site) (fun {b u} h => by simpa [P, Ty.fnParams] using h) ?_
    (TypingState.headerNoRun reading.reports.typing mem)
  refine Scope.writtenReferent argumentEncoding lookupUnique lookupByRoleOnly reading.checked
    reading.items written (by simp [P, Ty.fnParams]) (fun k _ => by simp [P, Ty.fnParams]) ?_
  intro a item u part
  exact ModuleFields.fnParams_bound
    (reading.items.full _ a (.inr (.inl ⟨none, x.ty, written, item⟩))) part

theorem Reading.headerType (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i)
    (atDecl : Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc)
    (mem : x ∈ sc.d.header.params ++ sc.d.header.results) : Scope.Has (InstanceType pr l3 p Q sc i)
        (paramMT sc x) := by
  have kinds := facts.kinds reach atDecl
  have written := Scope.headerItem x mem
  refine paramOfReferent (s := sc.d.site) (facts.rules reach kinds).run ?_
    (TypingState.headerNoRun reading.reports.typing mem)
  refine Scope.writtenReferent argumentEncoding lookupUnique lookupByRoleOnly reading.checked
    reading.items written (facts.builders sc i).unit (facts.param reach atDecl) ?_
  intro a item u part
  have used : ArgumentUse sc sc.d.site a := .inr (.inl ⟨none, x.ty, written, item⟩)
  rcases atDecl with body | hb
  · exact facts.argument reach body reading.items used part
  · have sig : SignatureItem sc a :=
      .inr ⟨x.ty, List.mem_append_left _ (List.mem_map.mpr ⟨x, mem, rfl⟩), item⟩
    have dom := reading.items.valid _ _ used u part
    obtain ⟨arg, sub⟩ := substitute_exists kinds (reading.items.full _ _ used)
    exact facts.supplied reach kinds dom (.inferred _ (.signature sc a arg hb sig sub)) part sub

theorem Reading.written (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc)
    (mem : WrittenItem sc none s w) : Scope.Referent (InstanceType pr l3 p Q sc i) (elabTy! sc none w) :=
  Scope.writtenReferent argumentEncoding lookupUnique lookupByRoleOnly reading.checked reading.items mem
    (facts.builders sc i).unit (facts.param reach (.inl body)) fun _ item _ =>
      facts.argument reach body reading.items (.inr (.inl ⟨none, w, mem, item⟩))

theorem Reading.formal (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc) {g}
    (get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c = some (.formal g)) :
    Scope.CallFacts (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p) last (some j) c
        (some (.formal g)) := by
  intro sig found z hz
  have mem := Scope.formalWritten get
  have kinds := facts.kinds reach (.inl body)
  refine paramOfReferent (s := sc.d.site) (facts.rules reach kinds).run
    (reading.written facts reach body (Scope.formalItem mem found z hz)) fun _ => reading.resultNoRun ?_
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sig, List.mem_filterMap.mpr ⟨g, mem, found⟩,
    List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩)⟩)

theorem Reading.suffix (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc)
    {stmt : StmtW} {expr : ExprW} {text}
    (pos : (j, stmt) ∈ Modules.indexed sc.d.stmts) (he : expr ∈ stmt.exprs)
    (lit : Modules.AtomW.lit text w s ∈ expr.atoms) :
    Scope.AtomSource (InstanceType pr l3 p Q sc i) sc (some j) (.lit text w s) := by
  intro t read
  have written := Scope.suffixItem pos he lit read
  have shape := reading.shape
  unfold SourceRecord.shape at shape
  have stmts := (Bool.and_eq_true_iff.mp shape).2
  have atoms := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts stmt (Scope.ofIndexed pos))).1
  have valid : SourceRecord.literal text w = true :=
    List.all_eq_true.mp atoms _ (List.mem_flatMap.mpr ⟨expr, he, lit⟩)
  have same : referentItems sc (some j) s w = [w] := by
    unfold SourceRecord.literal at valid
    split at valid <;>
      first | exact Scope.bare_referent reading.items written read | rfl | contradiction
  exact Scope.readOrdinary argumentEncoding lookupUnique reading.checked reading.items written read same
    (facts.param reach (.inl body)) fun a item _ =>
      facts.argument reach body reading.items (.inr (.inl ⟨some j, w, written, item⟩))

theorem Reading.localRecord (reading : Reading pr l3 p sc) : Scope.RecordAt sc sc :=
  ⟨sc.m, reading.checked.1, sc.f, sc.d, reading.checked.2.1, reading.checked.2.2.1⟩

theorem Reading.other (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C) {dst}
    (record : Scope.RecordAt sc dst) : Reading pr l3 p dst := by
  obtain ⟨ePr, eL3, eP⟩ := reading.program
  unfold Scope.RecordAt at record
  rw [ePr, eL3, eP] at record
  obtain ⟨m, hm, f, d, hd, rfl⟩ := record
  exact facts.reading hm hd

/-- A named constant is closed in its own declaration. Empty
substitution evaluates its closed expressions once. Substituting the
reader's vector afterwards cannot change that result. -/
theorem Reading.constant (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc) {m n dst}
    (read : (s, dst) ∈ constantSources sc) (found : constantScope sc m n = some dst) :
    Scope.Target (InstanceType pr l3 p Q sc i) ((elabTy! dst none dst.d.constTy).subst [] [] []) := by
  obtain ⟨_, _, pass⟩ := facts.passed
  obtain ⟨_, v⟩ := reading.localRecord.selected
  obtain ⟨record, kind⟩ := Scope.constantRecord found (by
    simp only [Modules.Program.unitModules, v.formed]
    exact (v.constant read).home)
  have others := reading.other facts record
  have noParams := record.noGenerics (by rw [reading.program.2.2]; exact pass.source) (.inl kind)
  by_cases empty : dst.d.constTy = []
  · rw [empty]
    exact (facts.builders sc i).unit
  have item := Scope.constantItem empty
  let P := fun t : Ty => InstanceType pr l3 p Q sc i (t.subst [] [] [])
  have h : Scope.Referent P (elabTy! dst none dst.d.constTy) := by
    refine Scope.writtenReferent argumentEncoding lookupUnique lookupByRoleOnly others.checked
      others.items item (facts.builders sc i).unit ?_ ?_
    · intro k dom
      exact (Nat.not_lt_zero k ((Scope.emptyScope noParams dom).1 k (by simp [Ty.paramsIn]))).elim
    intro a mem u proj
    have used : ArgumentUse dst dst.d.site a := .inr (.inl ⟨none, _, item, mem⟩)
    have dom := others.items.valid _ _ used u proj
    have kinds : ([] : List Argument).map Argument.kind = header dst := by
      unfold header
      rw [noParams]
      rfl
    obtain ⟨b, sub⟩ := substitute_exists kinds (others.items.full _ _ used)
    have part := (argumentSubstitution _ _ _ sub).2
    rw [proj] at part
    have openScope : Scoped ([] : List Ty).length ([] : List CArg).length u :=
      Scope.emptyScope noParams dom
    have ready : Q (u.subst [] [] []) := facts.actual reach
      (.inferred _ (.constant sc _ dst a b body read mem sub)) part
      (dom.1.subst (σ := []) (φ := []) (by simp) [] (by simp))
      (openScope.subst (φ := []) (by simp) (by simp) (by simp))
    have noFns : ∀ k ∈ u.fnParams, k < ([] : List FnTy).length := by
      intro k hk
      have bound := ModuleFields.fnParams_bound (others.items.full _ _ used) proj k hk
      rw [← kinds] at bound
      exact bound
    refine ⟨Scope.closed noParams dom, ?_⟩
    rw [AtInstance, subst_comp _ _ _ openScope noFns]
    simp only [List.map_nil]
    exact ready
  rcases h with h | ⟨b, u, eq, elem⟩
  · exact (facts.rules reach (facts.kinds reach (.inl body))).target h
  · rw [eq]
    exact elem

/-! ## Introduced members -/

open Modules (Generic)

private def binderArgs (sc : NameScope) (bs : List String) : List Argument :=
  bs.map fun b => if Modules.isTypeId b then Argument.typeParam (typeParamIndex sc.d b)
    else .constant (.param (constParamIndex sc.d b))

private theorem interfaceHeader {dst : NameScope}
    (legal : ∀ h ∈ dst.d.header.generics, h.kind = "" ∨ h.kind = "const") :
    header dst = dst.d.header.generics.map (fun h => if h.kind == "" then Kind.ty else .const) := by
  unfold header paramHeads
  conv => rhs; rw [← PartTypes.indexed_snd dst.d.header.generics]
  have all : ∀ y ∈ Modules.indexed dst.d.header.generics, y.2.kind = "" ∨ y.2.kind = "const" :=
    fun y hy => legal _ (List.of_mem_zip hy).2
  generalize Modules.indexed dst.d.header.generics = ys at all ⊢
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨i, h⟩ := y
    have tail := ih fun z hz => all z (List.mem_cons_of_mem _ hz)
    have kind : h.kind = "" ∨ h.kind = "const" := all _ List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, tail]
    rcases kind with k | k <;> simp [k, ParamHead.kind]

private theorem binderOrder (sc : NameScope) {gs : List Generic} {bs : List String}
    (len : bs.length = gs.length)
    (kinds : ((gs.zip bs).any fun (h, b) => (h.kind == "") != Modules.isTypeId b) = false) :
    (binderArgs sc bs).map Argument.kind = gs.map (fun h => if h.kind == "" then Kind.ty else .const) := by
  unfold binderArgs
  induction gs generalizing bs with
  | nil => cases bs <;> first | rfl | contradiction
  | cons g gs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff] at kinds
      simp only [List.map_cons, ih len kinds.2]
      cases ty : Modules.isTypeId b <;> cases kind : g.kind == "" <;>
        simp [ty, kind, Argument.kind] at kinds ⊢

private theorem typeForwards (sc : NameScope) (gi : Nat) (g : Generic) :
    typeParts (forwards sc gi g) =
      (g.binders.filter Modules.isTypeId).map fun b => Ty.param (typeParamIndex sc.d b) := by
  have empty (xs : List Argument) (hf : ∀ x ∈ xs, typePart x = none) : typeParts xs = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [typeParts, hf x List.mem_cons_self, ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))]
      rfl
  rw [forwards, PartTypes.typeParts_append,
    empty ((Modules.indexed (fnBinders sc)).filterMap _) ?_, List.append_nil]
  · induction g.binders with
    | nil => rfl
    | cons b bs ih =>
      cases ty : Modules.isTypeId b <;> simp [ty, typeParts, typePart, ih]
  · intro a ha
    obtain ⟨⟨j, n⟩, _, eq⟩ := List.mem_filterMap.mp ha
    dsimp only at eq
    split at eq <;> cases eq
    rfl

private theorem Reading.order (reading : Reading pr l3 p sc) {g : Generic} {r dst}
    (other : Reading pr l3 p dst) (record : Scope.RecordAt sc dst)
    (mem : g ∈ sc.d.header.generics) (scope : groupScope sc g = some (r, dst)) :
    (binderArgs sc g.binders).map Argument.kind = header dst := by
  obtain ⟨_, _, _, iface⟩ := Scope.groupDecl scope
  obtain ⟨_, _, passed⟩ := facts.passed
  have legal := record.genericKinds (by rw [reading.program.2.2]; exact passed.source.shape) iface
  obtain ⟨params, len, kinds⟩ := Scope.groupInputs
    (Scope.argumentChecks reading.reports.arguments).1 mem scope legal
    (Scope.argumentChecks other.reports.arguments).1
  rw [interfaceHeader params]
  exact binderOrder sc len kinds

/-- A member signature is read at its interface. The introduction
renames the type and const binders and then appends the members.
Substitution of a full written argument therefore has every position
it needs, function positions included. -/
theorem Reading.member (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc) {r iface name}
    (get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c = some (.member r iface name)) :
    Scope.CallFacts (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p) last (some j) c
        (some (.member r iface name)) := by
  intro mem hm gi g app src source z hz
  have inside := Scope.memberIntro app
  obtain ⟨hg, kind⟩ := Scope.fromIntro inside
  have index := indexed_iff.mp (List.mem_filter.mp inside).1
  obtain ⟨dst, scope⟩ := Scope.memberGroup inside
  obtain rfl := Scope.memberScope lookupExtendsResolve get scope source
  have same : dst.d = iface := by
    obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp source
    rfl
  rw [← same] at hm
  have record := Scope.groupRecord reading.localRecord hg scope
  have other := reading.other facts record
  have order := reading.order other record hg scope
  let args := forwards sc gi g
  have sizes : (typeParts args).length = (boundsOf dst dst.d).length := by
    rw [(argument_counts args).1]
    have count : (header dst).count .ty = (boundsOf dst dst.d).length := PartTypes.header_types dst
    rw [← count, ← order]
    dsimp only [args, forwards, binderArgs]
    rw [List.map_append, List.count_append]
    have no : Kind.ty ∉ (((Modules.indexed (fnBinders sc)).filterMap fun (j, n) =>
        if n.startsWith s!"#{gi}." then some (Argument.fnParam j) else none).map Argument.kind) := by
      intro h
      obtain ⟨a, ha, k⟩ := List.mem_map.mp h
      obtain ⟨⟨j, n⟩, _, eq⟩ := List.mem_filterMap.mp ha
      dsimp only at eq
      split at eq <;> cases eq
      cases k
    rw [List.count_eq_zero_of_not_mem no, Nat.add_zero]
  have kinds := facts.kinds reach (.inl body)
  have noFns : (header dst).count .fn = 0 := by
    rw [← order]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨a, ha, k⟩ := List.mem_map.mp h
    obtain ⟨b, _, eq⟩ := List.mem_map.mp ha
    split at eq <;> subst eq <;> cases k
  let P := fun t : Ty => InstanceType pr l3 p Q sc i (t.subst (typeParts args) (constants args) [])
  have result : Scope.Has P (paramMT dst z) := by
    refine paramOfReferent (P := P) (s := mem.site)
      (fun {b u} h => (facts.rules reach kinds).run (b := b)
        (t := u.subst (typeParts args) (constants args) []) h) ?_
      (fun _ => other.resultNoRun ?_)
    · have written := Scope.memberItem hm z hz
      refine Scope.writtenReferent argumentEncoding lookupUnique lookupByRoleOnly other.checked
        other.items written (facts.builders sc i).unit ?_ ?_
      · intro k dom
        have bound := dom.2.1 k (by simp [Ty.paramsIn])
        rw [← sizes] at bound
        have part := getD_mem bound (.param k)
        change InstanceType pr l3 p Q sc i ((typeParts args).getD k (.param k))
        rw [show args = forwards sc gi g from rfl, typeForwards] at part ⊢
        obtain ⟨b, hb, eq⟩ := List.mem_map.mp part
        rw [← eq]
        obtain ⟨has, ty⟩ := List.mem_filter.mp hb
        exact facts.param reach (.inl body) _ (Scope.binderType hg kind has ty)
      intro a item t part
      have full := other.items.full _ a (.inr (.inl ⟨none, z.ty, written, item⟩))
      have existsArg : ∃ b, substitute args a = some b := substitute_prefix order full
      obtain ⟨b, sub⟩ := existsArg
      have used : MemberUse sc sc.d.site b :=
        ⟨rfl, gi, g, index, r, dst, scope, mem, hm, z.ty, a,
          List.mem_map.mpr ⟨z, List.mem_append_right _ hz, rfl⟩, item, sub⟩
      have proj := (argumentSubstitution _ _ _ sub).2
      rw [part] at proj
      have none : ∀ k ∈ t.fnParams, False := fun k hk =>
        Nat.not_lt_zero k (noFns ▸ ModuleFields.fnParams_bound full part k hk)
      change InstanceType pr l3 p Q sc i (t.subst (typeParts args) (constants args) [])
      rw [subst_no_fns [] (fnParts args) none]
      exact facts.argument reach body reading.items (.inl used) proj
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨mem, hm,
        List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩)⟩)
  have out : Scope.Has (InstanceType pr l3 p Q sc i)
      ((paramMT dst z).subst (typeParts args) (constants args) []) := by
    cases h : paramMT dst z with
    | owned => rw [h] at result; exact result
    | ref k => rw [h] at result; cases k <;> exact result
    | unread _ => trivial
  dsimp only [args] at out
  rw [typeForwards, constants_forwards sc gi g kind] at out
  simpa only [constBinders, kind, beq_self_eq_true, ↓reduceIte, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using out

theorem Reading.expand (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (hc : (j, c) ∈ sc.d.writtenCalls) {ws xs}
    (mem : ∀ w ∈ ws, w ∈ c.bare ++ c.targs)
    (ok : (expandArgs sc (some j) c.site ws).1 = some xs) :
    ∃ as, Expands sc (some j) c.site ws as ∧ (∀ a ∈ as, ArgumentUse sc c.site a) ∧
      XArg.types xs = typeParts as ∧ XArg.consts xs = constants as ∧
      xs.map XArg.kindOf = as.map Argument.kind ∧
      ∀ φ, writtenFns sc (some j) c.site ws = some φ → φ = fnParts as := by
  obtain ⟨as, exp, uses⟩ := Scope.callExpansion hc argumentEncoding lookupUnique reading.checked
    reading.items reading.clean mem ok
  obtain ⟨ys, exactRead, tys, cs, _⟩ := encoding_faithful.2.2.2.2.1 _ _ _ _ _ exp
  obtain ⟨zs, again, kinds⟩ := encoding_faithful.expandedKinds exp
  rw [exactRead] at ok again
  cases ok
  cases again
  refine ⟨as, exp, uses, tys, cs, kinds, fun φ read => ?_⟩
  unfold writtenFns at read
  rw [(FullArguments.reads.exactly _ _ _ _ _).mpr exp] at read
  exact (Option.some.inj read).symm

theorem Reading.actuals (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (defined : Defined pr l3 p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) : Actuals (InstanceType pr l3 p Q sc i) (C sc i) sc j c := by
  intro xs ok
  obtain ⟨as, _, uses, tys, cs, _⟩ := reading.expand facts hc (fun _ h => List.mem_append_right _ h) ok
  rw [tys, cs]
  constructor
  · intro u hu
    obtain ⟨a, ha, proj⟩ := PartTypes.mem_typeParts hu
    exact facts.argument reach defined reading.items (uses a ha) proj
  · intro a ha
    have used := uses _ (GeneratedProof.constant_mem ha)
    have full : fullArgument sc (header sc) (.constant a) = true :=
      reading.items.full c.site _ used _ (.self _)
    rw [fullArgument, Scope.nconst] at full
    exact facts.const reach defined (.inr used) (Scope.constScope full)

theorem Reading.construct (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (defined : Defined pr l3 p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) {v}
    (get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c = some (.construct id v)) :
    Scope.Constructed (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p) (some j) c id := by
  intro _ _ xs read _ _ _ φ fns
  obtain ⟨as, exp, _, tys, cs, _, same⟩ := reading.expand facts hc
      (fun _ h => List.mem_append_left _ h) read
  have result : Construction sc c.site id as := by
    refine ⟨some j, c, .inl ⟨j, rfl, hc⟩, rfl, ⟨v, ?_⟩, exp⟩
    rw [reading.checked.2.2.2.2.2] at get
    exact get
  rw [tys, cs, same φ fns]
  exact facts.argument reach defined reading.items (.inr (.inr ⟨id, as, result, rfl⟩)) rfl

/-- The caller substitutes into a full function term. The reachable
callee has exactly the projections used in the typing substitution. -/
theorem Reading.sourceCall (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (defined : Defined pr l3 p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) {m f d xs}
    (get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c = some (.source m f d))
    (ok : (expandArgs sc (some j) c.site c.targs).1 = some xs) {φ}
    (fns : writtenFns sc (some j) c.site c.targs = some φ) :
    (∀ g ∈ φ, FnType (Inventory.ofProgram pr l3 p) (boundsOf sc sc.d) (Scope.ncOf sc) g) ∧
    φ.length = (xs.map XArg.kindOf).count .fn ∧
    ∃ ys, Reachable pr l3 p start ⟨.decl m d.name, ys⟩ ∧
      typeParts ys = (XArg.types xs).map (AtInstance i) ∧
      constants ys = (XArg.consts xs).map (CArg.subst (constants i.args)) ∧
      fnParts ys = φ.map (FnTy.subst (typeParts i.args) (constants i.args) (fnParts i.args)) := by
  obtain ⟨as, exp, uses, tys, cs, heads, same⟩ :=
    reading.expand facts hc (fun _ h => List.mem_append_right _ h) ok
  obtain rfl := same φ fns
  refine ⟨fun g hg => ?_, by rw [function_count, heads], ?_⟩
  · obtain ⟨a, ha, part⟩ := PartTypes.mem_fnParts hg
    exact reading.items.fns _ a (uses a ha) g part
  let r := Modules.DeclRef.decl m d.name
  have call : Call sc c.site (.function r as) := by
    refine ⟨j, c, hc, rfl, ?_⟩
    rw [reading.checked.2.2.2.2.2] at get
    unfold Scope.resolved at get
    simp only [TargetOf, Id.run, get]
    exact ⟨as, exp, rfl⟩
  have full : Projectable sc (.function r as) := by
    intro b sub
    cases sub with
    | self => trivial
    | function _ _ x _ hx hb => exact reading.items.full _ _ (uses x hx) _ hb
  have kinds := facts.kinds reach (.inl defined)
  obtain ⟨b, sub⟩ := substitute_exists kinds full
  have sub' := sub
  rw [substitute] at sub'
  obtain ⟨ys, sublist, rfl⟩ := Option.map_eq_some_iff.mp sub'
  have edge : Calls pr l3 p i ⟨r, ys⟩ := ⟨c.site, sc, _, defined, call, sub⟩
  refine ⟨ys, GeneratedProof.joinWalk reach (.next _ _ _ edge (.refl _)), ?_⟩
  rw [tys, cs]
  exact subst_parts argumentSubstitution sublist

/-- The two substitutions give a call result in the caller's open
context and the same closed result as the actual callee instance. -/
theorem InstanceType.call {dst : NameScope} {called : Instance} {xs : List XArg}
    (agree : kindsAgree (expandParams dst dst.d.header.generics) xs = true)
    (types : ∀ u ∈ XArg.types xs, InstanceType pr l3 p Q sc i u)
    (consts : ∀ a ∈ XArg.consts xs, ConstScoped (Scope.ncOf sc) a)
    (tys : typeParts called.args = (XArg.types xs).map (AtInstance i))
    (cs : constants called.args = (XArg.consts xs).map (CArg.subst (constants i.args)))
    {φ : List FnTy} (fns : ∀ g ∈ φ, FnType (Inventory.ofProgram pr l3 p) (boundsOf sc sc.d) (Scope.ncOf sc) g)
    (fs : fnParts called.args =
      φ.map (FnTy.subst (typeParts i.args) (constants i.args) (fnParts i.args)))
    (bound : ∀ k ∈ t.fnParams, k < φ.length)
    (h : InstanceType pr l3 p Q dst called t) : InstanceType pr l3 p Q sc i
        (t.subst (XArg.types xs) (XArg.consts xs) φ) := by
  obtain ⟨nt, nc⟩ := Scope.lengths agree
  have scope := h.domain.2
  rw [nt, nc] at scope
  refine ⟨⟨h.domain.1.subst (fun u hu => (types u hu).domain.1) _ (fun g hg => (fns g hg).1),
    scope.subst (fun u hu => (types u hu).domain.2) (fun a ha => consts a ha)
      (fun g hg => (fns g hg).2)⟩, ?_⟩
  have result := h.closed
  rw [AtInstance, tys, cs, fs] at result
  rw [AtInstance, subst_comp _ _ _ scope bound]
  exact result

theorem Reading.source (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) {m f d}
    (get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c = some (.source m f d)) :
    Scope.CallFacts (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p) last (some j) c
        (some (.source m f d)) := by
  intro xs ok agree φ fns mt mem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
  obtain ⟨types, length, ys, called, tys, cs, fs⟩ := reading.sourceCall facts reach body hc get ok fns
  let dst := NameScope.of sc.pr sc.l3 sc.p m f d
  let callee : Instance := ⟨.decl m d.name, ys⟩
  obtain ⟨_, selected⟩ := reading.localRecord.selected
  have record : Scope.RecordAt sc dst := Scope.callRecord selected hc (by
    rw [← reading.checked.2.2.2.2.2]; exact get)
  have checked := (reading.other facts record).checked
  have unique := inventoryConditionsGiveOnce sc.pr sc.l3 sc.p m checked.2.2.2.2.1
  have boundary : boundaryScope pr l3 p (.decl m d.name) = some dst := by
    have h := sourceBoundary selected.file unique get
    unfold dst
    rw [← reading.program.1, ← reading.program.2.1, ← reading.program.2.2]
    exact h
  have origin := facts.scope called (.inr boundary)
  have mode := (facts.atScope origin).headerType facts called (.inr boundary) (x := z)
    (List.mem_append_right _ hz)
  have args := reading.actuals facts reach body hc xs ok
  have bounds := (facts.atScope origin).headerFns facts (x := z) (List.mem_append_right _ hz)
  have count : (header dst).count .fn = φ.length := by
    rw [length, header_eq]
    exact congrArg (List.count Kind.fn) (beq_iff_eq.mp agree)
  have sub {u} (h : InstanceType pr l3 p Q dst callee u)
      (bound : ∀ k ∈ u.fnParams, k < (header dst).count .fn) :=
    InstanceType.call (dst := dst) (called := callee) agree args.1
      (fun a ha => facts.constScoped (args.2 a ha)) tys cs types fs
      (fun k hk => count ▸ bound k hk) h
  change Scope.Has (InstanceType pr l3 p Q sc i) ((paramMT dst z).subst (XArg.types xs) (XArg.consts xs) φ)
  cases eq : paramMT dst z with
  | owned => rw [eq] at mode bounds; exact sub mode bounds
  | ref k => rw [eq] at mode bounds; cases k <;> exact sub mode bounds
  | unread _ => trivial

section
variable {inv : Inventory} {P : Ty → Prop} {C : CArg → Prop}

/-- What the rows give for an infix operation, for every property of
types the fixed templates keep. -/
theorem binaryOf (build : RootRows.Builders inv P C) {op l r site} (program : ProgramInventory inv)
    (context : last.sc = sc ∧ last.inv = inv)
    (input : externalAt last j (.infix op l r site) = true) {x y : Ty}
    (left : ((atomTy last (some j) l).run {}).1 = some (.owned x))
    (right : ((atomTy last (some j) r).run {}).1 = some (.owned y))
    (hx : P x) (hy : P y) (out : sc.l3.opResult op [] [x,y] = some t) : P t := by
  simp only [externalAt, Id.run, left, right, Option.bind_some, MT.ownedTy?,
    context.1, context.2, out] at input
  refine RootRows.operation build program input (by simp) ?_
  simp only [List.forall_mem_cons]
  exact ⟨hx, hy, fun _ h => nomatch h⟩

private theorem resolvedAt {target : CalleeIs} {inv : Inventory}
    (context : last.sc = sc ∧ last.inv = inv)
    (get : Scope.resolved sc inv (some j) c = some target) :
    ((resolveCallee last (some j) c).run {}).1 = some target := by
  have found := (Scope.resolve (cx := last) (pt := some j) (c := c)).run {}
  rw [context.1, context.2, get] at found
  exact found

theorem operationOf (build : RootRows.Builders inv P C) {name : String} (program : ProgramInventory inv)
    (context : last.sc = sc ∧ last.inv = inv) (input : externalAt last j (.call c) = true)
    (args : ∀ xs, (expandArgs sc (some j) c.site c.targs).1 = some xs → ∀ u ∈ XArg.types xs, P u)
    (target : Scope.resolved sc inv (some j) c = some (.op name)) :
    Scope.CallFacts P sc inv last (some j) c (some (.op name)) := by
  intro xs read ts written us operands values u out
  simp only [externalAt, Id.run, resolvedAt context target, context.1, context.2, read,
    Option.bind_some, written, operands, out] at input
  exact RootRows.operation build program input
    (fun v hv => args xs read v (Scope.opTypes written v hv)) values

/-- The window and exchange functions whose operands can supply a run as
a generic argument return only unit [PRE-1]. -/
private theorem unitResults : (["swap", "free_empty", "append", "split_off"].all fun n =>
    (Prelude.signature n).all fun sig => sig.results.all fun p => decide (p.ty = ([.prim "unit"] : TyW))) =
      true := by
  decide +kernel

private theorem unitResult {name : String} {l3 : L3Params} {sig : Modules.Sig} {p : Param}
    (four : (name == "swap" || name == "free_empty" || name == "append" || name == "split_off") = true)
    (given : l3.prelSig name = some sig) (hp : p ∈ sig.results) : p.ty = ([.prim "unit"] : TyW) := by
  have listed : name ∈ ["swap", "free_empty", "append", "split_off"] := by
    simp only [Bool.or_eq_true, beq_iff_eq] at four
    rcases four with ((rfl | rfl) | rfl) | rfl <;> simp
  have ground := List.all_eq_true.mp unitResults name listed
  change Prelude.signature name = some sig at given
  rw [given] at ground
  have all : sig.results.all (fun p => decide (p.ty = ([.prim "unit"] : TyW))) = true := ground
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private theorem types_ty : ∀ us : List Ty, XArg.types (us.map XArg.ty) = us
  | [] => rfl
  | u :: us => by
    have step : XArg.types ((u :: us).map XArg.ty) = u :: XArg.types (us.map XArg.ty) := rfl
    rw [step, types_ty us]

private theorem consts_ty : ∀ us : List Ty, XArg.consts (us.map XArg.ty) = []
  | [] => rfl
  | u :: us => by
    have step : XArg.consts ((u :: us).map XArg.ty) = XArg.consts (us.map XArg.ty) := rfl
    rw [step, consts_ty us]

theorem preludeOf (build : RootRows.Builders inv P C)
    (first : ∀ {id u ts cs fs}, P (.named id (u :: ts) cs fs) → P u)
    {name : String} (context : last.sc = sc ∧ last.inv = inv)
    (input : externalAt last j (.call c) = true)
    (args : ∀ xs, (expandArgs sc (some j) c.site c.targs).1 = some xs →
      (∀ u ∈ XArg.types xs, P u) ∧ ∀ a ∈ XArg.consts xs, C a)
    (target : Scope.resolved sc inv (some j) c = some (.prelude name)) :
    Scope.CallFacts P sc inv last (some j) c (some (.prelude name)) := by
  intro sig given xs φ supplied agree mt mem
  simp only [externalAt, Id.run, resolvedAt context target, context.1, given] at input
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  let dst := preludeScope name sig
  change preludeResults last name sig = true at input
  unfold preludeResults at input
  rw [context.2] at input
  have test := List.all_eq_true.mp input x hx
  obtain ⟨own, template⟩ := Bool.and_eq_true_iff.mp test
  have ne : (x.kind == "&") = false := by simpa using own
  -- The written list is ready at the instance. Operands supply ready
  -- arguments, except to the four functions that return only unit.
  have ready : ((∀ u ∈ XArg.types xs, P u) ∧ ∀ a ∈ XArg.consts xs, C a) ∨
      x.ty = ([.prim "unit"] : TyW) := by
    rcases supplied with ⟨read, _⟩ | ⟨⟨ms, us, has, ops, rfl⟩, _⟩
    · exact Or.inl (args xs read)
    rcases Scope.inferredTypes (first) has ops with four | tys
    · exact Or.inr (unitResult four given hx)
    · refine Or.inl ⟨?_, ?_⟩
      · rw [types_ty]
        exact tys
      · rw [consts_ty]
        intro a ha
        cases ha
  cases ok : elabTy dst none default x.ty with
  | error r =>
    change ((elabTy dst none default x.ty).toOption.any _) = true at template
    rw [ok] at template
    cases template
  | ok u =>
    change ((elabTy dst none default x.ty).toOption.any
      (resultTemplate inv (typeBinders sig.generics).length (Scope.ncOf dst))) = true at template
    rw [ok] at template
    have sizes := Scope.lengths (sc := dst) agree
    have le := Nat.le_trans (Scope.typeBinderBound dst) (Nat.le_of_eq sizes.1)
    change Scope.Has P ((paramMT dst x).subst (XArg.types xs) (XArg.consts xs) φ)
    simp only [paramMT, declaredTy, ok, ne, Bool.false_eq_true, ↓reduceIte, MT.subst, Scope.Has]
    rcases ready with ⟨tys, consts⟩ | unit
    · have valid : resultTemplate inv (typeBinders dst.d.header.generics).length (Scope.ncOf dst) u =
          true := template
      rw [sizes.2] at valid
      exact RootRows.template build tys consts le valid
    · have read : elabTy dst none default ([.prim "unit"] : TyW) = .ok .unit := by
        simp only [elabTy, shapeTy, shapeArgs, List.length_cons, List.length_nil, shapeItems,
          show primTy "unit" = some .unit by rfl]
        all_goals rfl
      rw [unit, read] at ok
      cases ok
      simpa [Ty.subst] using build.unit

end

theorem Reading.callFacts (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc)
    (hc : (j, c) ∈ sc.d.writtenCalls) (context : last.sc = sc ∧ last.inv = (Inventory.ofProgram pr l3 p))
    (input : externalAt last j (.call c) = true) :
    Scope.CallFacts (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p) last (some j) c
      (Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c) := by
  cases get : Scope.resolved sc (Inventory.ofProgram pr l3 p) (some j) c with
  | none => trivial
  | some callee =>
    cases callee with
    | source => exact reading.source facts reach body hc get
    | formal => exact reading.formal facts reach body get
    | member => exact reading.member facts reach body get
    | construct => exact reading.construct facts reach body hc get
    | op =>
      exact operationOf (facts.builders sc i) facts.decls.1 context input
        (fun xs read => (reading.actuals facts reach body hc xs read).1) get
    | prelude =>
      exact preludeOf (facts.builders sc i) (fun ready => facts.typeArg ready List.mem_cons_self) context
        input (reading.actuals facts reach body hc) get

/-! ## Const parameters -/

private theorem declSourceAt {p : Modules.Program} {n m : Modules.ModId} {name : String}
    {d : Modules.DeclView} {f : Modules.FileId}
    (h : declSource p (.decl n name) d = some (m, f)) : m = n ∧ d.name = name := by
  simp only [declSource] at h
  obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have hit := List.find?_some hg
  obtain ⟨d', _, ok⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨same, rfl⟩ := ok
  exact ⟨rfl, eq_of_beq same⟩

/-- A const parameter of a defined instance has an integer type. The
writer of its argument checked the receiver of the declaration lookup
selects, which is the function's inventory declaration, and MOD-15 gives
the definition the same integer type at that position. -/
theorem Supply.constInteger (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (body : Defined pr l3 p i.fn sc) {n : String} (get : constParamTy sc n = some t) :
    t.intRange?.isSome = true := by
  obtain ⟨x, hx, eq⟩ := List.exists_of_findSome?_eq_some get
  cases x with
  | ty _ _ => dsimp only at eq; contradiction
  | fn _ _ => dsimp only at eq; contradiction
  | c name ty =>
    dsimp only at eq
    split at eq
    · have same : ty = t := Option.some.inj eq
      rw [same] at hx
      obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp hx
      have scope := facts.scope reach (.inl body)
      have kinds := facts.kinds reach (.inl body)
      obtain ⟨sel, u, passed⟩ := facts.passed
      obtain ⟨_, _, _, clean⟩ := facts.entry
      obtain ⟨near, atNear⟩ := bodyBoundary body
      have fits : (boundaryScope pr l3 p i.fn).map header = some (i.args.map Argument.kind) := by
        rw [atNear, facts.kinds reach (.inr atNear)]
        rfl
      have kind : (i.args.map Argument.kind)[j]? = some .const := by
        rw [kinds, header_eq]
        simp [atJ, kindOf]
      obtain ⟨m, hm, _, dd, _, _, fn, _⟩ := id scope
      obtain ⟨sc', q, pt, s, d, cls, dst, _, ty', writer, looked, picked, entry, int⟩ :=
        Receivers.reachable argumentSubstitution passed facts.inputs facts.entry reach m dd.name fn fits j kind
      rw [fn] at picked looked
      obtain ⟨⟨m1, f1⟩, src1, read⟩ := Option.map_eq_some_iff.mp picked
      have atDst : dst = NameScope.of sc'.pr sc'.l3 sc'.p m1 f1 d := read.symm
      subst atDst
      obtain ⟨module, named⟩ := declSourceAt src1
      have pr' : sc'.pr = pr := congrArg NameScope.pr writer.source
      have l3' : sc'.l3 = l3 := congrArg NameScope.l3 writer.source
      have p' : sc'.p = p := congrArg NameScope.p writer.source
      obtain ⟨_, v⟩ := writer.selected
      have unique : Modules.InventoryOnce sc'.p m1 := by
        rw [p', module]
        exact inventoryConditionsGiveOnce pr l3 p m (facts.arguments m hm).1
      have hb : boundaryScope pr l3 p i.fn = some (NameScope.of sc'.pr sc'.l3 sc'.p m1 f1 d) := by
        rw [fn, ← pr', ← l3', ← p', ← module, ← named]
        exact lookupBoundary (u := fnArgUse q pt s) v.file unique rfl rfl looked src1
      have agree := facts.types pr l3 sel p u passed clean i.fn sc _ scope body hb j ty' int
      have own : slotReceiver (expandParams sc sc.d.header.generics) j = some t := by
        simp [slotReceiver, atJ]
      have theirs : slotReceiver (expandParams (NameScope.of sc'.pr sc'.l3 sc'.p m1 f1 d)
          d.header.generics) j = some ty' := by
        simp [slotReceiver, entry]
      have result : some t = some ty' := own.symm.trans (agree.mpr theirs)
      cases result
      exact int
    · cases eq

/-- A const binder is read at its declared type, which is an integer
type, or at `u64` when the name is no const binder. -/
theorem Supply.constParam (facts : Supply pr l3 p start Q C) (reach : Reachable pr l3 p start i)
    (body : Defined pr l3 p i.fn sc) (n : String) :
    Scope.Target (InstanceType pr l3 p Q sc i) ((constParamTy sc n).getD Ty.u64) := by
  have scope := facts.scope reach (.inl body)
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := id scope
  obtain ⟨_, _, passed⟩ := facts.passed
  have dom := Scope.constParamDomain argumentEncoding lookupUnique lookupByRoleOnly inventorySources
    passed facts.decls facts.arguments facts.applications hm hd n
  cases get : constParamTy (NameScope.of pr l3 p m f d) n with
  | none => exact (facts.builders _ i).int 64 false rfl
  | some t =>
    rw [get, Option.getD_some] at dom
    simp only [Option.getD_some]
    have int := facts.constInteger reach body get
    cases t with
    | int b s =>
      have self : Ty.int b s ∈ (Ty.int b s).withArgs := by simp [Ty.withArgs]
      have prim : primTy (Ty.int b s).text = some (.int b s) := dom.1.2.1 _ self
      exact (facts.builders _ i).int b s prim
    | _ => simp [Ty.intRange?] at int

theorem Reading.inputs (reading : Reading pr l3 p sc) (facts : Supply pr l3 p start Q C)
    (reach : Reachable pr l3 p start i) (body : Defined pr l3 p i.fn sc)
    (params : ∀ n, Scope.Target (InstanceType pr l3 p Q sc i) ((constParamTy sc n).getD Ty.u64)) :
    Scope.Inputs (InstanceType pr l3 p Q sc i) sc (Inventory.ofProgram pr l3 p)
        (typeDecl sc (Inventory.ofProgram pr l3 p)).2 := by
  have used {j : Nat} {stmt : StmtW} {expr : ExprW}
      (pos : (j, stmt) ∈ Modules.indexed sc.d.stmts) (mem : expr ∈ stmt.exprs) :
      externalAt (typeDecl sc (Inventory.ofProgram pr l3 p)).2 j expr = true := by
    obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ :=
      facts.scope reach (.inl body)
    exact external facts.inputs hm hd pos mem
  refine Scope.inputsOf (fun _ hx => reading.headerType facts reach (.inl body) hx) ?_
    (fun _ _ pos _ he _ _ _ ha => reading.suffix facts reach body pos he ha) ?_ ?_
  · intro j stmt pos p use
    refine ⟨params, ?_⟩
    intro m n d get t ty
    obtain ⟨dst, target, read⟩ := Option.bind_eq_some_iff.mp ty
    obtain rfl := declaredTy_some read
    exact reading.constant facts reach body (Scope.constantRead pos use get target) target
  · intro j stmt pos c he hc context
    exact reading.callFacts facts reach body hc context (used pos he)
  · intro j stmt pos op l r site he context x y left right hx hy t out
    exact binaryOf (facts.builders sc i) facts.decls.1 context (used pos he) left right hx hy out

end Kernel.L3.RootValues
