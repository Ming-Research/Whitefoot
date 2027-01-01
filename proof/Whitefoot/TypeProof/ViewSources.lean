module

public import Whitefoot.TypeProof.ApplicationChecks
public import Whitefoot.TypeProof.ArgumentComposition
public import Whitefoot.TypeProof.BoundaryTypes
public import Whitefoot.TypeProof.RootFields
public import Whitefoot.TypeProof.Views

/-! # The typed view of one accepted program

The view relates every reachable instance of an accepted program to its
typed record. Its premises are the module verdict and the application checks
of the unit's own declarations. Nothing is asked of any other program. -/

@[expose] public section


namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyW)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select}
  {u v : Modules.BoundUnit} {r : DeclRef} {i j : Instance} {sc dst : NameScope} {s : Site} {a : Argument}

/-! ## The complete arguments of a reachable instance -/

/-- One of the two declarations of a function: its definition, or the
declaration its callers read. -/
abbrev AtDecl (pr : Params) (l3 : L3Params) (p : Modules.Program) (r : DeclRef) (sc : NameScope) : Prop :=
  Defined pr l3 p r sc ∨ boundaryScope pr l3 p r = some sc

/-- An entry has no parameter at either declaration, also where no
definition of it exists. -/
theorem entry_header (passed : ModulesPass pr l3 sel p u) (entry : Entry pr l3 p r)
    (atDecl : AtDecl pr l3 p r sc) : header sc = [] := by
  obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
  obtain ⟨e, selected, eq, clean⟩ := id entry
  have own {dst : NameScope} (body : Defined pr l3 p r dst) : header dst = [] :=
    selectedEntryHeader passed.raw.bound clean selected (eq ▸ body)
  rcases atDecl with body | hb
  · exact own body
  by_cases has : ∃ dst, Defined pr l3 p r dst
  · obtain ⟨dst, body⟩ := has
    exact (boundaryHeaders passed clean
      (reachable_definition_scope (i := root r) bound entry (.refl _) body) body hb).trans (own body)
  obtain ⟨mem, _, invoke⟩ := selected
  change e ∈ Modules.namedEntries p at mem
  change r = Modules.entryFunction p.ownRoot e at eq
  change Invocation p (Modules.entryFunction p.ownRoot e) at invoke
  rw [← eq] at invoke
  cases r with
  | prel => cases hb
  | decl m n =>
    unfold Invocation at invoke
    cases main : p.main with
    | bundle files =>
      simp only [main] at invoke
      obtain ⟨f, d, found, _⟩ := invoke
      exact (has ⟨_, m, f, d, found, rfl⟩).elim
    | graph root =>
      simp only [main] at invoke
      simp only [Modules.namedEntries, main] at mem
      obtain ⟨hm, hf⟩ := graphEntryModule bound main mem
      have module : m = ⟨root, e.path.comps.dropLast⟩ := by
        have own : p.ownRoot = root := by rw [Modules.Program.ownRoot, main]
        rw [own] at eq
        exact (DeclRef.decl.inj eq).1
      rw [← module] at hm hf
      obtain ⟨d, hd, name, _, empty⟩ := invoke
      obtain ⟨func, none⟩ := Bool.and_eq_true_iff.mp empty
      have listed : (m.interfaceFile, d) ∈ Modules.inventory p m := by
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hf, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩
        simp [Modules.isInterface, Modules.ModId.interfaceFile]
      simp only [boundaryScope, inventoryScope, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨⟨f, b⟩, found, scope⟩ := hb
      obtain rfl := Option.some.inj scope
      have same := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      have kind : b.kind = .func := GeneratedProof.func_of_beq (by simpa using same.2)
      have once := inventoryConditionsGiveOnce pr l3 p m
        ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).1
      have one := once _ (List.mem_of_find?_eq_some found) _ listed (same.1.trans name.symm)
        (by rw [kind, GeneratedProof.func_of_beq func])
      have eqDecl : b = d := congrArg Prod.snd one
      have params : (NameScope.of pr l3 p m f b).d.header.generics = [] := by
        change b.header.generics = []
        rw [eqDecl]
        exact List.isEmpty_iff.mp none
      rw [header, params]
      rfl

/-- Either declaration of a function the walk holds is one of the unit's. -/
theorem covered_scope (covered : Covered pr l3 p i) (atDecl : AtDecl pr l3 p i.fn sc) :
    ScopeOf pr l3 p i.fn sc := by
  rcases atDecl with body | hb
  · exact covered.scope body
  · exact GeneratedProof.boundary_scope
      (fun m n eq => covered.head.selected m n (GeneratedProof.Head.function.inj eq)) hb

theorem reachable_scope (bound : Modules.boundUnit p = .ok u) (entry : Entry pr l3 p r)
    (reach : Reachable pr l3 p r i) (atDecl : AtDecl pr l3 p i.fn sc) : ScopeOf pr l3 p i.fn sc :=
  covered_scope (reachable_covered bound entry reach) atDecl

theorem InProgram.same (v : InProgram pr l3 p sc) (w : InProgram pr l3 p dst) :
    sc.pr = dst.pr ∧ sc.l3 = dst.l3 ∧ sc.p = dst.p :=
  ⟨v.params.trans w.params.symm, v.tables.trans w.tables.symm, v.program.trans w.program.symm⟩

theorem demand_scope {d : NominalDemand} (h : Demands pr l3 p a d) : InProgram pr l3 p d.scope :=
  scope_in (PartTypes.scope_of_demand h)

/-- What the checks give of an instance: its arguments are closed and fit
the header of either declaration. -/
def Complete (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : Prop :=
  closedArgs i.args = true ∧ ∀ sc, AtDecl pr l3 p i.fn sc →
    i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true

private theorem complete_step (passed : ModulesPass pr l3 sel p u) (facts : UnitFacts pr l3 p v)
    (covered : Covered pr l3 p i) (whole : Complete pr l3 p i)
    (step : Requests pr l3 p i j s) : Complete pr l3 p j := by
  obtain ⟨sc, body, args, sup⟩ := request_arguments facts covered step
    fun sc body => whole.2 sc (.inl body)
  have here := scope_in (covered_scope covered (.inl body))
  refine ⟨list_closed _ args, fun dst atDecl => ?_⟩
  have scope := covered_scope (covered.step step) atDecl
  refine ⟨?_, by rw [← full_list_in (here.same (scope_in scope))]; exact args⟩
  obtain ⟨m, _, _, d, _, _, name, _⟩ := id scope
  obtain ⟨sb, hb, kinds⟩ := sup m d.name name
  rw [here.params, here.tables, here.program] at hb
  rcases atDecl with own | read
  · exact kinds.trans (boundaryHeaders passed
      (fun m hm => ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).2.1) scope own hb)
  · rw [Option.some.inj (hb.symm.trans read)] at kinds
    exact kinds

private theorem complete_walk (passed : ModulesPass pr l3 sel p u) (facts : UnitFacts pr l3 p v)
    (path : Walk (Calls pr l3 p) i j) :
    Covered pr l3 p i → Complete pr l3 p i → Complete pr l3 p j := by
  induction path with
  | refl => exact fun _ h => h
  | next _ _ _ step _ ih =>
    intro covered whole
    obtain ⟨s, request⟩ := step
    exact ih (covered.step request) (complete_step passed facts covered whole request)

theorem complete_of (passed : ModulesPass pr l3 sel p u) (facts : UnitFacts pr l3 p v)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i) : Complete pr l3 p i := by
  refine complete_walk passed facts reach (reachable_covered facts.bound entry (.refl _)) ⟨rfl, fun sc atDecl => ?_⟩
  exact ⟨(entry_header passed entry atDecl).symm, rfl⟩

/-- The third clause of ViewOf: a type read from a signature or a constant
is complete at the declaration the caller reads. -/
theorem inferred_full (facts : UnitFacts pr l3 p v) (entry : Entry pr l3 p r)
    (reach : Reachable pr l3 p r i) (whole : Complete pr l3 p i) (h : Inferred pr l3 p i s a) :
    ∃ sc, boundaryScope pr l3 p i.fn = some sc ∧ fullArgument sc [] a = true := by
  cases h with
  | constant sc _ src x _ body read item sub =>
    obtain ⟨own, full⟩ := supplied_constant facts
      (reachable_scope facts.bound entry reach (.inl body)) read item
    obtain ⟨b, eq, ok⟩ := substitute_full (sc := src) (xs := []) (ks := []) rfl rfl x full
    cases Option.some.inj (eq.symm.trans sub)
    obtain ⟨sb, hb⟩ := RootValues.bodyBoundary body
    refine ⟨sb, hb, ?_⟩
    rw [← full_argument_in (own.same (scope_in (reachable_scope facts.bound entry reach (.inr hb))))]
    exact ok
  | signature sc x _ hb item sub =>
    obtain ⟨kinds, args⟩ := whole.2 sc (.inr hb)
    exact ⟨sc, hb, supplied_signature facts (reachable_scope facts.bound entry reach (.inr hb))
      kinds args item sub⟩

/-- The fourth clause of ViewOf: every requested nominal has the complete
arguments its own header asks. -/
theorem requested_full (facts : UnitFacts pr l3 p v) (entry : Entry pr l3 p r)
    (reach : Reachable pr l3 p r i) (whole : Complete pr l3 p i) {d : NominalDemand}
    (h : Requested pr l3 p i d) : fullArgument d.scope [] d.term = true := by
  induction h with
  | argument sc d hb demand _ =>
    have here := scope_in (reachable_scope facts.bound entry reach (.inr hb))
    rw [← full_argument_in (here.same (demand_scope demand))]
    exact supplied_nominal (whole.2 sc (.inr hb)).2 demand.2.2
  | inferred s a d inf demand _ =>
    obtain ⟨sc, hb, full⟩ := inferred_full facts entry reach whole inf
    have here := scope_in (reachable_scope facts.bound entry reach (.inr hb))
    rw [← full_argument_in (here.same (demand_scope demand))]
    exact full_subterm full demand.2.2
  | written sc s a b d body use sub demand _ =>
    have here := scope_in (reachable_scope facts.bound entry reach (.inl body))
    obtain ⟨kinds, args⟩ := whole.2 sc (.inl body)
    rw [← full_argument_in (here.same (demand_scope demand))]
    exact supplied_use facts here kinds args use sub demand.2.2
  | nested parent s a b d req use sub demand _ ih =>
    obtain ⟨_, source⟩ := requested_source req
    have here := demand_scope source
    have kinds := requested_header inventoryConditionsGiveOnce facts.arguments source ih
    have args : fullList parent.scope [] parent.args = true := by
      have both : (fitsNominal parent.scope (.program parent.scope.m parent.scope.d.name) parent.args &&
          fullList parent.scope [] parent.args) = true := by
        simpa only [NominalDemand.term, fullArgument] using ih
      exact (Bool.and_eq_true_iff.mp both).2
    rw [← full_argument_in (here.same (demand_scope demand))]
    exact supplied_use facts here kinds args use sub demand.2.2

/-! ## The types of the values -/

private theorem traced_builders : RootRows.Builders (Inventory.ofProgram pr l3 p)
    (RootValues.InstanceType pr l3 p (Traced pr l3 p r) sc i) (ConstScoped (Scope.ncOf sc)) := by
  have domains := domain_builders (sc := sc) (inv := Inventory.ofProgram pr l3 p)
  refine ⟨⟨domains.unit, ?_⟩, fun b s prim => ⟨domains.int b s prim, ?_⟩,
    fun b prim => ⟨domains.float b prim, ?_⟩, domains.lit, fun id ts cs fixed arity tys consts =>
      ⟨domains.named id ts cs fixed arity (fun t h => (tys t h).domain) consts, ?_⟩⟩
  · simp [Traced, rootNominals, AtInstance, Ty.subst, Ty.withArgs]
  · simp [Traced, rootNominals, AtInstance, Ty.subst, Ty.withArgs]
  · simp [Traced, rootNominals, AtInstance, Ty.subst, Ty.withArgs]
  · rw [AtInstance, Ty.subst, substList_eq_map]
    refine traced_named fixed fun t ht => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact (tys w hw).closed

/-- What an accepted program gives the values of an entry's instances: the
program nominals of each supplied type are requested. -/
theorem traced_supply (passed : ModulesPass pr l3 sel p u)
    (facts : UnitFacts pr l3 p v) (entry : Entry pr l3 p r) :
    RootValues.Supply pr l3 p r (Traced pr l3 p r) (fun sc _ a => ConstScoped (Scope.ncOf sc) a) where
  passed := ⟨sel, u, passed⟩
  arguments := facts.arguments
  applications := facts.applications
  decls := (formed_of passed facts.applications).declarations
  fields := RootFields.projection lookupByRoleOnly passed facts.arguments facts.applications
  entry := entry
  literal := fun reach => (complete_of passed facts entry reach).1
  applied := fun reach => applied_actuals facts entry reach
  kinds := fun reach atDecl => ((complete_of passed facts entry reach).2 _ atDecl).1
  full := fun reach req => requested_full facts entry reach (complete_of passed facts entry reach) req
  actual := by
    intro i a t reach src proj app _
    cases src with
    | written sc s x body use sub => exact traced_written reach body use sub (.self _) proj app
    | inferred s inf => exact traced_inferred reach inf proj app
    | argument sc hb mem =>
      exact traced_part (s := sc.d.site) (a := .function i.fn i.args) reach
        (fun d hd hs => .argument sc d hb hd hs) (.function _ _ a a mem (.self _)) proj app
    | nested parent s x req use sub => exact traced_field reach req use sub proj app
  const := fun _ _ _ h => h
  constScoped := fun h => h
  builders := fun _ _ => traced_builders
  arg := traced_arg
  run := traced_element
  constArg := fun h mem => (scoped_named.mp h.domain.2).2.1 _ mem
  needed := traced_head

/-- The fifth clause of ViewOf. -/
theorem traced_values (passed : ModulesPass pr l3 sel p u)
    (facts : UnitFacts pr l3 p v) (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i) {t : Ty}
    (value : TypeRoot pr l3 p i t) : Traced pr l3 p r t := by
  have supply := traced_supply passed facts entry
  obtain ⟨sc, w, body, value, rfl⟩ := value
  have reading := supply.atScope (supply.scope reach (.inl body))
  exact (Scope.values (supply.rules reach (supply.kinds reach (.inl body)))
    (reading.inputs supply reach body (supply.constParam reach body)) w value).closed

/-! ## The recorded function arguments of a call -/

/-- The argument a marked entry stands for: the one at that position of the
entries of the one binding its module's inventory declares by that name. -/
def Supplies (pr : Params) (l3 : L3Params) (p : Modules.Program) (u : Modules.BoundUnit)
    (k : EntryId) (a : Argument) : Prop :=
  ∃ m ∈ u.modules, ∃ f b es, k.1 = .decl m b.name ∧ (f, b) ∈ moduleDecls p m ∧ b.kind = .binding ∧
    Expands (NameScope.of pr l3 p m f b) none b.site (b.entries.map entryItem) es ∧ es[k.2]? = some a

theorem Supplies.unique (passed : ModulesPass pr l3 sel p u) (bound : Modules.boundUnit p = .ok v)
    {k : EntryId} {a b : Argument} (x : Supplies pr l3 p v k a) (y : Supplies pr l3 p v k b) : a = b := by
  obtain ⟨m, hm, f, d, es, ref, mem, kind, read, hit⟩ := x
  obtain ⟨n, _, g, e, zs, ref', mem', kind', read', hit'⟩ := y
  obtain ⟨rfl, name⟩ := DeclRef.decl.inj (ref.symm.trans ref')
  have home : m ∈ p.unitModules := by simpa only [Modules.Program.unitModules, bound] using hm
  have listed {file : Modules.FileId} {c : Modules.DeclView} (mem : (file, c) ∈ moduleDecls p m)
      (kind : c.kind = .binding) : (file, c) ∈ Modules.inventory p m := by
    refine List.mem_filter.mpr ⟨mem, ?_⟩
    have other : (c.kind != .func) = true := by rw [kind]; rfl
    simp only [other, Bool.or_true, Bool.true_or]
  have one := inventoryConditionsGiveOnce pr l3 p m
    ((inventorySources.2 pr l3 sel p u passed).2.2.2 m home).1 _ (listed mem kind) _ (listed mem' kind')
    name (by rw [kind, kind'])
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj one
  obtain rfl := expands_functional read read'
  exact Option.some.inj (hit.symm.trans hit')

/-- Items a declaration of the unit writes, whose names are therefore among
the paths its record resolves. -/
def WrittenIn (pr : Params) (l3 : L3Params) (p : Modules.Program) (u : Modules.BoundUnit)
    (sc : NameScope) (ws : List TyW) : Prop :=
  Selection.InUnit u sc ∧ (sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p) ∧ Selection.Written sc.d ws.flatten

private theorem written_marks : ExpansionMemo.Marks (Supplies pr l3 p u) (WrittenIn pr l3 p u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro sc w ws ⟨unit, env, names⟩
    rw [List.flatten_cons] at names
    refine ⟨⟨unit, env, fun t ht => names t (List.mem_append_left _ (by simpa using ht))⟩,
      unit, env, fun t ht => names t (List.mem_append_right _ ht)⟩
  · rintro sc q n rest items take ⟨unit, env, names⟩
    exact ⟨unit, env, Selection.Written.nested (t := .fnArg q n) (by simpa using names) take⟩
  · rintro sc q long ⟨unit, env, names⟩
    refine ⟨unit, env, fun t ht path hp => ?_⟩
    obtain rfl : t = .name { q with comps := q.comps.dropLast } 0 := by simpa using ht
    have same : path = { q with comps := q.comps.dropLast } := List.mem_singleton.mp hp
    refine names (.fnArg q 0) (by simp) path ?_
    rw [same]
    change _ ∈ q.callablePaths
    rw [Modules.Path.callablePaths, ite_eq_right (Nat.not_lt.mpr long)]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro sc src pt s q r b es group loc ⟨unit, ⟨rfl, rfl, rfl⟩, names⟩ entries
    have path : q ∈ sc.d.paths := names (.name q 0) (by simp) q List.mem_cons_self
    obtain ⟨other, found, ref, home, decl, kind⟩ := ArgumentExpansion.binding_scope unit path group
    obtain rfl := Option.some.inj (loc.symm.trans found)
    obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp loc
    refine ⟨⟨home, ⟨rfl, rfl, rfl⟩, Selection.written_entries b⟩, fun j a hit => ?_⟩
    exact ⟨m, home.home, f, b, es, ref, List.mem_flatMap.mpr ⟨f, home.file, List.mem_map.mpr
      ⟨b, home.decl, rfl⟩⟩, kind, entries, hit⟩

section Projection
variable {O : EntryId → Argument → Prop}

open Classical in
/-- The projected subtree of each marked entry. -/
noncomputable def subtree (O : EntryId → Argument → Prop) (nt : Nat) (k : EntryId) :
    Option Modules.FnArg :=
  if h : ∃ a, O k a then (functionRefs nt [h.choose]).head? else none

private theorem refers_of (unique : ∀ k a b, O k a → O k b → a = b) (nt : Nat) {as : List XArg}
    {xs : List Argument} (h : ExpansionMemo.Done O as xs) :
    Refers nt (subtree O nt) as (functionRefs nt xs) := by
  induction h with
  | nil =>
    rw [functionRefs]
    exact .nil
  | @consTy t a _ xs part _ ih =>
    have kind : a.kind ≠ .fn := by
      intro eq
      cases a <;> first | (cases eq; done) | (cases part; done)
    rw [(skip_head nt a kind xs).1]
    exact .ty ih
  | @consConst c _ xs _ ih =>
    rw [(skip_head nt (.constant c) (fun eq => nomatch eq) xs).1]
    exact .const ih
  | consFormal _ ih =>
    rw [functionRefs]
    exact .formal ih
  | @consEntry f origin bs ys _ xs known inner _ children ih =>
    have refs : callRefs nt bs = argumentRefs nt ys := by
      rw [callRefs, argumentRefs, inner.toProjects.types, inner.toProjects.consts]
    rw [functionRefs, ← refs]
    refine .entry (fun k eq => ?_) children ih
    have held := known k eq
    have ex : ∃ a, O k a := ⟨_, held⟩
    rw [subtree, dite_eq_left ex, unique k _ _ ex.choose_spec held, functionRefs, ← refs]
    rfl

end Projection

/-- A written call's record holds the projections of its one expansion, and
exists only where the list expands. -/
theorem reads_call (passed : ModulesPass pr l3 sel p u)
    (here : InProgram pr l3 p sc) (reading : RootValues.Reading pr l3 p sc) {k : Nat} {c : Modules.CallW}
    (call : (k, c) ∈ sc.d.writtenCalls) (nt : Nat) : ReadsCall sc nt k c := by
  obtain ⟨w, unit⟩ := here.record.selected
  have bound : Modules.boundUnit p = .ok w := by rw [← here.program]; exact unit.formed
  constructor
  · intro xs read
    obtain ⟨as, resolved, done⟩ := ExpansionMemo.resolves
      (written_marks (pr := pr) (l3 := l3) (p := p) (u := w))
      ⟨unit, ⟨here.params, here.tables, here.program⟩, (Selection.written_call call).2⟩ read
    exact functionView_of resolved done.toProjects.types done.toProjects.consts
      (refers_of (O := Supplies pr l3 p w) (fun _ _ _ => Supplies.unique passed bound) nt done)
  · intro ce view
    obtain ⟨as, resolved, _⟩ := Option.bind_eq_some_iff.mp view
    obtain ⟨ys, ok⟩ := ExpansionMemo.expanded resolved
    obtain ⟨xs, read, _⟩ := reading.expand call (fun _ h => List.mem_append_right _ h) ok
    exact ⟨xs, read⟩

/-! ## The view -/

/-- The typed view of one accepted program, under the conditions of that
program alone. -/
theorem viewOf_of (passed : ModulesPass pr l3 sel p u)
    (applications : UnitApplications pr l3 p) : ViewOf encoding pr l3 p := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  have facts : UnitFacts pr l3 p v := ⟨bound, passed.source, arguments_pass passed, applications⟩
  unfold ViewOf
  intro typed inv r entry i reach key
  have whole := complete_of passed facts entry reach
  have supply := traced_supply passed facts entry
  have templates : ∀ sc, Defined pr l3 p i.fn sc → ∀ k c, (k, c) ∈ sc.d.writtenCalls →
      Templates sc k c := by
    intro sc body k c mem
    have scope := reachable_scope bound entry reach (.inl body)
    have reading := supply.atScope scope
    exact templates_of passed.source facts.arguments scope mem reading.checked
      (reads_call passed (scope_in scope) reading mem _)
  refine ⟨whole.1, whole.2, fun s a h => inferred_full facts entry reach whole h,
    fun d h => requested_full facts entry reach whole h,
    fun t h => traced_values passed facts entry reach h, applied_actuals facts entry reach,
    fun j site => recorded_calls facts (reachable_covered bound entry reach) (fun sc body => whole.2 sc (.inl body)) templates j site,
    fun ref => recorded_types bound entry reach whole.1 passed.source ?_
      (fun sc body => (whole.2 sc (.inl body)).1) ref, rfl⟩
  intro sc body
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := reachable_scope bound entry reach (.inl body)
  exact value_domain passed applications hm hd

/-- The same view, with the application checks of the unit's declarations
proved from the modules' reports. -/
theorem viewOf_accepted (passed : ModulesPass pr l3 sel p u) :
    ViewOf encoding pr l3 p :=
  viewOf_of passed fun m hm f d hd =>
    (expandedArguments.1 pr l3 p m hm ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).1).2 f d hd

/-! ## Walks from any function without generic parameters -/

/-- The facts of the unit that the reports of its modules give. -/
theorem unit_facts (passed : ModulesPass pr l3 sel p u) : ∃ v, UnitFacts pr l3 p v := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  exact ⟨v, bound, passed.source, arguments_pass passed, fun m hm f d hd =>
    (expandedArguments.1 pr l3 p m hm ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).1).2 f d hd⟩

/-- An instance a walk over the unit holds, from an entry or not. -/
structure Walked (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : Prop where
  covered : Covered pr l3 p i
  complete : Complete pr l3 p i
  applied : ∀ t ∈ keyTypes i.args, Applied (Inventory.ofProgram pr l3 p) t

theorem Walked.root (passed : ModulesPass pr l3 sel p u) {m : Modules.ModId} {f : Modules.FileId}
    {d : Modules.DeclView} (hm : m ∈ p.unitModules) (hf : f ∈ p.implRecords m)
    (hd : d ∈ (p.view f).decls) (kind : d.kind = .func) (body : d.body = true)
    (empty : d.header.generics = []) : Walked pr l3 p (L3.root (.decl m d.name)) := by
  have scope : ScopeOf pr l3 p (.decl m d.name) (NameScope.of pr l3 p m f d) :=
    ⟨m, hm, f, d, List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, List.mem_map.mpr ⟨d, hd, rfl⟩⟩,
      .inl kind, rfl, rfl⟩
  have found := definitionOfBody passed hm hf hd kind body
  have none : header (NameScope.of pr l3 p m f d) = [] := by
    have h : (NameScope.of pr l3 p m f d).d.header.generics = [] := empty
    rw [header, h]
    rfl
  refine ⟨root_covered scope ?_, ⟨rfl, fun dst atDecl => ⟨?_, rfl⟩⟩, fun _ h => by cases h⟩
  · change (d.kind == .func && d.header.generics.isEmpty) = true
    rw [kind, empty]
    rfl
  · change [] = header dst
    rcases atDecl with ⟨_, _, _, other, rfl⟩ | hb
    · cases Option.some.inj (found.symm.trans other)
      exact none.symm
    · exact ((boundaryHeaders passed
        (fun m hm => ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).2.1) scope
        ⟨m, f, d, found, rfl⟩ hb).trans none).symm

theorem Walked.step (h : Walked pr l3 p i) (passed : ModulesPass pr l3 sel p u)
    (request : Requests pr l3 p i j s) : Walked pr l3 p j := by
  obtain ⟨_, facts⟩ := unit_facts passed
  exact ⟨h.covered.step request, complete_step passed facts h.covered h.complete request,
    applied_step facts h.covered h.applied request⟩

theorem Walked.reading (h : Walked pr l3 p i) (passed : ModulesPass pr l3 sel p u)
    (body : Defined pr l3 p i.fn sc) : RootValues.Reading pr l3 p sc := by
  obtain ⟨_, facts⟩ := unit_facts passed
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := h.covered.scope body
  exact RootValues.readingOf passed facts.arguments facts.applications hm hd

/-- The key of such an instance reads back its own arguments. -/
theorem Walked.decoded (h : Walked pr l3 p i) (passed : ModulesPass pr l3 sel p u)
    (body : Defined pr l3 p i.fn sc) :
    instanceArgs (Inventory.ofProgram pr l3 p) (typeBinders sc.d.header.generics).length
        (encoding.pack i).tys = some (typeParts i.args, constants i.args) ∧
      instanceFns (Inventory.ofProgram pr l3 p) (encoding.pack i).fns = some (fnParts i.args) := by
  obtain ⟨_, facts⟩ := unit_facts passed
  have kinds := (h.complete.2 sc (.inl body)).1
  have count : (typeBinders sc.d.header.generics).length = (typeParts i.args).length := by
    obtain ⟨_, _, _, found, rfl⟩ := body
    have record := definition_info found
    exact (binder_counts facts.source record.1 record.2 kinds).1
  rw [count]
  exact encoding_faithful.2.2.2.2.2.2 _ i (formed_of passed facts.applications).declarations
    h.complete.1 h.applied

/-- The calls the typed record holds for such an instance are its requests. -/
theorem Walked.calls (h : Walked pr l3 p i) (passed : ModulesPass pr l3 sel p u)
    (dst : Modules.Inst) (site : Site) :
    Modules.CallStep.inst dst site ∈ Modules.callsOf pr (p.typed pr l3) (encoding.pack i) ↔
      ∃ j, Requests pr l3 p i j site ∧ dst = encoding.pack j := by
  obtain ⟨_, facts⟩ := unit_facts passed
  refine recorded_calls facts h.covered (fun sc body => h.complete.2 sc (.inl body)) ?_ dst site
  intro sc body k c mem
  have scope := h.covered.scope body
  have reading := h.reading passed body
  exact templates_of passed.source facts.arguments scope mem reading.checked
    (reads_call passed (scope_in scope) reading mem _)

end Kernel.L3.ViewProof

namespace Kernel

theorem viewSources : ViewSources :=
  ⟨L3.encoding, L3.encoding_faithful, fun _ _ _ _ _ passed => L3.ViewProof.viewOf_accepted passed⟩

end Kernel
