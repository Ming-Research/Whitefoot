module

public import Whitefoot.TypeProof.ValueSources

/-! # Types of evaluated values at a successful entry -/

@[expose] public section


namespace Kernel.L3.RootValues

variable {e : SuccessfulEntry} {i : Instance} {sc : NameScope} {t : Ty}

/-- Keep the open type for projection and substitution, and the closed
type for the checks made at this instance. -/
abbrev Ready (e : SuccessfulEntry) := InstanceType e.pr e.l3 e.p (Closed e)

def Constant (sc : NameScope) (i : Instance) (a : CArg) : Prop :=
  ConstScoped (Scope.ncOf sc) a ∧ ∃ n, a.subst (constants i.args) = .lit n

theorem Facts.constArgument (facts : Facts e) (reach : e.reaches i)
    (defined : Defined e.pr e.l3 e.p i.fn sc) {s : Modules.Site} {a : CArg}
    (used : Use sc s (.constant a)) (scope : ConstScoped (Scope.ncOf sc) a) :
    Constant sc i a := by
  obtain ⟨_, _, passed⟩ := e.modules
  obtain ⟨home, kinds, quiet⟩ := RootArguments.definition_facts e facts.checks i sc reach defined
  have fromUse := (RootArguments.traced_at facts.traced passed home).1 _ (.inl ⟨s, used⟩) a (.self _)
  refine ⟨scope, ?_⟩
  rcases RootArguments.literal_of_from home (RootArguments.consts_literal (facts.lits i reach).1)
      (const_length kinds) quiet facts.evals fromUse with lit | ⟨k, rfl, le⟩
  · exact lit
  · rw [const_length kinds] at le
    exact (Nat.not_lt_of_ge le scope).elim

variable {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}

theorem Ready.named (arity : Arity e.inv id ts cs []) (tys : ∀ u ∈ ts, Ready e sc i u)
    (args : ∀ a ∈ cs, Constant sc i a)
    (top : ∀ m n, id = .program m n → Witness e (AtInstance i (.named id ts cs []))) :
    Ready e sc i (.named id ts cs []) := by
  refine ⟨ArgumentType.named arity (fun u hu => (tys u hu).domain) (fun a ha => (args a ha).1)
    (fun _ h => nomatch h), ?_⟩
  simp only [AtInstance, Ty.subst, substList_eq_map, fnSubstList_eq_map, List.map_nil] at top ⊢
  refine Closed.named ?_ ?_ ?_ (fun _ h => nomatch h) top
  · obtain ⟨d, hd, nt, nc, nf⟩ := arity
    refine ⟨d, hd, by simpa using nt, ?_, nf⟩
    rcases nc with count | ⟨rfl, runtime⟩
    · exact .inl (by simpa using count)
    · exact .inr ⟨rfl, runtime⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (tys v hv).closed
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (args b hb).2

theorem builders : RootRows.Builders e.inv (Ready e sc i) (Constant sc i) := by
  refine ⟨?_, ?_, ?_, fun n => ⟨True.intro, n, rfl⟩, ?_⟩
  · refine ⟨ArgumentType.unit, ⟨?_, ?_⟩⟩ <;>
      simp [AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies, Scoped,
        Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs]
  · intro b s prim
    refine ⟨?_, ⟨?_, ?_⟩⟩ <;>
      simp [Scope.domain, ArgumentType, AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies,
        Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  · intro b prim
    refine ⟨?_, ⟨?_, ?_⟩⟩ <;>
      simp [Scope.domain, ArgumentType, AtInstance, Ty.subst, Concrete, Applied, Inventory.Applies,
        Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  · intro d us ds fixed arity tys cs
    exact Ready.named arity tys cs fun m n eq => (fixed m n eq).elim

theorem Ready.constArg (h : Ready e sc i (.named id ts cs fs)) {a} (mem : a ∈ cs) :
    Constant sc i a := by
  have c := h.closed.concrete
  rw [AtInstance, Ty.subst] at c
  exact ⟨(scoped_named.mp h.domain.2).2.1 a mem,
    c.2.2.2 _ _ _ _ List.mem_cons_self _ (List.mem_map.mpr ⟨a, mem, rfl⟩)⟩

/-- What a successful entry gives its values: every supplied type is
concrete with its nominals requested, and every supplied const is a literal. -/
theorem Facts.supply (facts : Facts e) (applications : UnitApplications e.pr e.l3 e.p) :
    Supply e.pr e.l3 e.p e.reaches (Closed e) Constant where
  passed := e.modules
  arguments := facts.args
  applications := applications
  decls := facts.decls
  covered := fun reach => by
    obtain ⟨_, _, passed⟩ := e.modules
    obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
    exact reachable_covered bound e.entry reach
  step := fun reach request => GeneratedProof.joinWalk reach (.next _ _ _ ⟨_, request⟩ (.refl _))
  literal := fun reach => (e.view e.r e.entry _ reach).1
  applied := fun reach => (e.view e.r e.entry _ reach).2.2.2.2.2.1
  kinds := fun reach atDecl => ((e.view e.r e.entry _ reach).2.1 _ atDecl).1
  actual := by
    intro i a t reach src proj app scope
    have supplied : Source e a := by
      cases src with
      | written sc s x body use sub => exact facts.written reach body use sub
      | inferred s inf =>
        cases inf with
        | constant sc _ source x _ body read item sub => exact facts.constant reach body read item sub
        | signature sc x _ hb item sub => exact facts.signature reach hb item sub
      | argument sc hb mem =>
        exact (Source.of_requests reach (RootArguments.function_literal (facts.lits i reach).1)
          sc.d.site (fun d => Requested.argument sc d hb)).part (.function _ _ a a mem (.self _))
    exact supplied.project proj app scope
  const := fun reach defined used scope => facts.constArgument reach defined used scope
  constScoped := fun h => h.1
  builders := fun _ _ => builders
  arg := Closed.arg
  run := fun {b t} h => (h.concrete.2.2.1 b t List.mem_cons_self).elim
  constArg := fun h mem => Ready.constArg h mem
  declared := fun parent => requestedField (R := e.reaches) facts.args facts.decls facts.fields
    (fun reach req => (e.view e.r e.entry _ reach).2.2.2.1 _ req)
    (fun reach req use sub proj app scope => (facts.nested reach req use sub).project proj app scope)
    (parent.requests _ _ _ _ _ List.mem_cons_self)

end Kernel.L3.RootValues

namespace Kernel
open L3

/-- Every value of a reachable instance has a concrete type. The value
induction runs at the final typing table, and the instance substitution then closes each type. -/
theorem rootValuesConcrete_of (traced : ConstsTraced) (boundary : BoundaryConstsQuiet)
    (verdicts : ModuleVerdictSources) (ea : ExpandedArguments)
    (projection : ∀ pr l3 sel p u, ModulesPass pr l3 sel p u → FieldProjection pr l3 p) :
    RootValuesConcrete := by
  intro e checks evals lits i reach t root
  obtain ⟨sel, u, passed⟩ := e.modules
  obtain ⟨decls, args, _⟩ := (verdicts _ _ sel _ u passed).1
  have facts : RootValues.Facts e := ⟨checks, evals, lits, traced, boundary,
    inventoryConditionsGiveOnce, args, decls, projection _ _ sel _ u passed⟩
  have supply := facts.supply fun m hm file d hd =>
    (ea.1 _ _ _ m hm (moduleReportSources _ _ sel _ u passed m hm).2.inventory).2 file d hd
  obtain ⟨sc, w, body, value, rfl⟩ := root
  have reading := supply.atScope (supply.scope reach (.inl body))
  exact (Scope.values (supply.rules reach (supply.kinds reach (.inl body)))
    (reading.inputs supply reach body (supply.constParam reach body)) w value).closed.concrete

/-- The successful-root composition with this part's proof. -/
example (instances : RootInstanceChecks) (written : WrittenConstsEvaluate)
    (arguments : RootArgumentsLiteral) (traced : ConstsTraced) (boundary : BoundaryConstsQuiet)
    (verdicts : ModuleVerdictSources) (ea : ExpandedArguments) (fields : RootFieldsConcrete)
    (cycles : RootCycleTransfer) : SuccessfulRootsHold :=
  successfulRootsHold_of_parts instances written arguments
    (rootValuesConcrete_of traced boundary verdicts ea fields.1) fields cycles

end Kernel
