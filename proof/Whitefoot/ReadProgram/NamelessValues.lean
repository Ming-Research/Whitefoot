module

public import Whitefoot.ReadProgram.LinkCapacity
public import Whitefoot.TypeProof.NamelessTypes

/-! # Value types at every instance keep no constant's name

The module checks cover every function of the unit, so this needs no entry.
An operand of a supplied call has one of these types, and the call's types
are read from it. -/

@[expose] public section

namespace Kernel.L3.LinkCapacity
open RootArguments
open Modules (Params)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select}
  {u : Modules.BoundUnit} {sc : NameScope} {i : Instance}

/-- A written const, which at the instance keeps no name. -/
def Unnamed (sc : NameScope) (i : Instance) (a : CArg) : Prop :=
  ConstScoped (Scope.ncOf sc) a ∧ (a.subst (constants i.args)).holdsName = false

private theorem unnamed_builders : RootRows.Builders (Inventory.ofProgram pr l3 p)
    (RootValues.InstanceType pr l3 p (fun t => t.holdsName = false) sc i) (Unnamed sc i) := by
  have domains := ViewProof.domain_builders (sc := sc) (inv := Inventory.ofProgram pr l3 p)
  refine ⟨⟨domains.unit, ?_⟩, fun b s prim => ⟨domains.int b s prim, ?_⟩,
    fun b prim => ⟨domains.float b prim, ?_⟩, fun n => ⟨domains.lit n, rfl⟩,
    fun id ts cs fixed arity tys consts =>
      ⟨domains.named id ts cs fixed arity (fun t h => (tys t h).domain) (fun a h => (consts a h).1), ?_⟩⟩
  · simp [AtInstance, Ty.subst, Ty.holdsName]
  · simp [AtInstance, Ty.subst, Ty.holdsName]
  · simp [AtInstance, Ty.subst, Ty.holdsName]
  · rw [AtInstance, Ty.subst, substList_eq_map]
    refine Nameless.named_iff.mpr ⟨fun t ht => ?_, fun c hc => ?_, fun f hf => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      exact (tys w hw).closed
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact (consts a ha).2
    · rw [fnSubstList_eq_map] at hf
      exact (List.not_mem_nil hf).elim

/-- A field of a nominal of the unit is written without a named const. -/
private theorem field_unnamed (passed : ModulesPass pr l3 sel p u) (projection : FieldProjection pr l3 p)
    {m : Modules.ModId} {n : String} {decl : Decl} {f : Field}
    (found : (Inventory.ofProgram pr l3 p).find? (.program m n) = some decl) (mem : f ∈ decl.allFields) :
    f.ty.holdsName = false := by
  obtain ⟨_, file, dv, nominal, rfl, rfl⟩ := PartTypes.program_entry found
  have scope : ScopeOf pr l3 p (.decl m dv.name) (NameScope.of pr l3 p m file dv) := by
    obtain ⟨hm, hd, kind⟩ := PartTypes.nominal_source.mp nominal
    exact ⟨m, hm, file, dv, hd, .inr kind, rfl, rfl⟩
  have kinds : ((header (NameScope.of pr l3 p m file dv)).map fun k => Argument.formal k 0).map
      Argument.kind = header (NameScope.of pr l3 p m file dv) := by
    rw [List.map_map]
    refine (List.map_congr_left fun k _ => ?_).trans (List.map_id _)
    cases k <;> rfl
  have fields := projection _ _ _ nominal
  dsimp only at fields
  obtain ⟨_, _, _, _, _, _, use, proj, _⟩ := fields _ kinds f mem
  exact Nameless.part proj fun c part => (sourcePlain passed scope
    ((traced_at constsTraced passed scope).1 _ (.inl ⟨_, use⟩) c part)).noName

/-- What an accepted program gives the values of every walked instance. -/
theorem unnamed_supply (passed : ModulesPass pr l3 sel p u) :
    RootValues.Supply pr l3 p (Settled pr l3 p) (fun t => t.holdsName = false) Unnamed := by
  obtain ⟨_, facts⟩ := ViewProof.unit_facts passed
  have projection := RootFields.projection lookupByRoleOnly passed facts.arguments facts.applications
  exact {
    passed := ⟨sel, u, passed⟩
    arguments := facts.arguments
    applications := facts.applications
    decls := (ViewProof.formed_of passed facts.applications).declarations
    covered := fun h => h.walked.covered
    step := fun h request => h.step passed request
    literal := fun h => h.walked.complete.1
    applied := fun h => h.walked.applied
    kinds := fun h atDecl => (h.walked.complete.2 _ atDecl).1
    actual := by
      intro i a t h src proj _ _
      refine Nameless.part proj fun c part => PlainConst.noName ?_
      cases src with
      | written sc s x body use sub =>
        exact substitutedPlain passed (h.walked.covered.scope body) h.plain (.inl ⟨s, use⟩) sub part
      | inferred s inf =>
        cases inf with
        | constant sc _ source x _ body read item sub =>
          exact constantPlain passed (h.walked.covered.scope body) read item sub part
        | signature sc x _ hb item sub =>
          exact substitutedPlain passed (RootValues.covered_scope h.walked.covered (.inr hb)) h.plain
            (.inr item) sub part
      | argument sc hb mem => exact h.plain a mem c part
    const := by
      intro i sc s a h body use inScope
      exact ⟨inScope, PlainConst.noName (substitutedPlain passed (h.walked.covered.scope body) h.plain
        (.inl ⟨s, use⟩) rfl (.self _))⟩
    constScoped := fun h => h.1
    builders := fun _ _ => unnamed_builders
    arg := fun h mem => (Nameless.named_iff.mp h).1 _ mem
    run := by
      intro b t h
      have whole : (Ty.run b t).holdsName = false := h
      rw [Ty.holdsName] at whole
      exact whole
    constArg := by
      intro sc i id ts cs fs a h mem
      have closed : (AtInstance i (.named id ts cs fs)).holdsName = false := h.closed
      rw [AtInstance, Ty.subst] at closed
      exact ⟨(scoped_named.mp h.domain.2).2.1 _ mem,
        (Nameless.named_iff.mp closed).2.1 _ (List.mem_map.mpr ⟨a, mem, rfl⟩)⟩
    declared := by
      intro m n ts cs fs decl f h found mem _ _
      obtain ⟨types, consts, fns⟩ := Nameless.named_iff.mp h
      exact (Nameless.subst types consts fns).1 _ (field_unnamed passed projection found mem) }

#print axioms unnamed_supply

end Kernel.L3.LinkCapacity
