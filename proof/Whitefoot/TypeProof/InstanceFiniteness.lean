module

public import Whitefoot.TypeProof.WrittenCycles
public import Whitefoot.TypeProof.WrittenUses
public import Whitefoot.TypeProof.Generated
public import Whitefoot.TypeProof.Graph
public import Whitefoot.TypeProof.Calls
public import Whitefoot.TypeProof.PartTypes

/-! # Instance finiteness (FN-6)

Generated terms cover reachable functions and the types they request.
For owned parts the field-only bound suffices.
-/

@[expose] public section


namespace Kernel
namespace L3

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

private theorem generated_demand {a : Argument} {d : NominalDemand}
    (gen : Generated pr l3 p a) (demand : Demands pr l3 p a d) :
    Generated pr l3 p d.term ∧ ScopeOf pr l3 p (.decl d.scope.m d.scope.d.name) d.scope :=
  ⟨.part a d.term gen demand.2.2, PartTypes.scope_of_demand demand⟩

/-- Keep the declaring scope alongside the key so that a nested request
can read a field at the parent nominal's own arguments. -/
private theorem generated_requested {i : Instance} {d : NominalDemand}
    (gen : Generated pr l3 p (.function i.fn i.args))
    (scope : ∀ sc, Defined pr l3 p i.fn sc → ScopeOf pr l3 p i.fn sc)
    (req : Requested pr l3 p i d) :
    Generated pr l3 p d.term ∧ ScopeOf pr l3 p (.decl d.scope.m d.scope.d.name) d.scope := by
  induction req with
  | argument _ _ _ demand _ => exact generated_demand gen demand
  | inferred s a _ inferred demand _ =>
    exact generated_demand (.inferred i s a gen inferred) demand
  | written sc s a b _ defined use sub demand _ =>
    exact generated_demand (.use i.fn sc i.args s a b (scope sc defined) gen use sub) demand
  | nested parent s a b _ _ use sub demand _ ih =>
    exact generated_demand
      (.field _ _ parent.scope parent.args s a b ih.2 ih.1 use sub) demand

/-- Project a cover of terms to one of functions. Non-functions may
repeat the entry since the cover is restricted and deduplicated below. -/
def functionInstance (r : Modules.DeclRef) : Argument → Instance
  | .function fn args => ⟨fn, args⟩
  | _ => root r

private theorem finiteInstances {u : Modules.BoundUnit}
    (formed : Formed pr l3 p) (hu : Modules.boundUnit p = .ok u)
    (finite : FiniteSet (Generated pr l3 p)) :
    FiniteInstances pr l3 p := by
  refine ⟨finite, ?_⟩
  intro r entry
  obtain ⟨reached, edge⟩ := callsCovered pr l3 p u formed hu r entry
  have inferred : ∀ i s a, Reachable pr l3 p r i → Inferred pr l3 p i s a →
      Generated pr l3 p a :=
    fun i s a hi ha => .inferred i s a (reached i hi) ha
  have needed : ∀ key, Needed pr l3 p r key → Generated pr l3 p key := by
    rintro _ ⟨i, d, hi, req, rfl⟩
    exact (generated_requested (reached i hi)
      (fun _ => reachable_definition_scope hu entry hi) req).1
  refine ⟨?_, ?_, inferred, ?_, needed, ?_⟩
  · apply Cover.finiteSet
    apply (finite.cover.map (functionInstance r)).mono
    intro i hi
    exact ⟨_, reached i hi, rfl⟩
  · apply Cover.finiteSet
    apply finite.cover.mono
    rintro a ⟨i, s, hi, ha⟩
    exact inferred i s a hi ha
  · exact (finite.cover.mono needed).finiteSet
  · intro i j s hi request
    have step : Walk (Calls pr l3 p) i j := .next i j j ⟨s, request⟩ (.refl j)
    exact ⟨reached j (GeneratedProof.joinWalk hi step), edge i j s hi request⟩

end L3

private theorem generatedFinite_of (resolve : LookupExtendsResolve)
    (acyclic : Modules.AcceptedGraphAcyclic) (edges : WrittenEdges) : GeneratedFinite :=
  generatedFinite_of_parts (writtenCyclesStayInModule_of_lookup resolve acyclic)
    writtenUsesFinite edges

theorem instancesFinite_of (resolve : LookupExtendsResolve)
    (acyclic : Modules.AcceptedGraphAcyclic) (edges : WrittenEdges) : InstancesFinite := by
  intro pr l3 p formed passes bound
  obtain ⟨_, typed⟩ := bound
  obtain ⟨_, raw⟩ := L3.typedUnitOk typed
  have finite := (generatedFinite_of resolve acyclic edges pr l3 p formed passes).2
  exact ⟨L3.finiteInstances formed raw finite,
    fun _ _ view _ entry => L3.successors_of_view view entry⟩

theorem partTypesFinite_of (resolve : LookupExtendsResolve)
    (acyclic : Modules.AcceptedGraphAcyclic) (edges : WrittenEdges)
    (expanded : ExpandedArguments) (roles : LookupByRoleOnly) : PartTypesFinite := by
  rintro inv t ⟨_, pr, l3, p, rfl, formed, passes⟩ applied
  have fields := (generatedFinite_of resolve acyclic edges pr l3 p formed passes).1
  exact partTypesFromFields_of expanded roles pr l3 p formed fields t applied

theorem generatedFinite : GeneratedFinite :=
  generatedFinite_of lookupExtendsResolve Modules.acceptedGraphAcyclic writtenEdges

theorem instancesFinite : InstancesFinite :=
  instancesFinite_of lookupExtendsResolve Modules.acceptedGraphAcyclic writtenEdges

end Kernel
