module

public import Whitefoot.Prelude.Supplied
public import Whitefoot.ReadProgram.LinkCapacity
public import Whitefoot.TypeProof.ActualCells
public import Whitefoot.TypeProof.ViewSources

/-! # Arguments of the supplied applications an entry reaches

Their constants are literals and their type arguments have a layout, so the
steps that read them return a result. Linking needs neither: see
`OperandArguments`, which covers the functions no entry reaches as well. -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude L3

theorem selectedConsts {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    sel.consts = app.consts.map (CArg.subst []) := by
  unfold specializationOf at chosen
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    rfl
  · contradiction

/-- Substituting the empty list leaves literals as they are. -/
theorem literalConsts {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (values : ∀ c ∈ app.consts, ∃ n, c = .lit n) : sel.consts = app.consts := by
  rw [selectedConsts chosen]
  conv =>
    rhs
    rw [← List.map_id app.consts]
  apply List.map_congr_left
  intro c hc
  obtain ⟨n, rfl⟩ := values c hc
  rfl

/-- What the entry's checks give every type and constant its calls supply. -/
theorem entrySupply (e : SuccessfulEntry) :
    RootValues.Supply e.pr e.l3 e.p e.reaches (RootValues.Closed e) RootValues.Constant := by
  obtain ⟨sel, u, passed⟩ := e.modules
  have formed := (moduleVerdictSources _ _ sel _ u passed).1
  have checks := (rootInstanceChecks e).1
  have evals := writtenConstsEvaluate _ _ sel _ u passed
  obtain ⟨_, unit⟩ := ViewProof.unit_facts passed
  have facts : RootValues.Facts e := ⟨checks, evals, rootArgumentsLiteral e checks evals, constsTraced,
    boundaryConstsQuiet, inventoryConditionsGiveOnce, formed.arguments, formed.declarations,
    rootFieldsConcrete.1 _ _ sel _ u passed⟩
  exact facts.supply unit.applications

/-- A type an entry supplies has a layout, whether or not a value of it is
made. Its descent stays concrete, and the modules admit no layout cycle. -/
theorem closedLayout {e : SuccessfulEntry} {t : Ty} (closed : RootValues.Closed e t) :
    ∃ pair, layoutOf e.inv t = some pair := by
  obtain ⟨sel, u, passed⟩ := e.modules
  obtain ⟨formed, fn6, regular, _⟩ := moduleVerdictSources _ _ sel _ u passed
  have checks := (rootInstanceChecks e).1
  have evals := writtenConstsEvaluate _ _ sel _ u passed
  have needed : ∀ x ∈ rootNominals t, ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some x := by
    intro x hx
    obtain ⟨mem, own⟩ := List.mem_filter.mp hx
    cases x with
    | named id ts cs fs =>
      cases id with
      | program m n => exact closed.requests m n ts cs fs mem
      | _ => simp at own
    | _ => simp at own
  refine layoutOfDescendants partTypesFinite regular (fun x path =>
    (RootFields.needed_descendants e formed (rootFieldsConcrete.1 _ _ sel _ u passed)
      inventoryConditionsGiveOnce constsTraced checks evals (rootArgumentsLiteral e checks evals) path
      closed.concrete needed).1) fun cyclic => ?_
  have fields := (generatedFinite _ _ _ formed fn6).1
  exact rootCycleTransfer.2 _ _ sel _ u passed (RootCycles.open_of_recurs formed.declarations
    (fun x hx => (partTypesFromFields _ _ _ formed fields x hx).cover)
    t closed.concrete.1 (RootCycles.recurs_of_cyclicBelow cyclic))

/-- A page of an element with a layout holds at least one element. -/
theorem closedPage {e : SuccessfulEntry} {t : Ty} (closed : RootValues.Closed e t) (inputs : Inputs) :
    0 < (executionCells e.inv inputs).pageSize (Ty.prelude "Paged" [t]) := by
  obtain ⟨pair, layout⟩ := closedLayout closed
  have size : (executionCells e.inv inputs).pageSize (Ty.prelude "Paged" [t]) =
      pageLength (strideCeiling pair) := by
    show (match layoutOf e.inv t with | some pair => pageLength (strideCeiling pair) | none => 0) = _
    rw [layout]
  rw [size]
  exact ActualCells.page_positive pair

#print axioms entrySupply
#print axioms closedLayout
#print axioms closedPage

end Kernel.ReadProgram.Parallel
