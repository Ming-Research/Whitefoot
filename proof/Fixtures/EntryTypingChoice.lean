import Fixtures.HandleOrigins
import Whitefoot.CreationTypes
import Whitefoot.TypeProof.ActualCells

/-! # A frozen value with two possible entry typings -/

namespace Probe.EntryTypingChoice

open Kernel OwnFixture.EntryArguments OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

private def decision := Ty.prelude "DecisionState" []
private def object : StartObject := ⟨.frozen, 1, .agg false 0 .nil, releaseWalk actual Ty.bool⟩
private def input : EntryStart := { caller := [("f", .handle ([], 0))], objects := [object] }
private def caller (t : Ty) (_ : String) := Ty.prelude "Frozen" [t]
private def content (t : Ty) (_ : Nat) := t

private theorem same_walk : releaseWalk actual Ty.bool = releaseWalk actual decision := by
  funext v
  cases v with
  | agg _ tag _ =>
    match tag with
    | 0 | 1 | 2 | _ + 3 => rfl
  | _ => rfl

private theorem reading (t : Ty) (choice : t = Ty.bool ∨ t = decision) :
    StartTyped actual (some {}) [] input (caller t) (content t) where
  objects := by
    intro i x get
    cases i with
    | zero =>
      cases get
      rcases choice with rfl | rfl
      · exact ⟨by decide +kernel, rfl⟩
      · exact ⟨by decide +kernel, same_walk⟩
    | succ => cases get
  caller := by
    intro x v mem
    simp only [input, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    rcases choice with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  args := by intro b eq x t mem; cases eq; cases mem
  refs := by intro b eq x t mem; cases eq; cases mem

private theorem formed : StartFormed actual (some {}) input where
  formed := formed_of_check (by decide +kernel)
  kept := by intro b eq; cases eq; intro x t h mem; cases mem
  typed := ⟨_, _, reading decision (.inr rfl), trivial⟩

/-- Even the registry fragment of the old universal premise is impossible. -/
theorem no_common_registry (nodes : NodeMap Pt Ty) :
    ¬ ∀ ct ot, StartTyped actual (some {}) [] input ct ot → True →
      ∃ H, EntryCreationTypes input nodes ot H := by
  intro all
  obtain ⟨_, a⟩ := all _ _ (reading Ty.bool (.inl rfl)) trivial
  obtain ⟨_, b⟩ := all _ _ (reading decision (.inr rfl)) trivial
  have eq := (a.read 0 object rfl).symm.trans (b.read 0 object rfl)
  exact (by decide +kernel : Ty.bool ≠ decision) (Option.some.inj eq)

private def nodes : NodeMap Pt Ty := { node := fun _ => none, object := fun _ => some Ty.bool }
private def initial : CreationList Ty := input.creations nodes.object

example : initial = [(([], 0), .frozen, Ty.bool)] := rfl

private theorem listed : EntryCreationTypes input nodes (content Ty.bool) initial :=
  EntryCreationTypes.canonical (fun _ _ _ => rfl)

private theorem held : EntryHandleTypes actual input initial (caller Ty.bool) (content Ty.bool) (some {}) where
  args := by intro x v h; cases h
  caller := by
    intro x v mem o has
    simp only [input, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    obtain rfl := List.mem_singleton.mp has
    exact ⟨(.frozen, Ty.bool), .head _, .head _⟩
  objects := by
    intro i x get o has
    cases i with
    | zero => cases get; cases has
    | succ => cases get

private def program : Started Script :=
  ⟨⟨[[fun _ => .finish (.ret [])]]⟩, input, formed.formed⟩

private def table : TypeTable := ⟨fun _ => { name := "Bool" }, fun i => [i]⟩
private def number (_ : Ty) := 0
private def valid (t : Ty) := t = Ty.bool

private theorem checked (i : Nat) (x : StartObject) (_ : input.objects[i]? = some x)
    (_ : x.kind = .frozen) : FrozenTypeCases table number valid (content Ty.bool i) :=
  ⟨rfl, "entry", [0], .head _, rfl⟩

example (agree : HandleTypeAgreement actual table number valid decision) :
    (object.walk object.value).Perm object.value.handles ∧
      (Machine.start program : Machine Pt).holdsShared (.owned object.value) = false :=
  HandleOrigin.start_lists (c := program) (nodes := nodes)
    (actualCells_lawful (Inventory.of []) L3.segmentsLengths) agree formed
    ⟨_, _, initial, reading Ty.bool (.inl rfl), trivial, listed, held, checked⟩ 0 object rfl

example {env : Env} {last : Machine Pt} {track : Machine Pt → CreationList Ty → Prop}
    (agree : HandleTypeAgreement actual table number valid decision)
    (history : CreationHistory program env last track initial)
    (rows : ActualCreationFacts program env last actual nodes [] track table number valid) :
    CreationsListHandles program env last :=
  creationsListHandles (actualCells_lawful (Inventory.of []) L3.segmentsLengths) agree formed
    ⟨_, _, initial, reading Ty.bool (.inl rfl), trivial, listed, held, checked, history⟩ rows

-- The machine trail supplies the history for exactly this declaration.
private def execution (env : Env) : Realized (Started Script) Pt Ty where
  code := program
  env := env
  tc := actual
  pr := fun _ _ _ => false
  prog := [{}]
  nodeOf := nodes
  val := fun _ _ _ => 0

example (env : Env) (last : Machine Pt) :
    HandleTypes.Trail (execution env).run (Machine.start program) initial ∧
      CreationTypesAt (Machine.start program : Machine Pt) initial :=
  ⟨(CreationHistory.of_run (execution env) last).first, CreationTypesAt.start listed⟩

/-- The same choice suffices for both the initial store and the actual
trail, without a separate history or a type-table premise for the start. -/
example (env : Env) (last : Machine Pt)
    (agree : HandleTypeAgreement actual table number valid decision)
    (rows : ActualCreationFacts program env last actual nodes [] (HandleTypes.Trail (execution env).run)
      table number valid) :
    FrozenHoldsNoShared (Machine.start program : Machine Pt) ∧ CreationsListHandles program env last := by
  have safe : HandleOrigin.FrozenContents input := by
    intro i x get _ o mem
    cases i with
    | zero => cases get; cases mem
    | succ => cases get
  exact ⟨HandleOrigin.initial_frozen (c := program) agree (reading Ty.bool (.inl rfl)) listed held safe,
    (execution env).creationLists last (actualCells_lawful (Inventory.of []) L3.segmentsLengths)
      agree (reading Ty.bool (.inl rfl)) listed held safe rows⟩

end Probe.EntryTypingChoice
