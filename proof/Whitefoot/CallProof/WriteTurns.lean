module

public import Whitefoot.LiveRootTypes
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! # Carry a listed write back to the step that was asked about [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open AccessComparison

variable {C P Q T : Type} [Code C P] {c : C} {env : Env}
  {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
  {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
  {rootTy : Machine P → Root → Option T} {declared : Machine P → Root → T → Prop}
  {external : Machine P → Root → Prop} {listed : Machine P → Q → Place → Prop}

/-- Keep a concrete type until the final projection to WritesTyped.
In particular two failed lookups cannot establish this witness. -/
def ConcretePath (tc : TypeCells T) (ty : T) (v : Owned) (path : Path) (want : Option T) : Prop :=
  ∃ u, want = some u ∧
    (typeAtPath tc ty v path = some u ∨ (u = tc.word ∧ DescriptorWordAt tc ty v path))

theorem ConcretePath.project {ty : T} {v : Owned} {path : Path} {want : Option T}
    (h : ConcretePath tc ty v path want) :
    typeAtPath tc ty v path = want ∨ (want = some tc.word ∧ DescriptorWordAt tc ty v path) := by
  obtain ⟨u, rfl, part | ⟨rfl, desc⟩⟩ := h
  · exact .inl part
  · exact .inr ⟨rfl, desc⟩

/-- What remains on the path through the selected launch. The type
walk applies only when the selected root holds an owned value. -/
def WriteAtLaunch (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (tc : TypeCells T) (typeOf : Q → Option T)
    (start now : Machine P) (g : Frame P) (k : MemberKey) (a : Access) (t : T) : Prop :=
  ∃ u ∈ ((views g.point).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
    (u.defines = true → now.store.root? a.place.root = none) ∧
    (u.place = none ∨ ∃ q x, u.place = some q ∧ den start g k.index q x ∧ x.covers a.place = true ∧
      (∃ u, typeOf q = some u) ∧ ∀ v, now.store.root? a.place.root = some (.owned v) →
        ConcretePath tc t v x.path (typeOf q))

#print axioms ConcretePath.project

end Kernel.CallProof
