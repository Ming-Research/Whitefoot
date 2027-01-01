module

public import Whitefoot.Prelude.LinkedLayout
public import Whitefoot.CallProof.RowSources

/-! # Destinations of supplied controls under member redirection -/

@[expose] public section


namespace Kernel.Prelude

theorem SuppliedAction.binding {P : Type} {a : ActId} {ctl : Control P}
    (h : SuppliedAction a ctl) {q : Place} (mem : q ∈ ctl.ownPlaces) :
    ∃ x, q = Place.binding a x := by
  cases ctl <;> simp only [SuppliedAction, Control.ownPlaces] at h mem
  case close =>
    obtain ⟨⟨x, rfl⟩, rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | more
    · exact ⟨x, rfl⟩
    · exact ⟨resultName, List.mem_singleton.mp more⟩
  case scopeExit =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact h p hp
  all_goals
    first
    | exact False.elim h
    | exact ⟨resultName, (List.mem_singleton.mp mem).trans h⟩

/-- The supplied part of ControlsNameOwnAt. Even without a source node
the result holds for every list of opened bindings. A member can only
redirect the destination to a copy. -/
theorem LinkedSites.control_places {C : Type} [Code C SourcePt] {code : C} {c : LinkedSites} {inv : Inventory} {env : Env}
    {apps : List Application} (link : sourceDefinitions inv env.inputs apps = some c.definitions)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {base : PointLayout SourcePt} {name : String}
    (mark : (c.layout base).supplied f.point = some name)
    (running : RunningFrame code env m s st f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl)
    {q : Place} (mem : q ∈ ctl.ownPlaces) :
    (∃ d x, (st.reached q).root = .binding d x) ∧
      (CopyRoot (st.reached q).root ∨ ∀ opened, ¬ PassedIn opened m.store f.act (st.reached q)) := by
  obtain ⟨row, found⟩ := marked_iff.mp mark
  rw [rowAt_supplied found] at ran
  rcases suppliedRow_action link found ran with action | ⟨_, rfl⟩
  · obtain ⟨x, eq⟩ := action.binding mem
    rcases CallProof.reached_or_copy running.1 (List.mem_of_find?_eq_some running.2.2.1) q with same | copy
    · rw [same, eq]
      refine ⟨⟨f.act, x, rfl⟩, .inr ?_⟩
      rintro opened (⟨a, y, root, ne⟩ | ⟨o, root, _⟩)
      · exact ne (Root.binding.inj root).1.symm
      · cases root
    · obtain ⟨d, i, root⟩ := copy
      exact ⟨⟨d, copyName i, root⟩, .inl ⟨d, i, root⟩⟩
  · cases mem

end Kernel.Prelude
