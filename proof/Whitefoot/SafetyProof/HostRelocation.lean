module

public import Whitefoot.SafetyProof.HostBindings
public import Whitefoot.MemberRows

@[expose] public section


namespace Kernel.MemberEntry.HostRelocation

variable (w : MemberAt) (act : ActId)

def parameter {ρ : RelSetting} (e : RootEntry ρ) : RootEntry ρ :=
  { e with held := w.held act e.held }

def target {T : Type} (x : Place × T) : Place × T := (w.place act x.1, x.2)

private theorem groups {T : Type} (f g : String → Option (List (Place × T)))
    (names : List String)
    (each : ∀ x, g x = (f x).map (List.map (target w act))) :
    (do
      let gs ← names.mapM g
      pure gs.flatten : Option (List (Place × T))) =
    (do
      let gs ← names.mapM f
      pure gs.flatten : Option (List (Place × T))).map (List.map (target w act)) := by
  have same : names.mapM g = (names.mapM f).map (List.map (List.map (target w act))) := by
    induction names with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, List.mapM_cons, each, ih]
      cases f x <;> cases xs.mapM f <;> rfl
  rw [same]
  cases names.mapM f with
  | none => rfl
  | some gs =>
    change some (gs.map (List.map (target w act))).flatten = some (gs.flatten.map (target w act))
    rw [List.map_flatten]

/-- Selection commutes with relocation even if two names have the same
home. Each range contributes its captured elements in the original order. -/
theorem targets {σ : StateSetting} (ps : List (RootEntry σ.toRelSetting)) (names : List String) :
    hostTargets? σ (ps.map (parameter w act)) names =
      (hostTargets? σ ps names).map (List.map (target w act)) := by
  unfold hostTargets?
  apply groups
  intro x
  have lookup : (ps.map (parameter w act)).find? (·.name == x) =
      (ps.find? (·.name == x)).map (parameter w act) := by
    rw [List.find?_map]
    rfl
  rw [lookup]
  cases ps.find? (·.name == x) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, parameter]
    cases σ.referent e.ty with
    | none => rfl
    | some ty =>
      simp only [Option.bind_some]
      cases e.held with
      | owned | ref => rfl
      | range b es ks =>
        cases σ.element ty with
        | none => rfl
        | some el =>
          change some ((es.map (w.place act)).map (·, el)) =
            some ((es.map (·, el)).map (target w act))
          simp only [List.map_map, Function.comp_def, target]

theorem passed {σ : StateSetting} {sig : EntrySig σ} {args : List Owned} {writes : List Place}
    {ps : List (RootEntry σ.toRelSetting)} {ts : List (Place × σ.Ty)} {hs : List Held}
    (given : HostPassed σ sig args writes ps ts) (actual : ps.map (·.held) = hs) :
    HostPassed σ sig args (writes.map (w.place act)) (ps.map (parameter w act))
      (ts.map (target w act)) ∧
    (ps.map (parameter w act)).map (·.held) = hs.map (w.held act) := by
  obtain ⟨types, bases, values, selected, places⟩ := given
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_map, ← types]
    apply List.map_congr_left
    intro e _
    cases e with
    | mk name root held ty => cases held <;> rfl
  · intro e he
    obtain ⟨a, mem, rfl⟩ := List.mem_map.mp he
    have same : (w.held act a.held).base.isSome = a.held.base.isSome := by cases a.held <;> rfl
    exact same.trans (bases a mem)
  · unfold HostValuesAgree at values ⊢
    rw [List.filterMap_map, ← values]
    apply congrArg (fun f : RootEntry σ.toRelSetting → Option Owned => ps.filterMap f)
    funext e
    cases e with
    | mk name root held ty => cases held <;> rfl
  · rw [targets w act (σ := σ), selected]
    rfl
  · rw [← places, List.map_map, List.map_map]
    rfl
  · rw [← actual, List.map_map, List.map_map]
    rfl

#print axioms passed

end Kernel.MemberEntry.HostRelocation
