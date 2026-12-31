module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.StateProof.CallReads

/-!
# The parameters a return reads

The witnesses in `ArgumentsGiven` can depend on the valuation. The control
that made the call fixes the held values, and the signature fixes their
order and types. Use the callee's entry bindings even if the body has
since rebound a parameter.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {info : CallInfo σ} {st : State σ} {v : SValuation}
  {passed : List (String × Held)}

def parameters (act : ActId) (info : CallInfo σ) (passed : List (String × Held)) :
    List (RootEntry σ.toRelSetting) :=
  info.ctx.params.filterMap fun p =>
    (passed.lookup p.1).map fun h => ⟨p.1, .binding act (entryName p.1), h, p.2⟩

theorem at_entry (act : ActId) :
    ParametersAtEntry act (parameters act info passed) ∧
      ∀ e ∈ parameters act info passed, (e.name, e.held) ∈ passed := by
  constructor
  · intro e he _
    obtain ⟨p, _, found⟩ := List.mem_filterMap.mp he
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · intro e he
    obtain ⟨p, _, found⟩ := List.mem_filterMap.mp he
    obtain ⟨_, look, rfl⟩ := Option.map_eq_some_iff.mp found
    exact RelSubst.mem_of_lookup look

def saved (act : ActId) (e : RootEntry σ.toRelSetting) : RootEntry σ.toRelSetting :=
  { e with root := .binding act (entryName e.name) }

private theorem saved_eq (act : ActId) (distinct : (passed.map Prod.fst).Nodup)
    (ps : List (RootEntry σ.toRelSetting)) (given : ∀ e ∈ ps, (e.name, e.held) ∈ passed) :
    ((ps.map fun e => (e.name, e.ty)).filterMap fun p =>
      (passed.lookup p.1).map fun h => (⟨p.1, .binding act (entryName p.1), h, p.2⟩ : RootEntry σ.toRelSetting)) =
      ps.map (saved (σ := σ) act) := by
  induction ps with
  | nil => rfl
  | cons e es ih =>
    have look := StateProof.CallReads.lookup_of_mem distinct (given e List.mem_cons_self)
    rw [List.map_cons, List.filterMap_cons, List.map_cons,
      ih (fun x hx => given x (List.mem_cons_of_mem _ hx))]
    simp [look, saved]

/-- One list works for all the valuations covering the argument evaluation. -/
theorem return_args (act : ActId) (distinct : (passed.map Prod.fst).Nodup)
    (given : ∃ ps, ReturnArgs σ st info v ps ∧ ∀ e ∈ ps, (e.name, e.held) ∈ passed) :
    ReturnArgs σ st info v (parameters act info passed) := by
  obtain ⟨ps, ⟨names, keys, each⟩, held⟩ := given
  unfold parameters
  rw [← names, saved_eq (σ := σ) act distinct ps held]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact names
  · rw [List.map_map]
    exact keys
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact each x hx

end Kernel.DescribeProof.Returns
