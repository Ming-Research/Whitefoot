module

public import Whitefoot.CallProof.Covers
public import Whitefoot.StateCallLengths

/-! # Lengths at a member call after substitution [EFF-1, EFF-2] -/

@[expose] public section


namespace Kernel.CallProof

/-- A call contributes a path to the length or to a containing
place, with the very same actual argument and position names. This
uses only the callee's checked boundary, including for supplied calls. -/
theorem contribution_length {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {f : Fn T K}
    {body : BodyView T} {i : Nat} {site : CallSite} {paths : List CodePath} {a : CodePath}
    (accepted : Accepted prog states) (node : (body.node i).callSite? = some site)
    (fn : prog.fn? site.callee = some f) {e : Entry} (entry : e ∈ f.boundary.row)
    (arg : f.boundary.argument site.args e.root = some (.ref paths)) (mem : a ∈ paths)
    {k : Nat} {step : RStep} (here : e.steps[k]? = some step) (uses : step.byLength = true) :
    ∃ x ∈ nodeContributes prog body i, x.path.root = a.root ∧
      x.path.steps <+: (a.steps ++ ((e.steps.take k).map (substStep f.boundary site.args) ++ [.measure "len"])) := by
  have form := fnCheck_row (accepted f (List.mem_of_find?_eq_some fn))
  obtain ⟨o, ho, root, length⟩ := eff1Check_length form entry here uses
  obtain ⟨x, hx, eq⟩ := row_access (callee := f.boundary) (args := site.args) ho (by rw [eq_of_beq root]; exact arg) mem
  refine ⟨x.access, call_contributes node (boundary_of fn) hx, ?_⟩
  rw [eq]
  refine ⟨rfl, (List.prefix_append_right_inj a.steps).mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp length with same | around
  · rw [eq_of_beq same, List.map_append]
    exact List.prefix_refl _
  · obtain ⟨rest, split⟩ := List.isPrefixOf_iff_prefix.mp around
    rw [← split, List.map_append, List.append_assoc]
    exact List.prefix_append _ _

end Kernel.CallProof
