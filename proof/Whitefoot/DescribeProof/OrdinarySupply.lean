module

public import Whitefoot.DescribeProof.OrdinaryFrames
public import Whitefoot.SafetyPremises.States

/-! # Supplied calls with ordinary activation allocation

These conversions use the ordinary machine's monotone allocation. A
private guard frame instead needs the actual installation interval.
-/

@[expose] public section


namespace Kernel.SuppliedRuns

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m₀ m : Machine SourcePt} {s₀ s : StrandId} {x y : Strand SourcePt} {f g : Frame SourcePt}
  {fn : String} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
  {written : List (R.setting src).Ty}

/-- The converse of SuppliedRuns.act given all the other entry
obligations. A formed start is needed for ordinary frame freshness. -/
theorem of_number (formed : start.Formed)
    (began : RunningFrom (R.code src) env (R.startOf src start) m₀ s₀ x f)
    (entry : (R.layout src).entry fn = some f.point)
    (first : (R.layout src).supplied f.point = some fn)
    (since : Reaches (R.code src) env m₀ m)
    (runs : RunningFrom (R.code src) env (R.startOf src start) m s y g)
    (eq : g.act = f.act) (point : (R.layout src).supplied g.point = some fn)
    (decl : R.declaration src fn = some (sig, ty, written))
    (met : EntryMeets (R.setting src) sig
      (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f m₀)) :
    SuppliedRuns (R := R) src env start m₀ s₀ x f m s y g fn sig ty written :=
  ⟨began, entry, first, since, runs,
    (Invocation.of_paths (c := R.started src start formed) began since runs).mpr eq,
    point, decl, met⟩

/-- If a consumer already has an execution, recover the interval on
that execution, including the zero-step case of an immediate return. -/
theorem on_history (run : SuppliedRuns (R := R) src env start m₀ s₀ x f m s y g fn sig ty written)
    {before later : List (Machine SourcePt)} {formed : start.Formed}
    (ex : Execution (R.started src start formed) env (m :: later))
    (sub : (m₀ :: before) <:+ (m :: later)) :
    FrameSlot.Same (m₀ :: before) (m :: later) s₀ s x y f g := by
  obtain ⟨_, _, found, pending, _, top⟩ := run.began
  obtain ⟨_, _, look, empty, _, stack⟩ := run.runs
  exact (FrameSlot.ordinary ex sub found pending top look empty stack).mpr run.act

end Kernel.SuppliedRuns
