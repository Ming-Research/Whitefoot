module

public import Whitefoot.ReadProgram.StaticConstants
public import Whitefoot.ReadProgram.Released

/-! # Constant declarations in the generated site machine -/

@[expose] public section

namespace Kernel.ReadProgram.Laws

variable {g : Given} {program : SourceProgram} {r : Parallel}

/-- The ownership reader installs releases without changing constant lookup. -/
theorem installedConstant (read : readParallel g program = .ok r)
    (names : r.built.constantNames.Nodup) (x : String) :
    r.code.base.params.constant r.code.base.source x =
      (constantNamed r.built.constants x).map (·.value) := by
  have static : r.built.constants.all (fun c => !c.value.releaseWork) = true := by
    rw [(parallelSource read).1]
    exact StaticConstants.staticValues (partsOf g program)
  obtain ⟨tc, installed⟩ := releases read
  rw [installed]
  exact rowInputs_constant r.built r.outer (selectedOf r.built) r.code.base.source x names static

/-- The declaration supplying the state type also supplies the value at the
initial root, with either trace setting. -/
theorem constantRoot (read : readParallel g program = .ok r)
    (names : r.built.constantNames.Nodup) {x : String} {ty : MT} {k : Option Int}
    (declared : r.input.chapterSetting.constant x = some (ty, k)) :
    ∃ c ∈ r.built.constants, constantName c.id = x ∧ ty = .owned c.type ∧ k = c.int? ∧
      (x, c.value) ∈ Code.consts r.code ∧
      ∀ record, (Machine.start r.code record).store.root? (.constant x) = some (.owned c.value) := by
  change constantTable r.built.constants x = some (ty, k) at declared
  unfold constantTable at declared
  obtain ⟨c, hit, pair⟩ := Option.map_eq_some_iff.mp declared
  have found : r.code.base.params.constant r.code.base.source x = some c.value := by
    rw [installedConstant read names, hit]
    rfl
  have id := constantNamed_id hit
  exact ⟨c, id.1, id.2, (congrArg Prod.fst pair).symm, (congrArg Prod.snd pair).symm,
    RowParams.constant_mem found, fun record => SiteCode.start_constant (c := r.code) record found⟩

/-- The constants field of StateReading with the actual code's bound list.
The two remaining declaration obligations concern names and type checking. -/
theorem stateConstants (read : readParallel g program = .ok r)
    (names : r.built.constantNames.Nodup)
    (typed : ∀ c ∈ r.built.constants, fitsTy r.input.cells c.type c.value = true)
    (x : String) (ty : r.input.chapterSetting.Ty) (k : Option Int)
    (declared : r.input.chapterSetting.constant x = some (ty, k)) :
    r.input.chapterSetting.referent ty = none ∧
      ∃ w, (x, w) ∈ Code.consts r.code ∧ r.input.chapterSetting.typed w ty = true ∧
        ∀ z, k = some z → ∃ bits signed, w = .int bits signed z := by
  change MT at ty
  obtain ⟨c, mem, _, rfl, rfl, installed, _⟩ := constantRoot read names declared
  refine ⟨rfl, c.value, installed, typed c mem, ?_⟩
  intro z value
  unfold ConstEntry.int? at value
  split at value <;> try contradiction
  rename_i bits signed n eq
  cases value
  exact ⟨bits, signed, eq⟩

#print axioms constantRoot
#print axioms stateConstants

end Kernel.ReadProgram.Laws
