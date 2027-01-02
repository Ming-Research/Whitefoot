module

public import Whitefoot.ReadProgram.BinaryResult
public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.ReadProgram.ForwardReading

/-! # Reading the rows after the ownership walk has supplied releases -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
local instance releasedDecEq : DecidableEq Ty := Ty.decEq

/-- Keep the inputs used before the ownership walk installs the releases.
The authority check must use those same signatures and module lookups. -/
def ownershipInputs (b : Built) (o : Outer) :=
  let rows := rowInputs b o (selectedOf b)
  bodyInputs b o rows (chapterInput b o rows)

private theorem releasesAt {b : Built} {o : Outer} {sites : List SourceSite} {ps : Points}
    (read : readPointsChecked b o sites = .ok ps) :
    ∃ inp, ownershipInputs b o = some inp ∧
      ps.code.base.params = ps.bodies.params inp.tc (rowInputs b o (selectedOf b)) := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp found
    generalize h : Except.mapError _ _ = result at read
    cases result <;> cases read
    exact ⟨inp,found,rfl⟩
  · cases read

private theorem callReleases {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) :
    ∃ inp, ownershipInputs b o = some inp ∧ calls.points.code.base.params =
      calls.points.bodies.params inp.tc (rowInputs b o (selectedOf b)) := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact releasesAt ps

variable {g : Given} {program : SourceProgram} {r : Parallel}
local notation "prm" => r.code.base.params
local notation "src" => r.built.source

theorem installedInputs (read : readParallel g program = .ok r) :
    ∃ inp, ownershipInputs r.built r.outer = some inp ∧
      prm = r.calls.points.bodies.params inp.tc (rowInputs r.built r.outer (selectedOf r.built)) := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g program) (outerOf (builtOf g program))
      (programSites (builtOf g program) (outerOf (builtOf g program))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    exact callReleases result

theorem releases (read : readParallel g program = .ok r) :
    ∃ tc, prm = r.calls.points.bodies.params tc (rowInputs r.built r.outer (selectedOf r.built)) := by
  obtain ⟨inp, _, installed⟩ := installedInputs read
  exact ⟨inp.tc, installed⟩

theorem inventory (read : readParallel g program = .ok r) : L3.ProgramInventory r.input.inv := by
  change L3.ProgramInventory r.built.inv
  rw [(parallelSource read).1]
  exact programInventory g program

theorem diagnostics (read : readParallel g program = .ok r) :
    (∀ row ts ws why, (prm).operation row ts ws = .error why →
      stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts) ∧
    (∀ path why, (prm).callee src path = .unresolved why →
      stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts) ∧
    (∀ v why, (prm).outcome src v = .error why →
      stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts) := by
  obtain ⟨tc,h⟩ := releases read
  rw [h]
  exact ⟨ReaderTexts.operation r.built r.outer (selectedOf r.built),
    ReaderTexts.callee r.built r.outer (selectedOf r.built),
    ReaderTexts.outcome r.built r.outer (selectedOf r.built)⟩

theorem TypesRead.rows (read : readParallel g program = .ok r)
    (origins : ReturningRows r.built r.outer prm r.input (resultLookup r.input)) :
    ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ (key : String) (args : List Tree) (ty : MT)
      (ts : List MT) (ws : List Owned) (w : Owned),
    rowApplied prm src x.2 = some (key,args) → r.params.exprTy f x.1 x.2 = some ty →
    args.map (operandTy r.params f x.1) = ts.map some → TypedAs r.input.chapterSetting ts ws →
    r.input.chapterSetting.apply key ws = some w → r.input.typed w ty = true :=
  TypesRead.rows_returning r.built r.outer prm r.input _ (resultFits (inventory read))
    origins

/-- ERR-3 at the actual call table, with its own carried invariants. -/
theorem outcomesOfCalls (read : readParallel g program = .ok r)
    (ok : letI := r.built.typeSys; Accepted r.calls.functions r.calls.nodeStates)
    (nodes : PropagationNodes r.built r.outer (selectedOf r.built) r.input r.calls)
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ statementsOf f)
    (e : Tree) (ty : MT) (form : propagated? x.2.stmt = some e)
    (typed : r.params.exprTy f x.1 e = some ty) (w : Owned) (fit : r.input.typed w ty = true) :
    OutcomeRead r.input.chapterSetting prm src ty ((r.params.declared f.name).map (·.resultTy)) w := by
  obtain ⟨tc,h⟩ := releases read
  have same : r.params.exprTy = (stateParams r.built r.outer
      (rowInputs r.built r.outer (selectedOf r.built)) r.input).exprTy := by
    change (stateParams r.built r.outer prm r.input).exprTy = _
    rw [h]; rfl
  rw [same] at typed
  have decl : r.params.declared = (stateParams r.built r.outer
      (rowInputs r.built r.outer (selectedOf r.built)) r.input).declared := rfl
  rw [decl,h]
  exact PlacesRead.outcomes r.built r.outer (selectedOf r.built) r.input r.calls
    (fun t x requirement => (r.built.carrying.carries (.owned t)).flatMap
      (Lifted.reads r.built.constantNames x requirement))
    (inventory read) ok nodes f hf x hx e ty form typed w fit

end Kernel.ReadProgram.Laws
