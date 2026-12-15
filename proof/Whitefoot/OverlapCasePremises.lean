import Whitefoot.OverlapCasePremisesWalk
import Whitefoot.PremiseWalk
import Whitefoot.OverlapCaseResults
import Whitefoot.OverlapCaseProof.Choice

/-!
# Part L12's per-machine premises on the first case of automatic overlap

The statements of part L12's two proof trees for every program take, of each
machine an execution reaches, premises a finite check of the machine can
decide (`Concurrency.lean`, `ConcurrencyLemmas.lean`). Here each holds of the
case's code with its one site (`OverlapCase.lean`), its judges, its views and
the places they stand for (`siteDenotes`), under every environment: the
walks of `OverlapCasePremisesWalk.lean` test every premise's form at each
machine under the two choices the case's one site admits, `PremiseWalk.lean`
carries them to every environment that chooses alike at the site, and the
forms' soundness (`PremiseFormsProof.lean`) gives the premises.

The premises the statements take of every point of the code, whatever the
store (`StartArgsAreValues`, `CellsAccumulate`), are hypotheses here, as is
an environment whose trusted base reports no exhaustion where a statement
takes one. `OverlapCaseTrees.lean` applies the statements to the case.
-/

namespace Kernel

/-- The places of the case's views stand for those `siteDenotes` gives. -/
theorem overlapCaseSitesOf_denotes : overlapCaseSitesOf.denotes = siteDenotes := by
  funext o n k q x
  exact propext (sitePlace_eq_some_iff o n k q x)

/-- Every environment chooses at the case's one site as one of the two walks
does, and every machine an execution under it with every order open reaches
is one orders naming one host effect and one end cover. -/
theorem overlapCase_walked (env : Env) :
    ∃ e₀, PremisesWalked overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e₀ ([], 0) env ∧
      ∀ m : Machine SourcePt, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
        ordersWithin 0 1 1 m = true := by
  have parts : ∀ (e : Env) (x : Machine SourcePt), overlapCasePremisesNode e x = true →
      premisesAt overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e ([], 0) x = true ∧
        ordersWithin 0 1 1 x = true := by
    intro e x hx
    simpa only [overlapCasePremisesNode, Bool.and_eq_true] using hx
  cases h : env.overlap [] 0 with
  | false =>
    have hk : env.overlap ([] : StrandId) 0 = ({} : Env).overlap [] 0 := h
    exact ⟨{}, PremisesWalked.of_walk overlapCase_premises_inOrder (fun x hx => (parts _ x hx).1) hk,
      fun m hr => (parts _ m (node_of_walk overlapCase_premises_inOrder (fun x hx => (parts _ x hx).1) hk hr)).2⟩
  | true =>
    have hk : env.overlap ([] : StrandId) 0 = overlapTaken.overlap [] 0 := h
    exact ⟨overlapTaken, PremisesWalked.of_walk overlapCase_premises_taken (fun x hx => (parts _ x hx).1) hk,
      fun m hr => (parts _ m (node_of_walk overlapCase_premises_taken (fun x hx => (parts _ x hx).1) hk hr)).2⟩

/-! ## The statements -/

/-- Each machine an execution of the case's code reaches, under any
environment, is faithful to its views (`StepsFaithful`): every access a
member makes is one its views cover, the site's view fits the row's members
and cells, each step touches only places its frame may touch, and the
handles are counted. -/
def OverlapCaseStepsFaithful : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), Reaches overlapCaseCode env (Machine.start overlapCaseCode) m →
    StepsFaithful overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes m

/-- No site of the case's code lists a cell, so every execution's cells are
lawful under any typing of their places (`CellsLawfulIn`). -/
def OverlapCaseCellsLawful : Prop :=
  ∀ (T : Place → Owned → Prop) (env : Env) (m : Machine SourcePt), CellsLawfulIn overlapCaseCode T env m

/-- Each member of the case's site, run alone from where an execution under
any environment started it, is never stuck, makes only accesses its views
cover and checks no copy's name (`ObligationsSound`). -/
def OverlapCaseObligationsSound : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    ObligationsSound overlapCaseCode overlapCaseCode.judges overlapCaseCode.views siteDenotes env m

/-- Every machine at which an execution of the case's code that overlaps
nothing stops, under an environment whose trusted base reports no
exhaustion, has every member returned (`MembersReturned`). -/
def OverlapCaseInOrderFinals : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env.inOrder (Machine.start overlapCaseCode) m →
    Final overlapCaseCode env.inOrder m → MembersReturned m

/-- Every machine at which an execution of the case's code stops, under an
environment whose trusted base reports no exhaustion, whatever its orders,
has every taken member completed and every member returned. -/
def OverlapCaseTakenFinals : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m →
    Final overlapCaseCode env m → MembersComplete m ∧ MembersReturned m

/-- Orders that name one host effect and one end cover every machine an
execution of the case's code reaches (`OrdersCover`). -/
def OverlapCaseOrdersCover : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), 1 ≤ env.inputs.hostOrder.length → 1 ≤ env.inputs.firstEnd.length →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → OrdersCover env m

/-- The premises of the member simulation hold at every machine an
execution of the case's code reaches, under any environment whose trusted
base reports no exhaustion, given that every start passes only values
(`MemberFacts`). -/
def OverlapCaseMemberFacts : Prop :=
  ∀ (T : Place → Owned → Prop) (env : Env) (m : Machine SourcePt),
    StartArgsAreValues overlapCaseCode → NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m →
    MemberFacts overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes T m

/-- The premises of the three pieces of the simulation hold at every machine
an execution of the case's code reaches whose orders cover it, under any
environment whose trusted base reports no exhaustion, given that every start
passes only values and every site's cells accumulate (`TakenFaithful`). -/
def OverlapCaseTakenFaithful : Prop :=
  ∀ (T : Place → Owned → Prop) (env : Env) (m : Machine SourcePt),
    StartArgsAreValues overlapCaseCode → CellsAccumulate overlapCaseCode T → NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → OrdersCover env m →
    TakenFaithful overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes T m

/-! ## Their proofs -/

theorem overlapCaseStepsFaithful : OverlapCaseStepsFaithful := by
  intro env m hr
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  rw [← overlapCaseSitesOf_denotes]
  exact hw.stepsFaithful hr

theorem overlapCaseCellsLawful : OverlapCaseCellsLawful := by
  intro T env m
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  exact hw.cellsLawful T m

theorem overlapCaseObligationsSound : OverlapCaseObligationsSound := by
  intro env m
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  rw [← overlapCaseSitesOf_denotes]
  exact hw.obligationsSound m

theorem overlapCaseTakenFinals : OverlapCaseTakenFinals := by
  intro env m hno hr hf
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  exact hw.finals hno hr hf

theorem overlapCaseInOrderFinals : OverlapCaseInOrderFinals := by
  intro env m hno hr hf
  have hno' : NoExhaustion env.inOrder := hno
  exact (overlapCaseTakenFinals env.inOrder m hno' hr hf).2

theorem overlapCaseOrdersCover : OverlapCaseOrdersCover := by
  intro env m hh he hr
  obtain ⟨_, _, hw⟩ := overlapCase_walked env
  exact ordersCover_of_ordersWithin (hw m (reaches_unordered hr)) (Nat.zero_le _) hh he

theorem overlapCaseMemberFacts : OverlapCaseMemberFacts := by
  intro T env m hv hno hr
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  have hsites := hw.sites T m
  rw [overlapCaseSitesOf_denotes] at hsites
  exact {
    separation := overlapCaseSeparationSound
    obligations := overlapCaseObligationsSound env m
    permitted := overlapCasePermittedChoice env
    values := hv
    inexhaustible := hno
    reached := hr
    faithful := overlapCaseStepsFaithful env m hr
    lawful := overlapCaseCellsLawful T env m
    names := hw.names m
    sites := hsites
    resources := hw.resources m }

theorem overlapCaseTakenFaithful : OverlapCaseTakenFaithful := by
  intro T env m hv hacc hno hr hc
  exact {
    sound := overlapCaseSeparationSound
    permitted := overlapCasePermittedChoice env
    startValues := hv
    accumulate := hacc
    noExhaustion := hno
    reached := hr
    faithful := overlapCaseStepsFaithful env m hr
    lawful := overlapCaseCellsLawful T env m
    covered := hc
    raceFree := ((overlapCaseSafe env).1 m (reaches_unordered hr)).2 }

end Kernel
