module

public import Whitefoot.OverlapCasePremisesWalk
public import Whitefoot.PremiseWalk
public import Whitefoot.OverlapCaseResults
public import Whitefoot.OverlapCaseProof.Choice
public import Whitefoot.SourceRowsProof
public import Whitefoot.SafetyMachine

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

That every argument a start passes is a value (`StartArgsAreValues`), at every
point of the code and whatever the store, holds of every code with sites from
a source (`SourceRowsProof.lean`). An environment whose trusted
base reports no exhaustion is a hypothesis where a statement takes one.
`OverlapCaseTrees.lean` applies the statements to the case.

The host may terminate an execution of the case at any step [HOST-2]: the
code takes no host effect before its end, so a termination after none is
always due. The statements of the machines an execution passes through speak
of a terminated execution too. Those of a final machine's members and of the
three pieces' premises speak only of an execution the host did not terminate
(`HostTerminated`): the host may terminate it while a member runs, and part
L12's pieces take that premise (`TakenFaithful`).
-/

@[expose] public section


namespace Kernel

/-- The places of the case's views stand for those `siteDenotes` gives. -/
theorem overlapCaseSitesOf_denotes : overlapCaseSitesOf.denotes = siteDenotes := by
  funext o n
  have same : overlapCaseSitesOf.denotes o n = (siteDenotes o n).place := by
    funext k q x
    exact propext (sitePlace_eq_some_iff o n k q x)
  exact congrArg (fun f => PlaceReading.mk f (fun _ _ _ => False) fun _ _ _ _ => False) same

/-- Every environment chooses at the case's one site as one of the two walks
does, and every machine an execution under it with every order open reaches,
the host's termination of one among them, is one orders naming one host
effect and one end cover. -/
theorem overlapCase_walked (env : Env) :
    ∃ e₀, PremisesWalked overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e₀ ([], 0) env ∧
      ∀ m : Machine SourcePt, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
        ordersWithin 0 1 1 m = true := by
  have parts : ∀ (e : Env) (x : Machine SourcePt), overlapCasePremisesNode e x = true →
      premisesAt overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e ([], 0) x = true ∧
        ordersWithin 0 1 1 x = true ∧ (x.ended.isSome || ordersWithin 0 0 0 x) = true := by
    intro e x hx
    simpa only [overlapCasePremisesNode, Bool.and_eq_true, and_assoc] using hx
  have orders : ∀ e : Env, e.inputs.termination = none →
      walk overlapCaseCode e.unordered (overlapCasePremisesNode e) (fun _ _ => ()) (fun _ _ => true)
        overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true →
      env.overlap ([] : StrandId) 0 = e.overlap [] 0 →
      ∀ m : Machine SourcePt, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
        ordersWithin 0 1 1 m = true := by
    intro e h0 hw hk m hr
    rcases reaches_choice h0 hw (fun x hx => premisesAt_reads (parts e x hx).1) hk hr with hm | ⟨x, hx, ht⟩
    · exact (parts e m (walk_reaches hw hm)).2.1
    · have hT := terminate_from ht
      have hx' := (parts e x (walk_reaches hw hx)).2.2
      rw [hT.live] at hx'
      exact ordersWithin_terminated hT (by simpa using hx')
  cases h : env.overlap [] 0 with
  | false =>
    have hk : env.overlap ([] : StrandId) 0 = ({} : Env).overlap [] 0 := h
    exact ⟨{}, PremisesWalked.of_walk overlapCase_premises_inOrder (fun x hx => (parts _ x hx).1) rfl hk,
      orders {} rfl overlapCase_premises_inOrder hk⟩
  | true =>
    have hk : env.overlap ([] : StrandId) 0 = overlapTaken.overlap [] 0 := h
    exact ⟨overlapTaken, PremisesWalked.of_walk overlapCase_premises_taken (fun x hx => (parts _ x hx).1) rfl hk,
      orders overlapTaken rfl overlapCase_premises_taken hk⟩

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
  ∀ (T : CellDomain) (env : Env) (m : Machine SourcePt), CellsLawfulIn overlapCaseCode T env m

/-- Each member of the case's site, run alone from where an execution under
any environment started it, is never stuck, makes only accesses its views
cover and checks no copy's name (`ObligationsSound`). -/
def OverlapCaseObligationsSound : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    ObligationsSound overlapCaseCode overlapCaseCode.judges overlapCaseCode.views siteDenotes env m

/-- Every machine at which an execution of the case's code that overlaps
nothing stops, under an environment whose trusted base reports no
exhaustion, has every member returned (`MembersReturned`), unless the host
terminated the execution. It says nothing of an execution the host
terminated (`HostTerminated`) [HOST-2]: the host may terminate it while a
member runs. -/
def OverlapCaseInOrderFinals : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env.inOrder (Machine.start overlapCaseCode) m → ¬ HostTerminated m →
    Final overlapCaseCode env.inOrder m → MembersReturned m

/-- Every machine at which an execution of the case's code stops, under an
environment whose trusted base reports no exhaustion, whatever its orders,
has every taken member completed and every member returned, unless the host
terminated the execution. It says nothing of an execution the host
terminated, as `OverlapCaseInOrderFinals`. -/
def OverlapCaseTakenFinals : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → ¬ HostTerminated m →
    Final overlapCaseCode env m → MembersComplete m ∧ MembersReturned m

/-- Orders that name one host effect and one end cover every machine an
execution of the case's code reaches (`OrdersCover`). -/
def OverlapCaseOrdersCover : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), 1 ≤ env.inputs.hostOrder.length → 1 ≤ env.inputs.firstEnd.length →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → OrdersCover env m

/-- The premises of the member simulation hold at every machine an
execution of the case's code reaches, under any environment whose trusted
base reports no exhaustion (`MemberFacts`). -/
def OverlapCaseMemberFacts : Prop :=
  ∀ (T : CellDomain) (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m →
    MemberFacts overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes T m

/-- The premises of the members hold at every machine of every execution of
the case's code that takes no more sites than one under `env` does, where
`env`'s trusted base reports no exhaustion (`ChoiceFaithful`). -/
def OverlapCaseChoiceFaithful : Prop :=
  ∀ (T : CellDomain) (env : Env), NoExhaustion env →
    ChoiceFaithful (P := SourcePt) overlapCaseCode env overlapCaseCode.judges T

/-- At every machine of every execution of the case's code that takes no more
sites than one under `env` does, what a rearrangement takes of the handles
holds (`HandlesFaithful`): the case's code creates no object. -/
def OverlapCaseHandlesFaithful : Prop :=
  ∀ env : Env, HandlesFaithful (P := SourcePt) overlapCaseCode env

/-- Every machine at which an execution of the case's code stops, under an
environment whose trusted base reports no exhaustion, is past the join of
every taken site and leaves no strand owing a step (`Machine.Settled`), unless
the host terminated the execution, as `OverlapCaseTakenFinals`. -/
def OverlapCaseSettled : Prop :=
  ∀ (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → ¬ HostTerminated m →
    Final overlapCaseCode env m → m.Settled

/-- The premises of the pieces that rearrange an execution hold at every machine
an execution of the case's code reaches whose orders cover it and that the
host did not terminate, under any environment whose trusted base reports no
exhaustion (`TakenFaithful`). The pieces take an execution the host did not
terminate (`HostTerminated`), so this says nothing of one it did. -/
def OverlapCaseTakenFaithful : Prop :=
  ∀ (T : CellDomain) (env : Env) (m : Machine SourcePt), NoExhaustion env →
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → OrdersCover env m → ¬ HostTerminated m →
    TakenFaithful overlapCaseCode env overlapCaseCode.judges T m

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
  intro env m hno hr hnt hf
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  have h := hw.finals hno hr hnt hf
  exact ⟨h.1, h.2.1⟩

theorem overlapCaseInOrderFinals : OverlapCaseInOrderFinals := by
  intro env m hno hr hnt hf
  have hno' : NoExhaustion env.inOrder := hno
  exact (overlapCaseTakenFinals env.inOrder m hno' hr hnt hf).2

theorem overlapCaseOrdersCover : OverlapCaseOrdersCover := by
  intro env m hh he hr
  obtain ⟨_, _, hw⟩ := overlapCase_walked env
  exact ordersCover_of_ordersWithin (hw m (reaches_unordered hr)) (Nat.zero_le _) hh he

theorem overlapCaseMemberFacts : OverlapCaseMemberFacts := by
  intro T env m hno hr
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  have hsites := hw.sites T m
  rw [overlapCaseSitesOf_denotes] at hsites
  exact {
    separation := overlapCaseSeparationSound
    obligations := overlapCaseObligationsSound env m
    permitted := overlapCasePermittedChoice env
    values := siteCode_startArgsAreValues overlapCaseCode
    inexhaustible := hno
    reached := hr
    faithful := overlapCaseStepsFaithful env m hr
    lawful := overlapCaseCellsLawful T env m
    sites := hsites
    resources := hw.resources m
    soloHandles := hw.soloHandles m }

theorem overlapCaseChoiceFaithful : OverlapCaseChoiceFaithful := by
  intro T env hno env' m hw hr
  refine ⟨⟨overlapCaseCode.views, siteDenotes, overlapCaseMemberFacts T env' m (fun s n => ?_) hr⟩,
    (safeRunsUnderEnv _ _ overlapCaseCode env' (overlapCaseSafe env').1 m hr).1⟩
  rw [hw.exhaust]
  exact hno s n

theorem overlapCaseHandlesFaithful : OverlapCaseHandlesFaithful := by
  intro env env' m _ hr
  obtain ⟨_, hw, orders⟩ := overlapCase_walked env'
  have within := orders m (reaches_unordered hr)
  unfold ordersWithin at within
  simp only [Bool.and_eq_true] at within
  exact hw.handleFacts hr (List.isEmpty_iff.mp within.2)

theorem overlapCaseSettled : OverlapCaseSettled := by
  intro env m hno hr hnt hf
  obtain ⟨_, hw, _⟩ := overlapCase_walked env
  have h := hw.finals hno hr hnt hf
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem overlapCaseTakenFaithful : OverlapCaseTakenFaithful := by
  intro T env m hno hr hc hnt
  exact {
    facts := overlapCaseChoiceFaithful T env hno
    handles := overlapCaseHandlesFaithful env
    reached := hr
    covered := hc
    notTerminated := hnt
    raceFree := ((overlapCaseSafe env).1 m (reaches_unordered hr)).2 }

end Kernel
