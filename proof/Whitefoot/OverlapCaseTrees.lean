import Whitefoot.OverlapCasePremises

/-!
# Part L12's statements for every program, applied to the first case of automatic overlap

Each statement of part L12's two proof trees that takes the per-machine
premises, applied to the case's code with its one site (`OverlapCase.lean`):
from the statement itself, an environment whose trusted base reports no
exhaustion and, where the statement takes it, orders that cover the machine,
each theorem gives the statement's conclusion on the case under every
environment. Every other premise is a theorem of `OverlapCasePremises.lean`,
`OverlapCaseProof/`, `OverlapCaseResults.lean` or `SourceRowsProof.lean`, so
a premise these do not meet fails the build: the statements are not void on
the case. Where a statement takes a final machine's members or the three
pieces' premises, the theorem takes an execution the host did not terminate
(`HostTerminated`), as `OverlapCaseInOrderFinals`, `OverlapCaseTakenFinals`
and `OverlapCaseTakenFaithful` do.
-/

namespace Kernel

/-- `PermissionKeepsInOrder` on the case: (a) each final execution that
overlaps nothing and that the host did not terminate is matched by a final
execution of the choice with the same store, end and history; (b) each final
execution of the choice whose orders cover it and that the host did not
terminate is matched by a final execution that overlaps nothing. -/
theorem overlapCase_permissionKeepsInOrder (h : PermissionKeepsInOrder) (T : Place → Owned → Prop)
    (env : Env) (hno : NoExhaustion env) :
    (∀ m : Machine SourcePt, Reaches overlapCaseCode env.inOrder (Machine.start overlapCaseCode) m →
      ¬ HostTerminated m → Final overlapCaseCode env.inOrder m →
      ∃ m', Reaches overlapCaseCode env (Machine.start overlapCaseCode) m' ∧ Final overlapCaseCode env m' ∧
        SameStore m.store m'.store ∧ m'.ended = m.ended ∧
        (history m.trace).map Event.proj = (history m'.trace).map Event.proj) ∧
    (∀ m : Machine SourcePt, Reaches overlapCaseCode env (Machine.start overlapCaseCode) m →
      OrdersCover env m → ¬ HostTerminated m → Final overlapCaseCode env m →
      ∃ env' m', MemberReordering m env env' ∧
        Reaches overlapCaseCode env'.inOrder (Machine.start overlapCaseCode) m' ∧
        Final overlapCaseCode env'.inOrder m' ∧ SameStore m.store m'.store ∧ m'.ended = m.ended ∧
        HostOrderAdmits m (history m'.trace) (history m.trace)) := by
  obtain ⟨ha, hb⟩ := h SiteCode SourcePt SitePlace overlapCaseCode env overlapCaseCode.judges
    overlapCaseCode.views siteDenotes T overlapCaseSeparationSound (overlapCasePermittedChoice env)
    (siteCode_startArgsAreValues overlapCaseCode) (siteCode_cellsAccumulate overlapCaseCode T) hno
  refine ⟨fun m hr hnt hf => ?_, fun m hr hc hnt hf => ?_⟩
  · exact ha m hr (overlapCaseStepsFaithful env.inOrder m hr) (overlapCaseCellsLawful T env.inOrder m) hf
      (overlapCaseInOrderFinals env m hno hr hnt hf)
  · exact hb m hr (overlapCaseStepsFaithful env m hr) (overlapCaseCellsLawful T env m) hc hnt hf
      (overlapCaseTakenFinals env m hno hr hnt hf).1

/-- `SerialMatchesInOrder` on the case: (a) each final execution that
overlaps nothing and that the host did not terminate is matched by a serial
final execution of the choice; (b) each serial execution that rearranges an
execution of the choice whose orders cover it and that the host did not
terminate is matched by an execution that overlaps nothing. -/
theorem overlapCase_serialMatchesInOrder (h : SerialMatchesInOrder) (T : Place → Owned → Prop)
    (env : Env) (hno : NoExhaustion env) :
    (∀ m : Machine SourcePt, Reaches overlapCaseCode env.inOrder (Machine.start overlapCaseCode) m →
      ¬ HostTerminated m → Final overlapCaseCode env.inOrder m →
      ∃ m', SerialReaches overlapCaseCode env (Machine.start overlapCaseCode) m' ∧ Final overlapCaseCode env m' ∧
        SameStore m.store m'.store ∧ m'.ended = m.ended ∧
        (history m.trace).map Event.proj = (history m'.trace).map Event.proj) ∧
    (∀ (m : Machine SourcePt) (env' : Env) (m₁ m₂ : Machine SourcePt),
      Reaches overlapCaseCode env (Machine.start overlapCaseCode) m → OrdersCover env m →
      ¬ HostTerminated m → Rearranged overlapCaseCode env env' m m₁ m₂ →
      ∃ m', Reaches overlapCaseCode env'.inOrder (Machine.start overlapCaseCode) m' ∧ m'.ended = m₁.ended ∧
        (history m₁.trace).map Event.proj = (history m'.trace).map Event.proj ∧
        (NoSerialStep overlapCaseCode env' m m₁ → Final overlapCaseCode env'.inOrder m' ∧
          (∀ o, (∀ st ∈ m₁.strands, o ∉ st.holding) →
            m'.store.root? (.state o) = m₁.store.root? (.state o)) ∧
          (MembersComplete m₁ → SameStore m₁.store m'.store))) := by
  obtain ⟨ha, hb⟩ := h SiteCode SourcePt SitePlace overlapCaseCode env overlapCaseCode.judges
    overlapCaseCode.views siteDenotes T overlapCaseSeparationSound (overlapCasePermittedChoice env)
    (siteCode_startArgsAreValues overlapCaseCode) (siteCode_cellsAccumulate overlapCaseCode T) hno
  refine ⟨fun m hr hnt hf => ?_, fun m env' m₁ m₂ hr hc hnt hre => ?_⟩
  · exact ha m hr (overlapCaseStepsFaithful env.inOrder m hr) (overlapCaseCellsLawful T env.inOrder m) hf
      (overlapCaseInOrderFinals env m hno hr hnt hf)
  · exact hb m env' m₁ m₂ (overlapCaseTakenFaithful T env m hno hr hc hnt) hre

/-- `TakenReordersToSerial` on the case: each execution of the choice whose
orders cover it and that the host did not terminate is rearranged into a
serial execution followed by late steps. -/
theorem overlapCase_takenReordersToSerial (h : TakenReordersToSerial) (T : Place → Owned → Prop)
    (env : Env) (hno : NoExhaustion env) (m : Machine SourcePt)
    (hr : Reaches overlapCaseCode env (Machine.start overlapCaseCode) m) (hc : OrdersCover env m)
    (hnt : ¬ HostTerminated m) :
    ∃ (env' : Env) (m₁ m₂ : Machine SourcePt), Rearranged overlapCaseCode env env' m m₁ m₂ ∧
      (Final overlapCaseCode env m → NoSerialStep overlapCaseCode env' m m₁) :=
  h SiteCode SourcePt SitePlace overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes T m
    (overlapCaseTakenFaithful T env m hno hr hc hnt)

/-- `LateStepsLeave` on the case: the late steps of a rearrangement of an
execution of the choice whose orders cover it and that the host did not
terminate change nothing the three pieces compare. -/
theorem overlapCase_lateStepsLeave (h : LateStepsLeave) (T : Place → Owned → Prop)
    (env : Env) (hno : NoExhaustion env) (m : Machine SourcePt) (env' : Env) (m₁ m₂ : Machine SourcePt)
    (hr : Reaches overlapCaseCode env (Machine.start overlapCaseCode) m) (hc : OrdersCover env m)
    (hnt : ¬ HostTerminated m) (hre : Rearranged overlapCaseCode env env' m m₁ m₂) :
    m₂.ended = m₁.ended ∧
    (∀ o, UntouchedLate m o → m₂.store.root? (.state o) = m₁.store.root? (.state o)) ∧
    (∀ o, (∃ st ∈ m₁.strands, o ∈ st.holding) ↔ (∃ st ∈ m₂.strands, o ∈ st.holding)) ∧
    ∃ late : List Event, (∀ e ∈ late, AfterIncomplete m e.origin) ∧
      Merge (history m₁.trace) late (history m₂.trace) :=
  h SiteCode SourcePt SitePlace overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes T m
    env' m₁ m₂ (overlapCaseTakenFaithful T env m hno hr hc hnt) hre

/-- `TakenMemberStepsDefined` on the case: no member of its site that an
execution under any environment whose trusted base reports no exhaustion
takes is stuck. The statement's typing of cells is free: the case's site
lists none. -/
theorem overlapCase_takenMemberStepsDefined (h : TakenMemberStepsDefined)
    (env : Env) (hno : NoExhaustion env) (m : Machine SourcePt)
    (hr : Reaches overlapCaseCode env (Machine.start overlapCaseCode) m) :
    ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
      ∀ why, stepStrand overlapCaseCode env m y ≠ .stop (.stuck why) :=
  h SiteCode SourcePt SitePlace overlapCaseCode env overlapCaseCode.judges overlapCaseCode.views siteDenotes
    (fun _ _ => True) m (overlapCaseMemberFacts (fun _ _ => True) env m hno hr)

end Kernel
