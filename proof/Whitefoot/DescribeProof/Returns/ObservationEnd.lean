module

public import Whitefoot.DescribeProof.Returns.ObservationWaiting
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.ClauseReads.Return

/-!
# The auxiliary subtree across an earlier return

Only a call passing references can list any write. For that call use
the physical endpoint at the listed places, with the valuation which
selected them. The region frame fills in the rest of the subtree.
Under a named constant no window is needed: the row may list a write
there that selects nothing, and no step changes the constant.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites DescribeProof ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {now made first atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {W : Ongoing (w.realized src env start received).run}
  {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt}

/-- What holds at the call's physical endpoint holds after its return. -/
private theorem across_call {from_ : Machine SourcePt} {p q : SPt} {a z : ArrivalAt (R.setting src)}
    {args : SValuation → Prop} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {v : SValuation} {y : Place}
    (leaves : R.CallLeaves src from_ atEnd p q a args z)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (given : args v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (change : StateProof.CallWrites.Changed (StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store)
      a.store z.store)
    (outside : ∀ x, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store x →
      x.covers y = true → y.covers x = true)
    (kept : ownedAt a.store y = ownedAt made.store y)
    (ended : info.refs ≠ [] → ownedAt atEnd.store y = ownedAt made.store y) :
    ownedAt a.store y = ownedAt z.store y := by
  by_cases none_ : info.refs = []
  · apply Eq.symm
    apply change.value
    rintro x ⟨e, he, _⟩
    rw [InPlaceCalls.writes_none (st := st.applyAll pre) none_] at he
    cases he
  exact earlier_subtree leaves into state given cover change outside (kept.trans (ended none_).symm)

theorem support_constant {s : StrandId} {act : ActId} {y : Place} {x : String} (constant : y.root = .constant x)
    (ex : Execution (R.started src start received) env (now :: prior))
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: prior) s made earlier f store events params atEnd ctl)
    {q : SPt} {a z : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {v : SValuation}
    (leaves : R.CallLeaves src (ctl.goesOnFrom made atEnd) atEnd (SPt.of f.point) q a args z)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (state : R.stateAt src (SPt.of f.point) = some st) (given : args v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (change : StateProof.CallWrites.Changed (StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store)
      a.store z.store)
    (outside : ∀ u, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store u →
      u.covers y = true → y.covers u = true)
    (kept : ownedAt a.store y = ownedAt made.store y) : ownedAt a.store y = ownedAt z.store y := by
  refine across_call leaves into state given cover change outside kept fun refs => ?_
  have reached : ∀ (n : Machine SourcePt) (later : List (Machine SourcePt)), (n :: later) <:+ prior →
      ConstantsKept.ConstsSame made.store n.store := by
    intro n later sub c
    have at_ := (reaches_keeps_constants
      (newest_reached (execution_suffix _ n later ex (sub.trans (List.suffix_cons _ _))))).1 c
    have call := (reaches_keeps_constants
      (newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _))))).1 c
    exact at_.trans call.symm
  have returned : ∀ {k under n later g rs}, FrameReturns R src prior k under n later g rs atEnd →
      ConstantsKept.ConstsSame made.store atEnd.store := by
    intro k under n later g rs ret
    obtain ⟨last, evs, ran, eq⟩ := ret.row
    rw [eq, Machine.afterRow_store]
    exact (reached n later ret.before).trans (ConstantsKept.execRow_consts _ _ ran)
  have same : ConstantsKept.ConstsSame made.store atEnd.store := by
    cases ends with
    | body entry actual dests resume g rs ended _ =>
      obtain ⟨_, _, _, _, _, ret, _⟩ := ended.returns
      exact returned ret
    | joined dest next t under n later g rs _ ret _ _ _ => exact returned ret
    | inPlace _ _ _ _ _ _ _ _ _ _ _ owned =>
      exact (refs (InPlaceCalls.refs_none formed passed owned)).elim
    | host fn actual waits dest writes next st' result values found _ wrote =>
      have eq := Option.some.inj (found.symm.trans row.running)
      subst st'
      cases waits
      · exact immediate_constants row wrote
      · simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
        obtain ⟨before, later, _, _, sub, _⟩ := wrote
        exact reached atEnd _ sub
  have value : atEnd.store.get? y = made.store.get? y := RowOperands.get_congr (by rw [constant]; exact same x)
  unfold ownedAt
  rw [value]

/-- Compare the physical machines before using any symbolic return store. -/
theorem support_machine_end {base c : Place} {j : Nat} {b : R.BodyTy}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (calls : made.CallsOrLaunch (R.code src))
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).run.rootTy W.below first.store) c = some b)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: prior) W.call.strand made earlier f store events params atEnd ctl)
    {q : SPt}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {v : SValuation}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (none_ : info.refs ≠ []) :
    ownedAt atEnd.store (c.below [j]) = ownedAt made.store (c.below [j]) := by
  cases ends with
  | body entry actual dests resume g rs ended _ =>
    have ours := (Others.read_ready (lands.earlier ex row.before).toLandsAt row.ready).symm.trans row.own
    exact support_body lands ex origin h fixed addr row ours ended
  | joined =>
    exact (none_ (joined_passes_none lands.reads (ready_sourcePhase calls row.ready) into row.row)).elim
  | inPlace _ _ _ _ _ _ _ _ _ _ _ owned =>
    exact (none_ (InPlaceCalls.refs_none formed passed owned)).elim
  | host fn actual waits dest writes next st' result values found _ wrote =>
    have eq := Option.some.inj (found.symm.trans row.running)
    subst st'
    cases waits
    · exact support_immediate lands ex origin h fixed addr row wrote
    · exact support_waiting lands ex origin h fixed addr row wrote

theorem support_end {base c : Place} {j : Nat} {b : R.BodyTy}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (calls : made.CallsOrLaunch (R.code src))
    (origin : ObservationOrigin W first made base) (h : SupportWindow W c j b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (addr : RowEdit.addressTy (R.cells src) first.store
      ((w.realized src env start received).run.rootTy W.below first.store) c = some b)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior W.call.strand W.call.act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: prior) W.call.strand made earlier f store events params atEnd ctl)
    {q : SPt} {a z : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {v : SValuation}
    (leaves : R.CallLeaves src (ctl.goesOnFrom made atEnd) atEnd (SPt.of f.point) q a args z)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (state : R.stateAt src (SPt.of f.point) = some st) (given : args v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (change : StateProof.CallWrites.Changed (StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store)
      a.store z.store)
    (outside : ∀ y, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store y →
      y.covers (c.below [j]) = true → (c.below [j]).covers y = true)
    (kept : ownedAt a.store (c.below [j]) = ownedAt made.store (c.below [j])) :
    ownedAt a.store (c.below [j]) = ownedAt z.store (c.below [j]) := by
  refine across_call leaves into state given cover change outside kept fun none_ => ?_
  exact support_machine_end lands ex calls origin h fixed addr row ends into formed passed none_

end Kernel.ReferentVersions
