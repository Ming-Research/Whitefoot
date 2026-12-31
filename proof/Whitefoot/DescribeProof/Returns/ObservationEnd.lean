module

public import Whitefoot.DescribeProof.Returns.ObservationWaiting
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.ClauseReads.Return

/-!
# The auxiliary subtree across an earlier return

Only a call passing references can list any write. For that call use
the physical endpoint at the listed places, with the valuation which
selected them. The region frame fills in the rest of the subtree.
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

/-- Compare the physical machines before using any symbolic return store. -/
theorem support_machine_end {base c : Place} {j : Nat} {b : R.BodyTy}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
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
    exact support_body lands ex direct origin h fixed addr row ours ended
  | joined =>
    exact (none_ (joined_passes_none lands.reads (ready_sourcePhase calls row.ready) into row.row)).elim
  | inPlace _ _ _ _ _ _ _ _ _ _ _ owned =>
    exact (none_ (InPlaceCalls.refs_none formed passed owned)).elim
  | host fn actual waits dest writes next st' result values found _ wrote =>
    have eq := Option.some.inj (found.symm.trans row.running)
    subst st'
    cases waits
    · exact support_immediate lands ex origin h fixed addr row wrote
    · exact support_waiting lands ex direct origin h fixed addr row wrote

theorem support_end {base c : Place} {j : Nat} {b : R.BodyTy}
    (lands : LandsAt w permits src env start received now)
    (ex : Execution (R.started src start received) env (now :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → Direct (R.started src start received) env k)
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
  by_cases none_ : info.refs = []
  · apply Eq.symm
    apply change.value
    rintro y ⟨e, he, _⟩
    rw [InPlaceCalls.writes_none (st := st.applyAll pre) none_] at he
    cases he
  apply earlier_subtree leaves into state given cover change outside
  rw [kept]
  symm
  exact support_machine_end lands ex direct calls origin h fixed addr row ends into formed passed none_

end Kernel.ReferentVersions
