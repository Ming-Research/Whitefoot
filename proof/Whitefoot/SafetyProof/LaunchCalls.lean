module

public import Whitefoot.SafetyProof.SelectedLanding
public import Whitefoot.LaunchKeys
public import Whitefoot.CallProof.Walks
public import Whitefoot.LaunchPrefix
public import Whitefoot.QueryAnswers

/-! # Calls at a pending launch [EFF-5, SAFE-2]

The selected sequence fixes both readings. Its last machine may already
have a loop view. The call proof reads only the nodes and the incoming
steps, leaving the site's own judgment to the launch proof. -/

@[expose] public section


namespace Kernel

open CallProof PrefixInduction ReadyArrivalsProof ArrivalValues DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {n : Nat}

theorem Witness.launchValues (w : Witness R)
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ history v, Ledger.OnPrefix (R.started src start received) env ms ss n history ∧
      ∀ i ≤ n, Followed (R.started src start received) env (ms i) (history (ms i)) ∧
        ((w.withValues v).realized src env start received).val (ms i) = values i ∧
        ((w.withValues v).realization src).val (ms i) = values i := by
  obtain ⟨history, v, saved, eq⟩ := Ledger.onPrefixWithValues path.start path.taken values
  exact ⟨history, v, saved, fun i le => ⟨(saved.cut le).followed, eq i le, eq i le⟩⟩

theorem Witness.callsAtLaunch (w : Witness R)
    {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
    {sites : ReaderSites R src w.nodeOf.node atNode heads}
    {history : Machine SourcePt → Ledger}
    (path : Ledger.OnPrefix (R.started src start received) env ms ss n history)
    (ordered : NoneTaken (ms n)) (v : Machine SourcePt → Frame SourcePt → Valuation)
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let r := (w.withValues v).realization src
    let calls := fun j => CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node v ms j false
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node v →
    (∀ j ≤ n, PrefixReads sites env start received (ms j) (prior ms j) v) →
    (∀ j ≤ n, (∀ k < j, calls k) →
      StateAnswersAt c env (R.cells src) (R.answers src) w.nodeOf.node v (ms j) →
      SelectedCallArrival (R.functions src) c r (R.judges src) reading env e (R.cells src)
        (R.answers src) w.nodeOf.node v ms j ss false) →
    ∀ j ≤ n, calls j := by
  letI := R.bodyTypes src
  intro c r calls basis reads provide
  have selected : SelectedPrefix c env ms ss n := ⟨path.start, path.taken⟩
  refine callsOnSelected (runs := false) basis selected ordered ?_
  intro j le before
  have order := LaunchFrame.earlier (selected.run.started le)
    (selected.run.reaches le (Nat.le_refl n)) ordered
  exact provide j le before ((reads j le).answers (PrefixInduction.actual (selected.cut le).run) order)

/-- Only roots of actual row comparisons need correspondence. All
steps, including a prefix used to check a range base, are replayed
from the same selection in the same store. -/
private theorem sameRoot {T : Type} [DecidableEq T] {tc : TypeCells T}
    {v : Valuation} {st : Store} {a b : ActId} {r : SRoot} {ts : List (StepR T)} {x : Sel}
    (same : rootSel st a r = rootSel st b r)
    (stands : (⟨r, ts⟩ : RPlace T).Stands tc v st a x) :
    (⟨r, ts⟩ : RPlace T).Stands tc v st b x := by
  obtain ⟨nd, z, atRoot, steps⟩ := steps_of_stands stands
  exact stands_of_steps nd (same.symm.trans atRoot) steps

def LaunchFrame.RowRoots {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    (c : Started SiteCode) (env : Env) (prog : Prog T K) (r : Realization T SourcePt)
    (m : Machine SourcePt) : Prop :=
  ∀ s st g fn i b, RunningFrame c env m s st g → r.site g.point = some (fn, i) →
    prog.fn? fn = some b → ∀ p q,
    (rowApart b.boundary (r.states fn i) p q = true ∨ rowApart b.boundary (r.states fn i) q p = true) →
    rootSel m.store g.readAct p.root = rootSel m.store g.act p.root ∧
    rootSel m.store g.readAct q.root = rootSel m.store g.act q.root

theorem LaunchFrame.RowRoots.kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {c : Started SiteCode} {prog : Prog T K} {r : Realization T SourcePt} {m : Machine SourcePt}
    (roots : LaunchFrame.RowRoots c env prog r m)
    (own : @KeptRowApartAt T K _ _ _ _ _ _ (PointReading.own SourcePt) c env prog r m) :
    KeptRowApartAt c env prog r m := by
  intro s st g fn i b run site found p q ps qs y ok sep left right hit
  obtain ⟨hp, hq⟩ := roots s st g fn i b run site found p q sep
  obtain ⟨apart, clears⟩ := own s st g fn i b run site found p q ps qs y ok sep left right (sameRoot hq hit)
  exact ⟨fun x hx => apart x (sameRoot hp hx), fun k z hz => clears k z (sameRoot hp hz)⟩

/-- Install targets before constructing the call basis. The owning frame
may precede this launch, so keep every cut's row result. Only the
current machine needs the launch evidence. -/
theorem Witness.pendingAnswers (w : Witness R)
    {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
    {sites : ReaderSites R src w.nodeOf.node atNode heads}
    {history : Machine SourcePt → Ledger}
    (path : Ledger.OnPrefix (R.started src start received) env ms ss n history)
    (places : R.OverlapPlace = SitePlace) (types : R.BodyTy = String)
    (views : HEq (R.views src) (R.started src start received).code.launchView)
    (judges : HEq (R.judges src) (R.started src start received).code.judges)
    (ordered : NoneTaken (ms n)) (v : Machine SourcePt → Frame SourcePt → Valuation)
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let installed := LaunchTarget.install w src start received env history places types
    let joint := installed.withValues v
    let r := joint.realization src
    let calls := fun j => CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node v ms j false
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node v →
    (∀ j ≤ n, PrefixReads sites env start received (ms j) (prior ms j) v) →
    (∀ j ≤ n, (∀ k < j, calls k) →
      StateAnswersAt c env (R.cells src) (R.answers src) w.nodeOf.node v (ms j) →
      SelectedCallArrival (R.functions src) c r (R.judges src) reading env e (R.cells src)
        (R.answers src) w.nodeOf.node v ms j ss false) →
    (∀ j ≤ n, LaunchFrame.RowRoots c env (R.functions src) r (ms j)) →
    @ProvesHoldsAt R.BodyTy (Started SiteCode) SourcePt _ (PointReading.own SourcePt)
      c env (R.cells src) (R.answers src) w.nodeOf.node v (ms n) ∧
    (∀ j ≤ n, KeptRowApartAt c env (R.functions src) r (ms j)) ∧
    ∀ f, LaunchingAt c env (ms n) f →
      FramesHoldReferencesAt (ms n) → LaunchFrame.Owners (ms n) f →
      ((ms n).ended = none → StateLaws (siteStateSetting c.code.base.source) ∧
        LaunchFrame.Reading c env (R.functions src) r ms n f history) →
      LaunchFactsHoldAt (R.judges src) (joint.launchReading src) (ms n) f ∧
      ∀ loop x, r.targets (ms n) f (0, targetName loop x) =
        (siteReading c env history).targets (ms n) f (0, targetName loop x) := by
  letI := R.bodyTypes src
  intro c installed joint r calls basis reads provide roots
  have answers : ∀ j ≤ n, calls j :=
    installed.callsAtLaunch (sites := sites) path ordered v e reading basis reads provide
  have rows := fun j le => (roots j le).kept (answers j le).keptRows
  refine ⟨(answers n (Nat.le_refl _)).proves, rows, ?_⟩
  intro f launch frames owners active
  have facts := LaunchTarget.prefixFacts (prog := R.functions src) (r := r)
    path ordered launch frames owners fun live =>
      ⟨(active live).1, (active live).2, fun j le _ => rows j le⟩
  exact ⟨LaunchTarget.witnessFacts (w.withValues v) src start received env history
      places types views judges facts,
    fun loop x => LaunchTarget.witnessHeader w src start received env history (ms n) f loop x⟩

#print axioms Witness.pendingAnswers

#print axioms Witness.launchValues
#print axioms Witness.callsAtLaunch

end Kernel
