module

public import Whitefoot.DescribeProof.Returns.AfterReads
public import Whitefoot.DescribeProof.Returns.Body
public import Whitefoot.DescribeProof.Returns.End
public import Whitefoot.DescribeProof.Returns.TransferHandoff

/-! # Comparing every restored store of a returned self transfer -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open CallProof CallWrites

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The remaining access coverage when the row returns but the
machine cannot take that strand's step, even on its own branch. -/
def TransferReturn.FinalCoverage (t : TransferReturn R src env start prior)
    (w : Witness R) (received : start.Formed) (m : Machine SourcePt) : Prop :=
  letI := R.bodyTypes src
  let c := t.calling
  prior = t.n :: t.later →
  stepBy (R.started src start received) env t.n c.s = none →
  ∀ fn body,
    let W := replacing (w.realized src env start received) c.made c.s t.strand c.g t.callers fn body
    W.At c.made →
    ∀ out evs, execRow t.under.reach (Code.rowAt (R.code src) t.k.point t.k.act) t.n.store [] =
      .ok out evs (.ret t.rs) →
    ∀ (i : Nat) (x : Access), (RowEvent.accesses evs)[i]? = some x → x.writes = true → W.Old x.place.root →
      (∀ name, x.place.root ≠ .constant name) → Standing x.place.root t.next.store →
      FirstRowWrite (turn m prior) t.since.length t.later.length evs i x.place →
      ∀ d ∈ writeEntryPlaces t.next.store body t.fresh.act, d.covers x.place = true →
        FinalSelection w src env start received m prior t.since.length t.later.length t.fresh.act fn t.under t.k evs i x →
        StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
          t.first t.fresh.act x.place

/-- The transfer fixes its own arguments. Use them at its replacement's
entry and take the final values from the actual returning frame. -/
theorem TransferReturn.apart_of_observations (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (t : TransferReturn R src env start prior) (resolve : t.Resolves) (final : t.FinalCoverage w received m)
    (observations : ∀ a2, t.Restores a2 → ∀ v, t.calling.args v →
      CoversUnder (R.setting src) t.calling.state t.calling.a1 v →
      let c := t.calling
      let ws := callPlaces (R.setting src) c.state c.info v c.a1.store
      ws ≠ [] → LookupCrossings c.state c.a1 a2 ws ∧ WrittenObservations c.state c.a1 a2 ws) :
    t.WritesApart := by
  letI := R.bodyTypes src
  let c := t.calling
  obtain ⟨fn, body, b, since, out, evs, history, current, P, L, ended⟩ := t.handoff pr free so
  let W := replacing (w.realized src env start received) c.made c.s t.strand c.g t.callers fn body
  have inner := t.returns.before
  have subA := P.within.trans inner
  have subM := ((List.suffix_cons _ _).trans t.segment.starts).trans inner
  have soM := soFar_before so subM
  have soA := soFar_before so subA
  intro a2 restored v hv cov
  have taken := restored.replayed v hv cov
  refine c.apart_replayed pr frames reach covered formed free soM hv cov taken
    (fun ne => (observations a2 restored v hv cov ne).1)
    (fun ne => (observations a2 restored v hv cov ne).2) ?_
  intro _ separate apart lookups
  have given := t.given
  rw [← t.point] at given
  obtain ⟨f, point, handed, gives⟩ := P.passed pr covered free soM
    (rowsPass covered formed typed others rows R w permits src env start received pr free c.made c.earlier soM)
    c.at_ (so.before _ subM) given
  have stores : c.a1.store = t.store := t.given.2.2.2.2.1
  have distinct := P.received.bindings.distinct
  have returned : ∀ (act : ActId) u, c.args u → CoversUnder (R.setting src) c.state c.a1 u →
      ReturnArgs (R.setting src) c.state c.info u (parameters act c.info t.passed) :=
    fun act u hu cu => return_args act distinct (t.given.2.2.2.2.2 u hu cu)
  have params := returned t.fresh.act
  have initial := fun u hu cu => EntryRows.passed_selection pr.static
    (references covered formed ways R w permits src env start received pr free c.made c.earlier soM)
    c.at_.state handed.owed c.at_.traced c.at_.taken gives hu cu (params u hu cu)
  have ok := ClauseReads.continuation_formed (formed R src pr.accepts pr.reads) c.at_.into c.at_.state
  obtain ⟨sig, sigEntry, _⟩ := pr.reads.entry f handed.mem
  have signature : R.SignatureOf src t.fresh.point c.info.callee sig :=
    .inl ⟨f, handed.mem, point, handed.callee.symm, sigEntry⟩
  unfold TransferReturn.Resolves at resolve
  rw [← t.point] at resolve
  have one := resolved_writes pr.laws gives handed.wellFormed ok signature params initial resolve
  obtain ⟨arrives, first⟩ := EntryRows.unready_arrival pr free soA.execution
    (ClauseReads.ready_of_running P.first) (P.unready soA.execution)
  have gives' := gives
  rw [point] at gives'
  have reads := passed_readings rowsPass covered formed typed others rows ways references pr free soA handed
    gives' P.first point distinct P.received arrives first sigEntry
  have listed := replacement_listed pr free so.execution so.inOrder inner P t.segment current handed.mem
    point handed.callee sigEntry handed.given gives handed.wellFormed ok hv cov (params v hv cov) (one v hv cov) reads
  have edits : KeptOutside W.Old
      (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
        t.first t.fresh.act d ∧ ParentsThere t.first.store d) ∧ W.Old d.root ∧ ∀ x, d.root ≠ .constant x)
      t.store t.atEnd.store := by
    rw [ended]
    cases step : stepBy (R.started src start received) env t.n c.s with
    | some next =>
      -- The recorded successor may be another strand's. Extend only
      -- the prefix ending at n, for the physical edit bound alone.
      have ex := Execution.cons_strand step (soFar_before so inner).execution
      have ordered := Realized.noneTaken_of_launchesNone pr.unlaunched (newest_reached ex)
      exact replacement_edits pr free ex ordered (List.suffix_refl _) P t.segment L.run
        (.inl ⟨next, List.suffix_refl _, step⟩) L.ran
    | none =>
      have eq : prior = t.n :: t.later := by
        by_cases lt : t.later.length + 1 < prior.length
        · obtain ⟨x, _, _, recorded⟩ := return_step pr free so.execution t.returns lt
          have impossible := step.symm.trans recorded
          cases impossible
        exact (inner.eq_of_length_le (Nat.le_of_not_lt lt)).symm
      have placed := final eq step fn body current out evs L.ran
      rw [history] at placed
      exact replacement_edits pr free so.execution so.inOrder inner P t.segment L.run
        (.inr ⟨L.stack, placed⟩) L.ran
  rw [← stores, ended] at edits
  rw [ended] at taken
  have kept : ∀ p : Place, W.Old p.root → a2.store.get? p = out.get? p := fun p old =>
    (selected_agreement (ps := []) (changed_at_return taken.outside taken.around) taken.taken
      edits listed old (by simp)).1
  refine replay_typed pr covered free soM frames reach
    (led covered formed ways references R w permits src env start received pr free c.made c.earlier soM)
    t.row.ready c.at_ gives ?_ handed.wellFormed hv cov taken (returned _ v hv cov) (fun x hx => ?_)
    separate apart lookups
  · intro x region written ty rty param refers u passed
    exact tail_part pr.static stores kept
      (P.written pr free (soFar_before so inner).execution L current handed.mem point handed.callee c.at_.into
        written param refers passed)
      fun p hp => P.reference_old pr current rfl handed.mem point handed.callee c.at_.into param refers passed p hp
  · obtain ⟨target, _, only, _⟩ := one v hv cov x hx
    exact ⟨target, only⟩

end Kernel.DescribeProof.Returns
