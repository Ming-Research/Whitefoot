module

public import Whitefoot.DescribeProof.CalleeEnds.TransferResult
public import Whitefoot.DescribeProof.Forms.Unmarked

/-!
# The end a call's first activation has in the symbolic code (part L8) [CALL-6]

A call ends with the last of a finite chain of activations, each begun by a
transfer of the one before. That last one has run its own return row
(`logical_last`). Going back over the chain, the end of each activation gives
the one before it an end as well (`transfer_end`), so the first, which the caller
began, has one (`logical_chain`). The chain is read off an execution that has
already returned, so nothing here says that one does.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof ClauseReads ReadyArrivalsProof Returns

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {top next n atEnd : Machine SourcePt} {hist later : List (Machine SourcePt)} {under : Strand SourcePt}
  {h : Frame SourcePt} {rs : List Owned} {fn : SourceFn}

private theorem logical_chain_aux (pr : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (argsApart : EntryArgumentsApart)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (writes : CallWritesApart) (resolve : WrittenPartsResolve) (lengths : LengthsFollowed)
    (apartAfter : TransferWritesApartAfter)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received top hist)
    (within : (next :: n :: later) <:+ (top :: hist))
    (inPlace : InPlaceCallDescribed R src env start n later)
    (mem : fn ∈ (R.source src).fns) (fuel : Nat) :
    ∀ {W : CallWrites.Ongoing (w.realized src env start received).run} {a b : Machine SourcePt}
      {since : List (Machine SourcePt)} {z : Strand SourcePt} {g : Frame SourcePt} {before : Store}
      {args : List (String × Held)} {rt : Root → Option R.BodyTy},
      later.length < since.length + fuel →
      FrameReturns R src hist W.call.strand under n later h rs atEnd →
      stepBy (R.started src start received) env n W.call.strand = some next →
      under.frames = h :: W.below →
      AboveIn W.call.strand W.call.depth a b since (n :: later) →
      Serving w src env start received W a (b :: since) z g before args rt → g.point = entryOf fn →
      ∃ n' later' k', (a :: b :: since) <:+ (n' :: later') ∧ (n' :: later') <:+ (n :: later) ∧
        k'.readAct = W.call.act ∧ (R.reading src n' later' W.call.strand k').entry = a.store ∧
        LogicalEnd R src W.call.act fn.name (R.reading src n' later' W.call.strand k') rs atEnd.store
          (R.history src (contractHistory W.call.act h.act a.trace atEnd.trace)) := by
  induction fuel with
  | zero =>
    intro W a b since z g before args rt len _ _ _ segment
    have size := segment.starts.length_le
    simp only [List.length_cons] at size
    omega
  | succ fuel ih =>
    intro W a b since z g before args rt len ret step level segment S point
    have soN := soFar_before so ret.before
    have ex := soN.execution
    have runs := pr.runsAt free (newest_reached ex)
    have run : RunningFrame (R.started src start received) env n W.call.strand under h := by
      obtain ⟨live, _, found, _, pending, mode, frames⟩ := ret.ready
      obtain rfl := Option.some.inj (ret.running.symm.trans found)
      exact ⟨newest_reached ex, live, ret.running, pending, mode, frames⟩
    obtain ⟨out, evs, ran, endAt⟩ := ret.row
    have ended : atEnd.store = out := by rw [endAt, Machine.afterRow_store]
    have L : LastRow w src env start received W a b since n later under h out evs (.ret rs) :=
      ⟨segment, run, level, ran, rfl⟩
    have unready : ∀ u l, (u :: l) <:+ (b :: since) → ∀ x, Ready u W.call.strand x → x.act ≠ g.act := by
      rw [S.act]
      exact S.unready
    rcases segment.first_transfer ex runs.source S.ready.under with last |
      ⟨m, earlier, v, st, k, lt, pre, atM, made, transfer, atV, post⟩
    · have same := (only_top last ret.running level).1
      obtain ⟨name, inFn, initial⟩ := source_entry pr free covered soN ret.ready segment.starts
        (ready_of_running S.first) (S.act.trans same.symm) unready mem point
      obtain ⟨ordinary, own, ends⟩ := source_end pr free so ret inFn
        (rowsTake covered codeFormed rootsTyped others R w permits src env start received pr free n later soN).toFormsTake
        inPlace
      have final := logical_last covered pr.accepts pr.reads pr.laws pr.sound
        (returned_valid (pr.lands free so.execution) (codeFormed R src pr.accepts pr.reads) so.execution)
        ret ordinary mem name ends
      refine ⟨n, later, h, segment.starts, List.suffix_refl _, own.trans same, initial, ?_⟩
      have viewed : contractHistory W.call.act h.act a.trace atEnd.trace = atEnd.trace := by
        unfold contractHistory
        rw [ite_eq_left same]
      rw [viewed, ← same]
      exact final
    · obtain ⟨a', b', since', old, z', g', store, events, args', rel, P, rest⟩ :=
        replacement_of runs ex atM lt made transfer atV post run
      have subM : (m :: earlier) <:+ hist :=
        (((List.suffix_cons _ _).trans P.starts).trans P.within).trans ret.before
      have soM := soFar_before so subM
      have lands := pr.runsAt free (newest_reached soM.execution)
      have plain := Others.ready_plain lands P.row.ready
      obtain ⟨name, inFn, initial⟩ := source_entry pr free covered soM P.row.ready pre.starts
        (ready_of_running S.first) (S.act.trans P.outgoing.symm) unready mem point
      obtain ⟨inputs, walked, _, _, started⟩ := (so.before _ subM).1 W.call.strand old P.row.ready inFn
      have traced := walked.traced
      obtain ⟨σ, _, state, _⟩ := covered R src pr.accepts pr.reads pr.laws pr.sound _ _ _
        (traced_run traced)
      obtain ⟨f, hf, named, q, before', info, post', x, hx, here, into, leads, leaves, rootless, forwards⟩ :=
        transfer_row pr.accepts pr.reads pr.laws plain state P.row.ran
      obtain rfl : f = fn := Formed.same_of_nodup_map pr.reads.functionKeys f hf fn mem (named.symm.trans name.symm)
      obtain ⟨_, a1, values, given⟩ :=
        (rowsTake covered codeFormed rootsTyped others R w permits src env start received pr free m earlier soM).calls.calls
          (so.before _ subM) W.call.strand old st P.row.ready P.row.found q before' info [] σ inputs into state walked
          store events _ P.row.ran rfl
      obtain ⟨a1, values, unmarked, given⟩ := FormsProof.arguments_unmarked given rfl
      have at_ : ArgumentsAt R src m earlier W.call.strand old q before' info [] σ inputs a1 values :=
        ⟨into, state, walked, given.1, given.2.1, given.2.2.1, given.2.2.2.1, started, unmarked⟩
      obtain ⟨fn', mem', point', _, handed, _, a2, kept⟩ := transfer_kept pr rowsPass covered codeFormed rootsTyped
        others rowsTake ways references frames reach led argsApart entered writes resolve lengths apartAfter free so ret
        within step level P post rest atM S.ready.first at_ given
        (R.history src (contractHistory W.call.act h.act a.trace atEnd.trace))
      have node' := (pr.callees.functions g'.point W.call.fn 0 P.node).source fn' mem'
        (by rw [point']; exact (Formed.entry_point fn').1)
      have node := (pr.callees.functions g.point W.call.fn 0 S.node).source f hf
        (by rw [point]; exact (Formed.entry_point f).1)
      have sameFn : fn' = f :=
        Formed.same_of_nodup_map pr.reads.functionKeys fn' mem' f hf (node'.trans node.symm)
      rw [sameFn] at point' handed
      have exA := (soFar_before so (P.within.trans ret.before)).execution
      have S' := P.serving pr.static exA atM
      have shorter : later.length < since'.length + fuel := by
        have l₁ := pre.starts.length_le
        have l₂ := P.starts.length_le
        simp only [List.length_cons] at l₁ l₂
        omega
      have depth := S.ready.under.depth
      have path := (Realized.run_passesAbove (R := w.realized src env start received)).mpr (rest.path ex)
      rw [← depth] at rest path
      obtain ⟨n', later', k', _, _, own', initial', end_⟩ :=
        ih (W := CallWrites.replacing (w.realized src env start received) a' W.call.strand z' g' W.below W.call.fn W.body)
          shorter ret step level rest S' point'
      have moved : h.act ≠ W.call.act := by
        intro same
        obtain ⟨j, le, _, eq⟩ := S'.ready.current path runs.source
          ((Realized.run_running (R := w.realized src env start received)).mpr run) (by rw [level]; rfl)
        have num : h.act.2 = j := congrArg Prod.snd eq
        have le' : g'.act.2 ≤ j := le
        have up : W.call.act.2 < g'.act.2 := by
          rw [P.act]
          exact lt
        rw [same] at num
        omega
      exact ⟨m, earlier, old, pre.starts, ((List.suffix_cons _ _).trans P.starts).trans P.within,
        (Others.read_ready lands.toLandsAt P.row.ready).trans P.outgoing, initial,
        transfer_end pr free covered others codeFormed soM ex S L ended moved hf point name atM initial P point' at_
          handed kept rootless hx here leads leaves forwards own' initial' end_⟩

/-- The activation whose first row ran at `a` has an end in the symbolic code,
which the return at its depth gives it, whatever transfers came between. -/
theorem logical_chain (pr : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (argsApart : EntryArgumentsApart)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (writes : CallWritesApart) (resolve : WrittenPartsResolve) (lengths : LengthsFollowed)
    (apartAfter : TransferWritesApartAfter)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received top hist)
    (within : (next :: n :: later) <:+ (top :: hist))
    (inPlace : InPlaceCallDescribed R src env start n later)
    (mem : fn ∈ (R.source src).fns)
    {W : CallWrites.Ongoing (w.realized src env start received).run} {a b : Machine SourcePt}
    {since : List (Machine SourcePt)} {z : Strand SourcePt} {g : Frame SourcePt} {before : Store}
    {args : List (String × Held)} {rt : Root → Option R.BodyTy}
    (ret : FrameReturns R src hist W.call.strand under n later h rs atEnd)
    (step : stepBy (R.started src start received) env n W.call.strand = some next)
    (level : under.frames = h :: W.below)
    (segment : AboveIn W.call.strand W.call.depth a b since (n :: later))
    (S : Serving w src env start received W a (b :: since) z g before args rt) (point : g.point = entryOf fn) :
    ∃ n' later' k', (a :: b :: since) <:+ (n' :: later') ∧ (n' :: later') <:+ (n :: later) ∧
      k'.readAct = W.call.act ∧ (R.reading src n' later' W.call.strand k').entry = a.store ∧
      LogicalEnd R src W.call.act fn.name (R.reading src n' later' W.call.strand k') rs atEnd.store
        (R.history src (contractHistory W.call.act h.act a.trace atEnd.trace)) :=
  logical_chain_aux pr rowsPass covered codeFormed rootsTyped others rowsTake ways references frames reach led argsApart
    entered writes resolve lengths apartAfter free so within inPlace mem (later.length + 1) (by omega) ret step level
    segment S point

#print axioms logical_chain

end Kernel.DescribeProof.CalleeEnds
