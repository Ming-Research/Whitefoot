module

public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.Returns.AfterReads
public import Whitefoot.DescribeProof.Returns.Body
public import Whitefoot.DescribeProof.Returns.Interval
public import Whitefoot.DescribeProof.Returns.SuppliedSteps

/-! # Comparing a caller's reads with writes replayed from a body return -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

/-- Use the edits of the specified ending for this replay. The initial
activation supplies the arguments even if another activation returned.
No completed continuation or agreement on the ending parameters is needed. -/
theorem body_replay_apart {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs) (ways : EveryDescribed KeepsWays)
    (references : ReferencesSelect)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (ready : Ready m s f) (arrived : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (one : ∀ u, args u → CoversUnder (R.setting src) (st.applyAll before) a1 u →
      ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
        ∃ t ps, StateProof.CallWrites.chosenTargets (st.applyAll before) u x = [t] ∧
          rowPlaces (R.setting src) (st.applyAll before) u a1.store x.1 t x.2 = some ps)
    {v : SValuation} (hv : args v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {atEnd : Machine SourcePt} :
    let state := st.applyAll before
    let ws := callPlaces (R.setting src) state info v a1.store
    TakenAfter R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      ws a1 a2 params atEnd →
    (ws ≠ [] → LookupCrossings state a1 a2 ws) →
    (ws ≠ [] → WrittenObservations state a1 a2 ws) →
    (∀ x ∈ ws, PlaceApart state a2 x.1 x.2 true) ∧ lookupsKept state a1 a2 ws = true := by
  intro state ws taken crossing observed
  letI := R.bodyTypes src
  have endsAt : ∃ k rs, CalleeEnds R src prior s g.act earlier k rs atEnd := by
    cases taken.ended with
    | body _ _ _ _ k rs ends _ => exact ⟨k, rs, ends⟩
    | inPlace _ _ _ _ _ _ noCall _ _ _ _ _ => exact (noCall _ _ _ _ rfl).elim
  obtain ⟨k, rs, ends⟩ := endsAt
  obtain ⟨_, _, under, _, running, source⟩ :=
    returned_edits_at h free so ready arrived row at_ given ends
  let b : BodyReturn R src m prior :=
    { s, f, made, earlier, g, strand, store, events, entry, passed, dests, resume, q, before, info,
      after, st, inputs, a1, args, k, under, rs, atEnd, ready, arrived, row, at_, given, ends, running }
  have past := soFar_before so row.before
  refine b.calling.apart_replayed h frames reach covered formed free past hv cov
    taken.toReplayedWrites crossing observed ?_
  intro _ separate physical lookups
  have passes := rowsPassArguments covered formed typed others rows R w permits src env start received
    h free b.made b.earlier past
  have selects := references covered formed ways R w permits src env start received h free b.made b.earlier past
  have entries : EveryDescribed EntryComparedApart :=
    entryArgumentsApart rowsPassArguments covered formed typed others rows ways references
  have reading := h.suppliedTables.writes
  have lib := supplied_kept h covered free so b passes selects entries reading.contexts reading.modes
    reading.rows reading.slots (fun pt => reading.regions pt b.info.callee)
  obtain ⟨⟨declared, _, gives, well, _, _⟩, origin, site, _, _, roots, distinct,
      interval, _, _⟩ :=
    row_compared h covered free so passes b.row b.at_ b.given b.ends entries (fun inst => (lib inst).1)
  have values : ∀ u, b.args u → CoversUnder (R.setting src) b.state b.a1 u →
      ReturnArgs (R.setting src) b.state b.info u b.params :=
    fun u hu cu => return_args (b.g.origin, (b.made.counts b.g.origin).acts) distinct (b.given.2.2.2.2.2 u hu cu)
  have ok := ClauseReads.continuation_formed (formed R src h.accepts h.reads) at_.into at_.state
  obtain ⟨_, _, _, edits, listed⟩ :=
    listed_edits (under := b.under) h rowsPassArguments covered formed typed others rows ways references
      free so b.row b.at_ b.given declared gives origin site interval well ok values one source
      (fun inst => (lib inst).2)
  have paths := led covered formed ways references R w permits src env start received h free b.made b.earlier past
  refine taken_typed (f := b.f) (under := b.under) h covered free so frames reach paths b.row b.at_
    b.given.2.2.2.2.1 gives b.ends (roots b.under b.running) well hv cov taken edits (listed v hv cov)
    (values v hv cov) ?_ separate physical lookups
  intro x hx
  obtain ⟨t, _, only, _⟩ := one v hv cov x hx
  exact ⟨t, only⟩

#print axioms body_replay_apart

end Kernel.DescribeProof.Returns
