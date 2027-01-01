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
theorem BodyReturn.apart_of_observations {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (b : BodyReturn R src m prior)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs) (ways : EveryDescribed KeepsWays)
    (references : ReferencesSelect) (resolve : b.Resolves)
    {v : SValuation} (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)} :
    let ws := callPlaces (R.setting src) b.state b.info v b.a1.store
    TakenAfter R src (m :: prior) b.s b.made b.earlier b.g b.store b.events b.control
      ws b.a1 a2 params b.atEnd →
    (ws ≠ [] → LookupCrossings b.state b.a1 a2 ws) →
    (ws ≠ [] → WrittenObservations b.state b.a1 a2 ws) →
    (∀ x ∈ ws, PlaceApart b.state a2 x.1 x.2 true) ∧ lookupsKept b.state b.a1 a2 ws = true := by
  intro ws taken crossing observed
  letI := R.bodyTypes src
  have past := soFar_before so b.row.before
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
  obtain ⟨⟨declared, owed, gives, well, _, _⟩, origin, site, ⟨sig, signature⟩, _, roots, distinct,
      interval, _, _⟩ :=
    row_compared h covered free so passes b.row b.at_ b.given b.ends entries (fun inst => (lib inst).1)
  have values : ∀ u, b.args u → CoversUnder (R.setting src) b.state b.a1 u →
      ReturnArgs (R.setting src) b.state b.info u b.params :=
    fun u hu cu => return_args (b.g.origin, (b.made.counts b.g.origin).acts) distinct (b.given.2.2.2.2.2 u hu cu)
  obtain ⟨_, initial⟩ := selected_at_call h selects b.row b.at_ owed gives hv cov values
  have ok := ClauseReads.continuation_formed (formed R src h.accepts h.reads) b.at_.into b.at_.state
  have one := resolved_writes h.laws gives well ok signature values initial resolve
  obtain ⟨_, _, under, _, running, source⟩ :=
    returned_edits_at h free so b.ready b.arrived b.row b.at_ b.given b.ends
  have eq : under = b.under := Option.some.inj (running.symm.trans b.running)
  subst under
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

#print axioms BodyReturn.apart_of_observations

end Kernel.DescribeProof.Returns
