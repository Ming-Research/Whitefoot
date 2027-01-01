module

public import Whitefoot.DescribeProof.ReferentVersions.SpotsCuts
public import Whitefoot.DescribeProof.ReturnApart

/-! # The reference used to put back an update result -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart DescribeProof.HeldReferences

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {q : SPt} {before rest : List (Act (R.setting src))} {ref ver : String} {path : SPath} {kind : WriteKind}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
  {result : RootEntry (R.setting src).toRelSetting}

private theorem writes_of_attribution {σ : StateSetting} {T : State σ} {a : ArrivalAt σ}
    {r : String} {p : Place} (attributed : attributedWrite T a r p true = true)
    (d : FormalReads) (formal : T.formal? r = some d) : d.writes ≠ [] := by
  intro empty
  unfold attributedWrite at attributed
  rw [formal] at attributed
  cases cap : a.capture d <;> cases ty : (T.rootVer r).bind T.tyOf <;> simp [cap, ty, empty] at attributed

/-- Both delivery modes give the caller a return and a typed result.
Only the first act's destination is needed here. -/
theorem result_storage (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      ActiveCallTables R src (n :: earlier)) (plain : R.NoEntrySelections src)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g q before info (.through ref path kind ver :: rest) st inputs a1 args)
    (argued : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd view)
    (contract : ClauseReads.ContractAt R src (m :: prior) s made earlier g atEnd c view)
    (body : ∀ entry passed dests resume, c = .call entry passed dests resume →
      R.BodyStore src prior s earlier g c store atEnd a2)
    (given : ResultGiven R src info a1 { a2 with history := view } params result)
    {u : SValuation} (from_ : FromCall (st.applyAll before) info a1 a2 result.held args u)
    (cover : CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 u) :
    let T := callContinuation (R.setting src) (st.applyAll before) info
    referenceValid T a2 u ref = true → TemporaryResolves (R.setting src) T u a2 ref →
    ∀ t dest, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected u (evalAll (R.setting src) u T)) = [t] →
      throughPlace (R.setting src) T u a2.store ref t path = some dest → TargetStorage T a2 u ref t.root := by
  intro T valid resolves t dest only selected
  have attr := write_back_apart apart reads ready arrives row at_ argued kept contract given rfl from_ cover
  have authority := writes_of_attribution (attr t dest only selected).1
  obtain ⟨trace, leaves, back⟩ := return_arguments reads row at_ (fun _ => argued) kept contract given
  have ended := call_ended row at_ (fun _ => argued) kept body leaves
  have keep := ways R w permits src env start received h free m prior so
  have know := runsKnown covered formed h.static
  have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
  have sources := arguments_held h covered formed free so.execution
  have validity := returning_validity h covered formed free so.execution
  have returns := WithNumbers.return_points h covered formed free so.execution (.of_ways keep) sources plain types validity
  have run := WithNumbers.run_points h free
    so.execution
    know (waits m prior so) plain types returns s f.readAct
  obtain ⟨⟨A, alive⟩, typed⟩ := WithNumbers.continuation_points know h.accepts plain types (.of_ways keep)
    sources validity (returning_empty_tags h covered formed free so.execution) trace ended at_.into at_.state
    at_.taken back given.typed (fun U state v hv cv => (traced_keeps run trace (List.suffix_refl _) U state v hv cv).2)
    u from_ cover
  have posted := post_listed at_.into at_.state
  have ok := transfers_formed R src h.accepts h.reads _ _ _ posted
  rw [State.actsFormed, Bool.and_eq_true] at ok
  have write := ok.1
  simp only [Act.formedIn, Bool.and_eq_true] at write
  have wf : T.WellFormed = true := (transfer_entry know h.accepts (pre := [])
    (post := .through ref path kind ver :: rest) posted).1
  intro value ty content type
  obtain ⟨tr, trTy, refers⟩ := Option.bind_eq_some_iff.mp type
  refine ⟨used_there h.laws wf cover alive (typed trivial) valid resolves write.2 content trTy refers,
    through_paths h.laws wf cover alive ok.1 valid resolves only content type authority, ?_⟩
  intro d cap base formal captured baseTy
  have origin : Origin R src m prior s f.readAct (SPt.of g.point) st (R.reading src made earlier s g) inputs :=
    .inl ⟨at_.state, _, trace, .inl rfl⟩
  obtain ⟨fn, hg, name, _⟩ := origin_row h covered free so origin
  obtain ⟨source, fnRow, begins⟩ := traced_start h covered free so trace (List.suffix_refl _) hg name
  have initial := begins st at_.state
  obtain ⟨listed, good, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  obtain ⟨v, hv, cv, _⟩ := from_.1
  have first : (SPt.of g.point, some st, before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact listed
  have old := initial.acts h.laws good (known_along h hg first name).2 at_.taken ⟨v, hv⟩
  have next := old.called h.laws call kept.same.1 kept.same.2.1
  have filled := filled_at_source covered formed ways h free waits plain
  have spots := called_spots h covered free so fnRow hg name (List.suffix_refl _) filled trace ended
    at_.into at_.state initial at_.taken hv cv (back v hv cv).1
    (traced_spots h covered free so filled keep fnRow hg trace (List.suffix_refl _) name)
  exact spots.written (pre := []) (post := .through ref path kind ver :: rest) h fnRow hg name posted next cover write.1.2 formal (authority d formal) captured baseTy

end Kernel.ReferentVersions
