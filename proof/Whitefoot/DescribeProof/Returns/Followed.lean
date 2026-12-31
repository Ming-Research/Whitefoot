module

public import Whitefoot.DescribeProof.Returns.ArgumentPlaces
public import Whitefoot.DescribeProof.Returns.ArgumentPaths
public import Whitefoot.DescribeProof.HeldReferences.Proved

/-! # Layout and number comparisons from the argument paths

The places of the read and written references are taken from the same
argument evaluation. The lookup at each offset gives both the path
comparison for selected lengths and the bound for a shortened window.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open HeldReferences StateProof

open Kernel.WaysKept in
/-- A number at the projection itself has no nonempty walk. Its
element source either aliases the scalar or takes len of the range. -/
theorem number_walk {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {q : Place} {ks : List Place} {ty : σ.Ty}
    (laws : StateLaws σ) (mark : t.entriesLength = true) (nil : t.path = [])
    (hit : targetAt σ st v s t (.ref q ks) ty = true) :
    WalkPlaced st v s A t (.ref q ks) := by
  rintro base el path r ⟨_, _, _, source, start⟩ ne _
  cases source with
  | root =>
    rw [nil] at start
    cases start
    exact (ne rfl).elim
  | element x below u parent cap typed value =>
    obtain ⟨p, k, b, hp, hr, hv, ht, _⟩ := sourceAt_of_targetAt (v' := v)
      (memo := evalAll σ v st) (tyOf := st.tyOf) hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
    cases hb : parentIn (evalAll σ v st) (st.projectionOf t.root) p with
    | none => simp [targetAt, hp, hr, hv, ht, hb] at hit
    | some par =>
      simp only [targetAt, hp, hr, hv, ht, hb, cap, typed, value, mark, Capture.isSaved,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, Id.run, pure, Bool.and_eq_true] at hit
      obtain ⟨w, hw, _⟩ := (Option.any_eq_true _ _).mp hit.1.1
      rcases (number_shape laws hw).2 with ⟨rfl, _⟩ | ⟨rfl, es, _, eq, _⟩
      · cases start
        exact (ne rfl).elim
      · cases Option.some.inj eq
        cases start

theorem paths_of_tracking {σ : StateSetting} {st : State σ} {v : SValuation}
    {a : ArrivalAt σ} {info : CallInfo σ} {A : Place → σ.Ty → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (call : info.formedIn st = true)
    (aligned : Aligned σ a.store A)
    (tracked : ∀ name r, (name, r) ∈ info.refs → TracksEither st v a.store A (st.canon r))
    (attr : ∀ w ∈ callPlaces σ st info v a.store, attributedWrite st a w.1 w.2 = true) :
    ArgumentPaths st info v a := by
  refine ⟨A, aligned, fun _ _ _ refers _ writes => written_aligned wf call tracked attr refers writes, ?_⟩
  intro name r refs h tr ty content typed referent t only target
  have listed := mem_of_lookup _ refs
  have known := (passed_known call).2 name r listed
  have canon : st.canon (st.canon r) = st.canon r := Growing.canon_of_has wf (has_of_tyOf typed)
  rcases tracked name r listed with ⟨ordinary, _⟩ | ⟨q, ks, value, number⟩
  · obtain ⟨tg, one, chosen⟩ := tracked_name canon ordinary content typed referent known
    obtain rfl := (List.cons.inj (only.symm.trans one)).1
    intro base el path r origin ne anchor
    exact Kernel.WaysKept.walkPlaced_of_settled chosen origin ne anchor
  have known' : st.placesKnown (st.canon r) = true := by
    unfold State.placesKnown
    rw [known_canon _ _ canon]
    exact known
  obtain ⟨⟨tg, one, mark, _, _⟩, roots⟩ := number _ _ typed referent known'
  have nil := (roots tg (by rw [one]; exact List.mem_cons_self)).1.1
  rw [targetsOf_canon _ canon] at one
  obtain rfl := (List.cons.inj (only.symm.trans one)).1
  rw [Option.some.inj (content.symm.trans value)] at target ⊢
  intro base el path r origin ne anchor
  exact number_walk laws mark nil target origin ne anchor

theorem lengths_of_arguments {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (paths : ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v → ArgumentPaths b.state b.info v b.a1) :
    b.Lengths := by
  intro D a2 restored v hv cov e he read _ ty referent present r refs _ t only target
  obtain ⟨A, aligned, written, placed⟩ := paths v hv cov
  have know := FormalsApart.runsKnown covered formed h.static
  have call := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  have args := entry_arguments h free so hv cov
  obtain ⟨heads, _, _⟩ := restored_heads h covered free so passes restored hv cov he read
  have listed := mem_of_lookup _ refs
  have settled : Kernel.WaysKept.WalkPlaced b.state v b.a1.store A t e.held := by
    rcases (args.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨r', _, other, content, typed, _⟩
    · exact absurd (List.mem_map.mpr ⟨_, listed, rfl⟩)
        (CallReads.nodup_apart (CallReads.formed_of call).keys e.name
          (List.mem_map.mpr ⟨_, mem_of_lookup _ val, rfl⟩))
    have eq := Option.some.inj (refs.symm.trans other)
    subst r'
    intro base el path r' origin ne anchor
    exact placed e.name r refs _ _ _ content typed referent t only target origin ne anchor
  constructor
  · intro _
    refine restored_target h covered free so passes restored hv cov he read heads present ?_ target
    intro p a c el tp path suffix origin here there along walk
    exact (walk_slots h know covered free so restored hv cov he read heads present aligned written settled target
      origin here there along walk).1
  · intro p a c el tp path suffix origin here there along walk i _ u storage x y z n leads left right element slot pre
    obtain ⟨slots, support⟩ := walk_slots h know covered free so restored hv cov he read heads present aligned written
      settled target origin here there along walk
    have after := slots u storage x y z n leads left right element slot pre
    exact ⟨support u storage x y z n leads left right element slot pre,
      length_of_slot h.laws element slot after _ _ _⟩

open HeldReferences.WithNumbers

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}

/-- At a wait before a transfer, use selection at the new reading.
The address and keys determine the original map even for an empty view. -/
theorem tables_at_reading (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (selects : EveryDescribed SelectsReferences)
    {s : StrandId} {act : ActId} {p : SPt} {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ReadingAt R src s act (m :: prior) p a b inputs)
    {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (listed : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some S) {u : SValuation} (hu : inputs u)
    (cover : CoversUnder (R.setting src) S b u)
    {r ver : String} {q : Place} (mem : (r, ver) ∈ S.roots) (place : a.place r = some q)
    (still : (R.setting src).refValid b.history q.root = true) :
    NumberTables S u a.store b.store ver := by
  obtain ⟨n, later, f, own, eq, point, suffix, trace⟩ := read
  have before : DescribedSoFar (R := R) src env start received n later := by
    rcases List.suffix_cons_iff.mp suffix with same | sub
    · cases same
      exact so
    · exact soFar_before so sub
  have standing : R.Standing src n later s act p b inputs :=
    ⟨a, trace, .inr ⟨f, own, point, eq, took, settled, valid⟩⟩
  intro t ty typed refers known addr keys content sel tg one _ word held _ _ _
  obtain ⟨tg', only, mark, other, _⟩ := sel
  obtain rfl := List.singleton_inj.mp (one.symm.trans only)
  obtain ⟨⟨tg', unique, hit⟩, _⟩ := (selects R w permits src env start received h free n later before
    s act p b inputs standing S acts [] acts listed state rfl b inputs (.nil _ _ _) u hu cover).2.1
    r ver q _ t ty mem (settled.2.1 ▸ place) still content typed refers known
  obtain rfl : tg = tg' := List.singleton_inj.mp (one.symm.trans unique)
  obtain ⟨_, z, hz, _, table⟩ := length_word h.laws mark other hit
  obtain rfl := Kernel.WaysKept.MapPaths.held_inj (held.trans hz.symm)
  obtain ⟨map, there, ok⟩ := (Option.any_eq_true _ _).mp table
  rw [Kernel.WaysKept.owned_below, there, Option.bind_some]
  exact Kernel.WaysKept.MapPaths.inMap_iff.mp ok

private def Outgoing (R : Reader) (src : SourceProgram) (p : SPt) : Prop :=
  ∃ acts, (p, R.stateAt src p, acts) ∈ (R.symbolic src).transfers (R.derives src)

private theorem outgoing_before {p q : SPt} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a inputs q b out)
    (next : Outgoing R src q) : Outgoing R src p := by
  have go : ∀ acts, Formed.TransfersInto (R.symbolic src) p acts q → Outgoing R src p := by
    intro acts into
    rcases Formed.enters_transfer (R.derives src) into with ⟨rfl, _⟩ | listed
    · exact next
    · exact ⟨_, listed⟩
  cases step with
  | step _ _ _ _ _ _ _ _ into => exact go _ (.step into)
  | join _ j fork xs i _ _ _ _ _ _ _ into input => exact go _ (.join j fork xs i into input)
  | headerEnter _ _ _ info _ _ _ _ _ into => exact go _ (.headerEnter info into)
  | headerNext _ _ e _ es info _ _ _ _ _ _ into next => exact go _ (.headerNext e es info into next)
  | invariant _ _ _ inv site _ _ _ _ _ into => exact go _ (.invariant inv site into)

/-- A transfer exists where argument evaluation begins. Carry that
condition backwards so waits need selection only at such points. -/
theorem before_arguments (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (entries : R.NoEntrySelections src)
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (trace : R.Traced src s act (m :: prior) p a inputs)
    {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (listed : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some S) :
    ∀ u, inputs u → CoversUnder (R.setting src) S a u → ∃ A, AliveNumbers S u a A := by
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : False → WithNumbers.TypesStep R src := fun no => no.elim
  have returns := WithNumbers.return_points h covered formed free so.execution (.of_ways keeps)
    (arguments_held h covered formed free so.execution) entries types (returning_validity h covered formed free so.execution)
  have noTail := EntryRows.noTransfer_before (h.lands free so.execution) covered so
  have run : RunKeeps R src s act (m :: prior) (fun p S v a =>
      EntryRecords.OutsideRefs a.entry act ∧ (Outgoing R src p → NumberPoint False S v a)) := by
    constructor
    · intro p sig a into arrival begins S state v hv cv
      exact ⟨(begins_outside h free noTail so.execution begins).2,
        fun _ => entry_points h free noTail so.execution know into arrival begins S state v hv cv⟩
    · intro p q a b before after trace step _ ih S state v hv cv
      obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
      have outside := (ih T at_ u hu cu).1
      have same := (step_entry step ⟨v, hv⟩).2
      exact ⟨by rw [same]; exact outside, fun next =>
        step_points know h.accepts entries types step (FormalsApart.traced_apart know trace outside)
          (fun st hs x hx cx => (ih st hs x hx cx).2 (outgoing_before step next)) S state v hv cv⟩
    · intro p q a b a1 a2 before args after trace back ended ih S state v hv cv
      obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
      have same := (return_entry back ⟨v, hv⟩).2
      have prev : Outgoing R src p := by
        cases back with
        | mk _ _ pre _ _ _ _ _ _ _ _ _ _ _ _ into hs =>
          exact ⟨pre, by unfold Reader.stateAt; rw [hs]; exact (call_transfer h.accepts h.reads into hs).1⟩
      exact ⟨by rw [same]; exact (ih T at_ u hu cu).1, fun _ =>
        returns s act p q a b a1 a2 before args after trace back ended
          (fun st hs x hx cx => (ih st hs x hx cx).2 prev) S state v hv cv⟩
    · intro p a b inputs trace settled valid took read ih S state v hv cv
      obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a inputs (traced_run trace)
      refine ⟨by rw [settled.1]; exact (ih T at_ u hu cu).1, fun next => ?_⟩
      refine numberPoint_wait know trace settled valid took read ?_
        (fun st hs x hx cx => (ih st hs x hx cx).2 next) S state v hv cv
      intro st hs x hx _ cx _ _ r ver q mem place still
      obtain ⟨acts, listed⟩ := next
      rw [hs] at listed
      exact tables_at_reading h free so (references covered formed ways) settled valid took read listed hs hx cx
        mem place still
  intro u hu cu
  exact ((traced_keeps run trace (List.suffix_refl _) S state u hu cu).2 ⟨acts, by rw [state]; exact listed⟩).1

theorem lengths_of_transfers (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (entries : R.NoEntrySelections src)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier) : b.Lengths := by
  refine lengths_of_arguments h covered formed free so b passes ?_
  intro v hv cov
  have know := FormalsApart.runsKnown covered formed h.static
  have listed := (call_transfer h.accepts h.reads b.at_.into b.at_.state).1
  have init := before_arguments h covered formed free (soFar_before so b.row.before) ways references entries
    b.at_.traced listed b.at_.state
  have wf := know.states _ _ b.at_.state
  obtain ⟨A, al, tracked⟩ := number_transfer_tracked know h.accepts entries (pre := b.before) (post := [])
    (by rw [List.append_nil]; exact listed) wf b.at_.taken (fun _ act _ _ => number_act h.laws act) init hv cov
  have before := CallWriteApart.attributed_before frames reach covered formed R w permits src env start received
    h free m prior so b.s b.f b.ready b.arrived b.made b.earlier b.g b.strand b.store b.events b.control
    b.row b.q b.before b.info b.after b.st b.inputs b.a1 b.args b.at_ v hv cov
  obtain ⟨_, _, well, _⟩ := call_continues know h.accepts b.at_.into b.at_.state
  refine paths_of_tracking h.laws well (call_transfer h.accepts h.reads b.at_.into b.at_.state).2.2 al.aligned
    ?_ (fun w hw => (before w hw).1)
  intro name r mem
  obtain ⟨u, _, _, content, typed, _, source⟩ := argument_source h covered formed free so passes hv cov mem
  have canon : b.state.canon (b.state.canon r) = b.state.canon r :=
    Growing.canon_of_has (call_continues know h.accepts b.at_.into b.at_.state).2.2.1 (has_of_tyOf typed)
  have get : TracksEither b.state v b.a1.store A (b.state.canon (b.state.canon r)) := by
    apply tracked
    rcases source with held | made | ⟨before, act, since, eq, gives, old, new, operands, spare⟩
    · exact .inl held
    · exact .inr (.inl made)
    refine .inr (.inr ⟨u, ?_, by exact (congrArg (contentIn (evalAll _ v b.state)) canon).trans content⟩)
    unfold BodyReturn.state at *
    rw [eq] at listed old new ⊢
    obtain ⟨_, ok, _⟩ := number_transfer know h.accepts entries listed
    exact saved_argument h.laws (before := before) (since := since) (act := act) wf ok gives old new operands
      (fun r ver x hx place => spare r ver x hx (by rw [← cov.2.1]; exact place))
  rwa [canon] at get

/-- Only the argument paths for code forming entries remain external.
The comparison through return is the same for every transfer. -/
theorem lengthsFollowed (paths : EntrySelectionPaths) : LengthsFollowed := by
  intro frames reach _ rowsPass _ _ _ covered formed typed others rows ways references
    R w permits src env start received h free m prior so b
  have earlier := soFar_before so b.row.before
  have passes := rowsPass covered formed typed others rows R w permits src env start received h free _ _ earlier
  by_cases entries : R.NoEntrySelections src
  · exact lengths_of_transfers h frames reach covered formed free so ways references entries b passes
  refine lengths_of_arguments h covered formed free so b passes ?_
  intro v hv cov
  have before := CallWriteApart.attributed_before frames reach covered formed R w permits src env start received
    h free m prior so b.s b.f b.ready b.arrived b.made b.earlier b.g b.strand b.store b.events b.control
    b.row b.q b.before b.info b.after b.st b.inputs b.a1 b.args b.at_ v hv cov
  refine paths covered formed typed others rows ways references R w permits src env start received h free _ _ earlier
    ?_ (so.before _ b.row.before) passes b.s b.g b.strand b.row.ready b.row.running
    _ _ _ _ _ _ _ _ b.at_ _ _ _ _ _ _ b.row.row b.given v hv cov (fun w hw => (before w hw).1)
  apply Classical.byContradiction
  intro none_
  exact entries fun p S acts mem act ha => Bool.eq_false_iff.mpr fun yes => none_ ⟨p, S, acts, mem, act, ha, yes⟩

#print axioms lengthsFollowed

end Kernel.DescribeProof.Returns
