import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.DescribeProof.StartsPrecede

/-!
# The return of a call that a row makes in place (part L8, #1995)

A row that leaves a call's point without entering a body, joining a started
call or passing control to the host makes the call itself. By `row_in_place` an
accepted program begins no overlap site, and a row that starts a call makes no
other (`StartsPrecede.alone`). So the row evaluated the call's arguments, and
what the call leaves its caller is `InPlaceCalls.kept`'s (`returned`).
-/

namespace Kernel.DescribeProof.InPlaceCalls

section Source

variable {R : Reader} {src : SourceProgram}

/-- A site can read its members' inputs without launching them yet. At a
join's phase, however, the row outside a member is always the source's. -/
theorem source_at_join {c : SiteCode} {p : SourcePt} (caller : p.caller = none) (five : p.phase = 5)
    (act : ActId) : Code.rowAt c p act = sourceRowOf c.base.params c.base.source posInfo p act := by
  have site : c.siteAt p = none := by
    unfold SiteCode.siteAt
    rw [List.find?_eq_none]
    intro z _
    cases z.form with
    | run => simp [caller, five]
    | loop | certified => simp [caller]
  show c.rowAt p act = _
  simp only [SiteCode.rowAt, site, caller]
  unfold SiteCode.plainRow
  split
  · rfl
  · simp [five, runLeavePhase]

/-- What a row says of a call that it makes in place, among the values the
call's arguments have. -/
theorem given_in_place {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)}
    {inputs values : SValuation → Prop} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (noCall : ∀ entry passed dests resume, c ≠ .call entry passed dests resume)
    (noStart : ∀ entry passed dest next walk, c ≠ .start entry passed dest next walk)
    (noHost : ∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next)
    (noEnd : ∀ fn args status dest, c ≠ .endExecution fn args status dest)
    (given : ArgumentsGiven R src m s f st before info a inputs store events c a1 values) :
    ∃ own r targs ws, CalledInPlace R src m s f info.callee targs a1.store own r ∧
      ValidAs m s f.readAct own (st.applyAll before) a1 ∧
      (R.params src).operation info.callee targs ws = .ok r ∧
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
          params.map (·.held) = ws.map Held.owned := by
  obtain ⟨_, _, _, _, _, last⟩ := given
  cases c <;> first
    | exact last
    | exact absurd rfl (noCall _ _ _ _)
    | exact absurd rfl (noStart _ _ _ _ _)
    | exact absurd rfl (noHost _ _ _ _ _ _)
    | exact absurd rfl (noEnd _ _ _ _)

/-- The row by which an activation left a call's point last, where it entered no
body and joined no started call: it is at no join's phase, evaluated the call's
arguments, and started no call. -/
theorem row_in_place {w : Witness R} {permits : HostPermits} {env : Env}
    {entryStart : EntryStart} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    (noJoin : ∀ dest next, c ≠ .joinOne dest next) (call : PassesCall (R.symbolic src) (SPt.of g.point)) :
    (SPt.of g.point).phase ≠ 5 ∧ c.evaluatesArguments = true ∧
      ∀ entry passed dest next walk, c ≠ .start entry passed dest next walk := by
  have ex : Execution (R.started src entryStart received) env (made :: earlier) :=
    execution_suffix _ made earlier so.execution (row.before.trans (List.suffix_cons _ _))
  have reach := newest_reached ex
  have caller := Others.ready_plain h free reach row.ready
  have formed := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨inputs, walked, _⟩ := (so.before _ row.before).1 s g row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.row)
  obtain ⟨st, _, state, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _ inputs h.laws h.sound
    h.accepts.headers formed (traced_run walked.traced)
  have state : R.stateAt src (SPt.of g.point) = some st := state
  have noSite : ∀ ms cells next, c ≠ .overlap ms cells next := by
    rintro ms cells next rfl
    obtain ⟨_, _, found, _, _, _, callers, frames⟩ := id row.ready
    cases found.symm.trans row.running
    exact never_overlaps h free made reach ⟨row.ready, row.running, frames, row.row⟩
  refine ⟨fun five => ?_, ?_, ?_⟩
  · rw [SPt.of_plain caller] at five
    have ran := row.row
    rw [source_at_join caller five] at ran
    unfold sourceRowOf at ran
    obtain ⟨dest, next, is⟩ := sourceRow_joins five ran
    exact noJoin dest next is
  · cases c <;> first
      | rfl
      | exact absurd rfl (noJoin _ _)
      | exact absurd rfl (noSite _ _ _)
  · rintro entry passed dest next walk rfl
    obtain ⟨_, _, before, info, _, _, _, ⟨no, _⟩ | ⟨_, starts⟩⟩ :=
      EntryCalls.row_begins h.accepts h.reads caller state
        (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.row)
    · cases no
    · exact (startedCallsPrecede acceptedCodeFormed R src h.accepts h.reads h.laws).alone _ _ _ starts call

section Return

variable {w : Witness R} {permits : HostPermits} {env : Env}
    {entryStart : EntryStart} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    (noCall : ∀ entry passed dests resume, c ≠ .call entry passed dests resume)
    (noJoin : ∀ dest next, c ≠ .joinOne dest next)
    (noHost : ∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next)
    (noEnd : ∀ fn args status dest, c ≠ .endExecution fn args status dest)
    {start : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1
      args)

include h covered free so row noCall noJoin noHost noEnd at_ given

/-- The remaining acts can start at this return, using the very same
result and history as the caller's store guarantee. -/
theorem returned_with_edge :
    info.refs = [] ∧ ∃ own r targs, CalledInPlace R src made s g info.callee targs a1.store own r ∧
      ValidAs made s g.readAct own (st.applyAll before) a1 ∧
      EdgeFrom R src made earlier s g (callContinuation (R.setting src) (st.applyAll before) info)
        { a1 with history := R.history src (made.afterRow s a1.store own).trace }
        (FromCall (st.applyAll before) info a1 { a1 with history := R.history src (made.afterRow s a1.store own).trace }
          (.owned r) args) ∧
      ∃ a2 params result, a2 = { a1 with history := R.history src (made.afterRow s a1.store own).trace } ∧
        StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params result
          (made.afterRow s a1.store own) ∧
        result.held = .owned r ∧ ResultGiven R src info a1 a2 params result := by
  obtain ⟨five, _, noStart⟩ := row_in_place h covered free so row noJoin ⟨start, before, info, after, at_.into⟩
  obtain ⟨own, r, targs, ws, here, valid, ran, each⟩ := given_in_place noCall noStart noHost noEnd given
  obtain ⟨listed, owed⟩ := continuation_given h.accepts h.reads at_.into five
  obtain ⟨refs, params, result, all⟩ :=
    kept_with_refs h covered so.execution (List.suffix_cons _ _) row noCall noJoin at_ listed owed here ran each
  refine ⟨refs, own, r, targs, here, valid, ?_, _, params, result, rfl, all⟩
  exact .called start before after info st inputs args a1 targs own r at_.into at_.state
    ⟨_, at_.traced, .inl rfl⟩ at_.taken here valid refs

/-- What a call that the row made in place leaves its caller, from any
continuation of the call and wherever its arguments are evaluated
(`InPlaceCalls.kept`). -/
theorem returned :
    ∃ own r targs, CalledInPlace R src made s g info.callee targs a1.store own r ∧
      ValidAs made s g.readAct own (st.applyAll before) a1 ∧
      ∃ a2 params result, a2 = { a1 with history := R.history src (made.afterRow s a1.store own).trace } ∧
        StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params result
          (made.afterRow s a1.store own) ∧
        result.held = .owned r ∧ ResultGiven R src info a1 a2 params result := by
  obtain ⟨_, own, r, targs, here, valid, _, rest⟩ :=
    returned_with_edge h covered free so row noCall noJoin noHost noEnd at_ given
  exact ⟨own, r, targs, here, valid, rest⟩

end Return

end Source

end Kernel.DescribeProof.InPlaceCalls
