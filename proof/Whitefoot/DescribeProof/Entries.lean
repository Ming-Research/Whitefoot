module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.DescribeProof.Compose
public import Whitefoot.DescribeProof.Forms.Unmarked
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.ClauseReads.ReturnedValid
public import Whitefoot.DescribeProof.Returns.Statements

/-!
# The parts give what entries and returns are (part L8)

`entriesAndReturns` proves `EntriesAndReturns` from the four parts
`EntryReturnStatements.lean` states, `CallWritesApart`, which three of them
take, `WaysKept`, `ReferencesSelect`, `RowsPassArguments`,
`EntryArgumentsApart`, `SuppliedReturnsReadThere`, `ClosedStatesHold`,
`StartedCallsPrecede`, and the open statements `ReturnsKeepStore` takes
(`Returns/Statements.lean`). It uses `returnedReferencesValid`
for the references a return reads through.
`entriesAndReturns_of_passed` (`EntryArguments.lean`) gives it the proofs of
`EntriesDescribed` and `EntryArgumentsApart`, which import this file. The
first arrival of an activation reads the machine it arrives in
(`first_reading`). An activation that arrives again after a point that makes a
call left that point by a row (`left_from`, `left_row`), and the row's control
says which part speaks of the call: a call of a body, a join of a started call,
a call of the host, or a call made in place. The state before the call describes the machine at
which it was made, so the arguments are taken there (`CallsTake`), and a part
gives the arrival after the call. The transfers from it end at an arrival with
the places the caller had at the call, and the machine reads each root of the
caller at that place still (`places_kept`), so the last arrival settles into
the machine's.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

/-- An execution that takes no parallel group's permission took none up to an
earlier machine. -/
theorem noneTaken_suffix : ∀ (prior : List (Machine SourcePt)) (m n : Machine SourcePt)
    (later : List (Machine SourcePt)), Execution (R.started src entryStart received) env (m :: prior) → NoneTaken m →
      (n :: later) <:+ (m :: prior) → NoneTaken n
  | [], m, n, later, _, none_, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [en]
      exact none_
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | m0 :: rest, m, n, later, ex, none_, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [en]
      exact none_
    · exact noneTaken_suffix rest m0 n later (execution_tail ex).2 (noneTaken_before ex none_) shorter

/-- What a piece takes of an execution it takes of each machine before the
newest. -/
theorem soFar_before {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (sub : (n :: later) <:+ prior) : DescribedSoFar (R := R) src env entryStart received n later :=
  { execution := execution_suffix _ n later so.execution (sub.trans (List.suffix_cons _ _))
    inOrder := noneTaken_suffix prior m n later so.execution so.inOrder (sub.trans (List.suffix_cons _ _))
    calls := fun x hx => so.calls x ((sub.trans (List.suffix_cons _ _)).subset hx)
    before := fun ms shorter => so.before ms ((shorter.trans (List.suffix_cons _ _)).trans sub) }

/-- The callee's guarantees make the return reads available before
any act that takes its result. In particular a write back can use this
comparison without first supplying the rest of the continuation. -/
theorem return_arguments {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (reads : ReadsThere R src m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    {start : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (argued : (∀ dest next, c ≠ .joinOne dest next) →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd view)
    (contract : ClauseReads.ContractAt R src (m :: prior) s made earlier g atEnd c view)
    (givenResult : ResultGiven R src info a1 { a2 with history := view } params result) :
    R.Traced src s act (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) inputs ∧
    R.CallLeaves src (c.goesOnFrom made atEnd) atEnd (SPt.of g.point) start a1 args a2 ∧
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (st.applyAll before) info v params := by
  have traced : R.Traced src s act (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) inputs := by
    obtain ⟨more, eq⟩ := row.before
    have h := traced_later at_.traced (m :: more)
    rw [row.own, List.cons_append, eq] at h
    exact h
  have leaves : R.CallLeaves src (c.goesOnFrom made atEnd) atEnd (SPt.of g.point) start a1 args a2 := by
    refine ⟨⟨kept.history, kept.saved.trans at_.unmarked⟩, fun before' info' after' st' into state => ?_⟩
    rw [at_.into] at into
    rw [at_.state] at state
    cases into
    cases state
    exact kept.written
  refine ⟨traced, leaves, ?_⟩
  intro v hv covers
  have given := kept.given v hv covers
  refine ⟨kept.call v hv covers ?_, given⟩
  have called := at_.traced
  rw [row.own] at called
  exact reads.returns s act made earlier g strand store events c row start before after info st a1
    { a2 with history := view } inputs args params result v at_.into at_.state called trivial at_.taken argued hv covers given givenResult.typed kept.same.2.2.2
    ⟨atEnd, kept.ended, contract, kept.reads⟩

/-- The contract of a call that ran a body reads its end with the history that
`BodyKept` fixes. -/
theorem _root_.Kernel.BodyKept.contract {ms : List (Machine SourcePt)} {s : StrandId} {made atEnd : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g h : Frame SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
    {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned} (kept : BodyKept R src ms s made earlier g store events c st info a1 args a2 params result atEnd h rs) :
    ClauseReads.ContractAt R src ms s made earlier g atEnd c (ClauseReads.bodyHistory R src ms made earlier g h atEnd) :=
  fun _ _ _ _ _ => ⟨h, rs, kept.ends, rfl⟩

/-- What a call left where it ended, with the bindings it was given and, where it
entered a body, the comparison of the two stores at the call and at the return. -/
theorem call_ended {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    {start : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (argued : (∀ dest next, c ≠ .joinOne dest next) →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd view)
    (body : ∀ entry passed dests resume, c = .call entry passed dests resume →
      R.BodyStore src prior s earlier g c store atEnd a2)
    (leaves : R.CallLeaves src (c.goesOnFrom made atEnd) atEnd (SPt.of g.point) start a1 args a2) :
    R.CallEnded src s act (m :: prior) (SPt.of g.point) start (R.reading src made earlier s g) a1 args a2 := by
  refine ⟨m, prior, made, earlier, g, strand, store, events, c, atEnd, params, List.suffix_refl _, row, rfl, rfl,
    kept.ended, ?_, leaves, ?_, ?_⟩
  · intro before' info' after' st' into state
    rw [at_.into] at into
    rw [at_.state] at state
    cases into
    cases state
    exact kept.given
  · rintro entry passed dests resume rfl
    have given := argued fun _ _ eq => by cases eq
    refine ⟨⟨given.2.2.2.2.1, ?_⟩, body _ _ _ _ rfl⟩
    intro before' info' after' st' into state
    rw [at_.into] at into
    rw [at_.state] at state
    cases into
    cases state
    exact given.2.2.2.2.2
  · rintro fn actual waits dest writes next rfl
    have given := argued fun _ _ eq => by cases eq
    refine ⟨BodyStoresAgree.single_read (dest := dest) given.2.2.2.2.1, ?_⟩
    intro before' info' after' st' into state
    rw [at_.into] at into
    rw [at_.state] at state
    cases into
    cases state
    intro v admits covers
    obtain ⟨sent, args_, name, _, _, clear⟩ := given.2.2.2.2.2 v admits covers
    exact ⟨name, sent, args_, clear⟩

/-- The run at a call goes on after it, by the arrival after the call that a
part gives, to the caller's arrival in the newest machine. -/
theorem reached_after {m : Machine SourcePt} {prior : List (Machine SourcePt)} (known : CodeKnown R src)
    (reads : ReadsThere R src m prior)
    {s : StrandId} {f g : Frame SourcePt} {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    {start : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (argued : (∀ dest next, c ≠ .joinOne dest next) →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd view)
    (contract : ClauseReads.ContractAt R src (m :: prior) s made earlier g atEnd c view)
    (body : ∀ entry passed dests resume, c = .call entry passed dests resume →
      R.BodyStore src prior s earlier g c store atEnd a2)
    (goes : GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result view)
    (places : (R.reading src m prior s f).place = (R.reading src made earlier s g).place ∧
      (R.reading src m prior s f).entry = (R.reading src made earlier s g).entry)
    (took : (R.reading src made earlier s g).took = R.tookBefore src prior s f.readAct) :
    R.ReachedFrom src m prior s f start := by
  obtain ⟨b, out, last, to_, acts, keeps, way, entry, place, untouched, follow, slots⟩ := goes.goes
  have walked : R.Walked src s f.readAct (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) inputs := by
    obtain ⟨more, eq⟩ := row.before
    have h := walked_later at_.walked (m :: more)
    rw [row.own, List.cons_append, eq] at h
    exact h
  obtain ⟨traced, leaves, returned⟩ := return_arguments reads row at_ argued kept contract goes.toResultGiven
  have ended := call_ended row at_ argued kept body leaves
  have back : SymReturn (R.symbolic src) (R.derives src) (SPt.of g.point) (R.reading src made earlier s g) inputs
      a1 args a2 start b out := by
    exact .mk start (SPt.of g.point) before after info st (R.reading src made earlier s g) a1 a2 b inputs args out
      params result view at_.into at_.state at_.taken returned goes.typed goes.posts goes.invariants acts kept.tabled
  have begins : R.Begins src m prior s f start b out :=
    .returned made earlier g strand store events c atEnd start a1 a2 b inputs args out row ⟨params, kept.ended⟩
      traced back leaves
  -- The run at the call has the arguments of the calls started before it, and the return keeps them.
  have starts : ∀ n later g' args acts info', R.StartRow src (m :: prior) s f.readAct n later g' args acts info' →
      Reader.InReach (m :: prior) s f.readAct later (SPt.of g'.point) → R.ArgumentsKept src start out info' args := by
    intro n later g' args acts info' started reach
    have sub := start_before started
    have newer : ¬ earlier.length < later.length := fun lt =>
      row.last n later sub lt g' started.own started.ready
    have whole : (made :: earlier) <:+ (m :: prior) := row.before.trans (List.suffix_cons _ _)
    by_cases same : later.length = earlier.length
    · have one : n :: later = made :: earlier :=
        (List.suffix_of_suffix_length_le sub row.before (by simp [same])).eq_of_length (by simp [same])
      injection one with en _
      subst en
      have here := known.precede.alone _ _ _ started.given
      rw [ready_frame started.ready row.ready] at here
      exact absurd ⟨start, before, info, after, at_.into⟩ here
    · refine return_kept known back (at_.started n later g' args acts info' ?_ ?_)
      · rw [row.own]
        exact start_within started whole (by simp only [List.length_cons]; omega)
      · rw [row.own]
        exact inReach_within reach whole
  obtain ⟨t, ends, moment, way⟩ := way
  refine ⟨b, out, last, to_, .returned _ _ _ _ _ _ _ _ _ _ walked back ended, begins,
    keeps.trans (kept.same.2.2.1.trans (at_.took.trans took)),
    ⟨t, ends, moment, way, fun n later g' args acts info' started reach =>
      .inl (starts n later g' args acts info' started reach)⟩, ⟨?_, ?_, untouched⟩, follow, slots⟩
  · rw [places.2, entry, kept.same.1, at_.entry]
  · rw [places.1, place, kept.same.2.1, at_.place]

/-- The four parts give what an activation's first arrival and a call's return
are of the symbolic code. -/
theorem entersAndReturns {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (source : ∀ s act made earlier g strand store events c,
      CallRow R src prior s act made earlier g strand store events c → R.InSource src g.point)
    (known : CodeKnown R src)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) (reads : ReadsThere R src m prior)
    (states : ∀ p a inputs, R.Run src p a inputs → ∃ st, R.stateAt src p = some st)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env entryStart n later)
    (entries : EntryDescribed R src env entryStart m prior) (store : ReturnKeepsStore R src env entryStart m prior)
    (guarantees : ReturnGivesGuarantees R src env entryStart m prior)
    (inPlace : InPlaceCallDescribed R src env entryStart m prior) (host : HostCallDescribed R src env entryStart m prior) :
    EntersAndReturns R src env entryStart m prior := by
  refine { enters := fun s f ready source arrives first => ?_, returns := fun s f ready arrives p point call => ?_,
           ends := inPlace.ends }
  · obtain ⟨start, sig, into, arrival, last, to_, ⟨t, ends, moment, way⟩, settles, follow, slots⟩ :=
      entries s f ready source arrives first
    exact ⟨start, sig, into, R.reading src m prior s f, fun _ => True, last, to_,
      .entry _ start sig _ into arrival (first_reading so.execution arrives first)
        ⟨m, prior, f, last, to_, List.suffix_refl _, ready, arrives, first, rfl, rfl,
          stepWay_mono (fun _ _ _ => True.intro) way⟩,
      .entry start sig _ first into, first_took so.execution arrives first,
      ⟨t, ends, moment, way, fun _ _ _ _ _ _ started _ =>
        absurd first (arrived_before so.execution (start_before started) started.ready started.own)⟩, settles, follow,
      slots⟩
  · have point' := point
    unfold Reader.lastPoint at point'
    split at point'
    · cases point'
    · obtain ⟨r, record, last_⟩ := Option.map_eq_some_iff.mp point'
      obtain ⟨m0, during, whole⟩ : ∃ m0 during, prior = m0 :: during := by
        cases prior with
        | nil => simp [Reader.recordsOf, arrivalRecords, fromStart] at record
        | cons m0 during => exact ⟨m0, during, rfl⟩
      subst whole
      obtain ⟨made, earlier, g, left, gp, same⟩ :=
        left_from (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
          (opens := (R.symbolic src).opens) during m0 (execution_tail so.execution).2 s f.readAct r record
      have here : g.point = p := gp.trans last_
      obtain ⟨sub, ready0, own, last⟩ := left
      obtain ⟨_, strand, running, _⟩ := id ready0
      obtain ⟨store_, events, c, row⟩ := left_row so.execution ⟨sub, ready0, own, last⟩ (arrives_any arrives)
        ready.1 running
      have callRow : CallRow R src (m0 :: during) s f.readAct made earlier g strand store_ events c :=
        ⟨sub, ready0, own, last, running, row⟩
      have placesOf : (R.symbolic src).opens (PointReading.statement p) = [] →
          (R.reading src m (m0 :: during) s f).place = (R.reading src made earlier s g).place ∧
            (R.reading src m (m0 :: during) s f).entry = (R.reading src made earlier s g).entry := fun closed =>
        places_kept so.execution arrives point closed made earlier ⟨sub, ready0, own, last⟩ fun r' record' => by
          have e : r' = r := Option.some.inj (record'.symm.trans record)
          rw [e]
          exact same
      have tookOf : (R.reading src made earlier s g).took = R.tookBefore src (m0 :: during) s f.readAct :=
        took_left own record same
      have described : R.Described src env entryStart (made :: earlier) := so.before _ sub
      obtain ⟨inputs, walked, follow, slots, started⟩ :=
        described.1 s g ready0 (source _ _ _ _ _ _ _ _ _ callRow)
      have call' : PassesCall (R.symbolic src) (SPt.of g.point) := by rw [here]; exact call
      -- The arguments of a call that evaluates them are taken at the row.
      have argued : c.evaluatesArguments = true → ∀ start before info after,
          SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after →
          (R.symbolic src).opens (PointReading.statement p) = [] ∧ ∃ st a1 args,
            ArgumentsAt R src made earlier s g start before info after st inputs a1 args ∧
              ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store_ events c a1 args := by
        intro evaluates start before info after into
        have taken := (calls made earlier sub).calls described s g strand ready0 running start before info after
        obtain ⟨st, state⟩ : ∃ st, R.stateAt src (SPt.of g.point) = some st := states _ _ _ (traced_run walked.traced)
        obtain ⟨closed, a1, args, given⟩ := taken st inputs into state walked store_ events c row evaluates
        rw [here] at closed
        obtain ⟨a1, args, unmarked, given⟩ := FormsProof.arguments_unmarked given rfl
        exact ⟨closed, st, a1, args,
          ⟨into, state, walked, given.1, given.2.1, given.2.2.1, given.2.2.2.1, started, unmarked⟩, given⟩
      -- The part that speaks of the row's control.
      suffices reached : ∃ start before info after,
          SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
            R.ReachedFrom src m (m0 :: during) s f start by
        rw [here] at reached
        exact reached
      by_cases body : ∃ entry given dests resume, c = .call entry given dests resume
      · obtain ⟨entry, given_, dests, resume, rfl⟩ := body
        obtain ⟨start, before, info, after, into, goes⟩ :=
          guarantees.body s f ready arrives made earlier g strand store_ events entry given_ dests resume callRow call'
        obtain ⟨closed, st, a1, args, at_, given⟩ :=
          argued rfl start before info after into
        obtain ⟨a2, params, result, atEnd, h, rs, kept⟩ :=
          store s f ready arrives made earlier g strand store_ events entry given_ dests resume callRow start before
            info after st inputs a1 args at_ given
        have goes := goes st inputs a1 args at_ follow slots given a2 params result atEnd h rs kept
        exact ⟨start, before, info, after, into,
          reached_after known reads callRow at_ (fun _ => given) kept.toStoreKept
            kept.contract (fun _ _ _ _ _ => ⟨h, rs, kept.ends, kept.kept⟩) goes
            (placesOf closed) tookOf⟩
      · by_cases join : ∃ dest next, c = .joinOne dest next
        · obtain ⟨dest, next, rfl⟩ := join
          obtain ⟨closed, start, before, info, after, st, inputs', a1, args, at_, a2, params, result, atEnd, _, _, _,
            _, _, _, kept, goes⟩ :=
            guarantees.joined s f ready arrives made earlier g strand store_ events dest next callRow call'
          rw [here] at closed
          exact ⟨start, before, info, after, at_.into,
            reached_after known reads callRow at_ (fun ne => absurd rfl (ne dest next)) kept.toStoreKept
              (fun _ _ _ _ no => by cases no) (fun _ _ _ _ no => by cases no) goes (placesOf closed) tookOf⟩
        · by_cases hosted : ∃ fn passed waits dest writes next, c = .host fn passed waits dest writes next
          · obtain ⟨fn, passed, waits, dest, writes, next, rfl⟩ := hosted
            obtain ⟨start, before, info, after, into, goes⟩ :=
              host s f ready arrives made earlier g strand store_ events fn passed waits dest writes next callRow call'
            obtain ⟨closed, st, a1, args, at_, given⟩ :=
              argued rfl start before info after into
            obtain ⟨a2, params, result, atEnd, kept, goes⟩ := goes st inputs a1 args at_ follow slots given
            exact ⟨start, before, info, after, into,
              reached_after known reads callRow at_ (fun _ => given) kept
                (fun _ _ _ _ no => by cases no) (fun _ _ _ _ no => by cases no) goes (placesOf closed) tookOf⟩
          · obtain ⟨evaluates, start, before, info, after, into, goes⟩ :=
              inPlace.returns s f ready arrives made earlier g strand store_ events c callRow
                (fun entry given_ dests resume e => body ⟨entry, given_, dests, resume, e⟩)
                (fun dest next e => join ⟨dest, next, e⟩)
                (fun fn passed waits dest writes next e => hosted ⟨fn, passed, waits, dest, writes, next, e⟩) call'
            obtain ⟨closed, st, a1, args, at_, given⟩ :=
              argued evaluates start before info after into
            obtain ⟨a2, params, result, atEnd, kept, goes⟩ := goes st inputs a1 args at_ follow slots given
            exact ⟨start, before, info, after, into,
              reached_after known reads callRow at_ (fun _ => given) kept
                (fun entry passed dests resume e => absurd ⟨entry, passed, dests, resume, e⟩ body)
                (fun entry passed dests resume e => absurd ⟨entry, passed, dests, resume, e⟩ body) goes (placesOf closed) tookOf⟩

/-- The two halves of what a returned call guarantees. -/
theorem returnGives {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (callee : CalleeGuarantees R src env entryStart m prior) (on : ReturnGoesOn R src env entryStart m prior) :
    ReturnGivesGuarantees R src env entryStart m prior := by
  constructor
  · intro s f ready arrives made earlier g strand store events entry given dests resume row call
    obtain ⟨start, before, info, after, into, goes⟩ :=
      on.body s f ready arrives made earlier g strand store events entry given dests resume row call
    refine ⟨start, before, info, after, into,
      fun st inputs a1 args at_ follow slots taken a2 params result atEnd h rs kept => ?_⟩
    exact ⟨callee.body s f ready arrives made earlier g strand store events entry given dests resume row start before
      info after st inputs a1 args at_ taken a2 params result atEnd h rs kept,
      goes st inputs a1 args at_ follow slots taken a2 params result atEnd h rs kept⟩
  · intro s f ready arrives made earlier g strand store events dest next row call
    obtain ⟨closed, start, before, info, after, st, inputs, a1, args, at_, a2, params, result, atEnd, t, under, n, later,
      h, rs, kept, goes⟩ := on.joined s f ready arrives made earlier g strand store events dest next row call
    exact ⟨closed, start, before, info, after, st, inputs, a1, args, at_, a2, params, result, atEnd, t, under, n, later,
      h, rs, kept, callee.joined s f ready arrives made earlier g strand store events dest next row start before info
        after st inputs a1 args at_ a2 params result atEnd t under n later h rs kept, goes⟩

end DescribeProof

/-- The calls that enter no body, from those a row makes in place and those of
the host. -/
theorem inPlaceCallsDescribed_of : InPlaceCallsDescribed := by
  intro rows hosts suppliedReads back led frames reach known alike keys written expressions writes covered formed typed others
    taken ways references reads R w permits src env start received h free m prior so
  exact ⟨rows known alike keys written expressions writes covered formed typed others taken ways references reads R w
      permits src env start received h free m prior so,
    hosts suppliedReads back led frames reach writes covered formed typed others taken ways references reads R w permits
      src env start received h free m prior so⟩

/-- `CalleesGuarantee` has what a row that returns the result of a call it made
in place needs: the end of the code there, from the premises it takes. -/
theorem returned_in_place (inPlace : OfCalls BodilessCallDescribed) (writes : CallWritesApart) :
    OfEntries fun R src env start m prior =>
      R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
        PassesCall (R.symbolic src) (SPt.of f.point) →
        ∀ store events rs,
          execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
          R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  intro covered formed typed others rows ways references reads R w permits src env start received h free m prior so
  exact (inPlace writes covered formed typed others rows ways references reads R w permits src env start received h free
    m prior so).1.ends

open DescribeProof in
/-- Entries and returns, from the four parts, that a call's writes are apart
from what other roots read, that the ways to what references select are kept,
the target each reference selects, what a row passes the function it enters and
that those arguments are apart, what the definitions the build supplies are given
and give back, what the code has of the calls that are started, and the open
statements the store after a call takes. -/
theorem entriesAndReturns (ways : WaysKept) (references : ReferencesSelect) (passed : RowsPassArguments)
    (apart : EntryArgumentsApart) (entered : SuppliedEntriesMeet)
    (suppliedReads : SuppliedReturnsReadThere) (closed : ClosedStatesHold)
    (entries : EntriesDescribed) (writes : CallWritesApart)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (led : CallPlacesLed) (named : Returns.ArgumentPlacesNamed)
    (resolve : Returns.WrittenPartsResolve) (lengths : Returns.LengthsFollowed)
    (store : ReturnsKeepStore)
    (guarantees : ReturnsGiveGuarantees) (windows : CallsHoldWindows) (back : CallsWriteBack)
    (rowCalls : RowCallsDescribed) (hosts : HostCallsDescribed)
    (hostBack : HostCallsWriteBack) (targets : ReferentsTyped)
    (alike : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (written : EveryDescribed WritesTake)
    (expressions : ExpressionsTakeActs) (started : StartedCallsPrecede) : EntriesAndReturns := by
  intro covered formed typed others rows reads parts R w permits src env start received h free m prior so
  have known := codeKnown covered formed started h.static
  have ways := ways covered formed typed
  have paths := led covered formed ways references
  have inPlace := inPlaceCallsDescribed_of rowCalls hosts suppliedReads hostBack paths frames reach
    targets alike keys written expressions
  exact entersAndReturns (fun _ _ _ _ _ _ _ _ _ row =>
    SiteCode.has_of_ran h.contexts.sites
      (Others.ready_plain (h.runsAt free (newest_reached (soFar_before so row.before).execution)) row.ready) row.row)
    known so (reads covered formed R w permits src env start received h free m prior so)
    (fun p a inputs run => by
      obtain ⟨st, _, state, _⟩ := covered R src h.accepts h.reads h.laws h.sound p a inputs run
      exact ⟨st, state⟩)
    (fun n later sub => (rows covered formed typed others R w permits src env start received h free n later (soFar_before so sub)).calls)
    (entries passed apart covered formed typed others rows ways references reads R w permits src env start received h free m prior
      so)
    (store frames reach led named resolve lengths passed apart (entered passed apart) writes covered
      formed typed others rows ways references reads R w permits src env start received h free m prior so)
    (guarantees returnedReferencesValid suppliedReads closed inPlace parts windows back writes covered formed typed others rows ways
      references reads R w permits src env start received h free m prior so)
    (inPlace writes covered formed typed others rows ways references reads R w permits src env start received h
      free m prior so).1
    (inPlace writes covered formed typed others rows ways references reads R w permits src env start received h
      free m prior so).2

end Kernel
