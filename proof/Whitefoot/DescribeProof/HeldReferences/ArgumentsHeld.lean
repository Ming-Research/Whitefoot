module

public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.SourceCallRows

/-!
# The references a call writes through are live when it is made (#2136)

The acts that evaluate a call's arguments read references of the caller's
bindings and form new ones, and move bindings. A row that enters a body or
calls the host consumed each binding they move, so its store has no value there
(`moved_empty`). No such binding holds a place, a base or a key set of a passed
reference: for a body the entry's own checks say so (`passed_store`,
`empty_spares`), for the host `HostArguments` does. So each passed reference is
live at the end of the evaluation (`passed_spared`), and what a call writes
through is one of them (`arguments_held`). A call that a row joins, and one a
row applies in place, passes none.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing
open _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes

/-! ## What the row consumed is empty in its store -/

section Emptied

variable {P : Type}

theorem put_whole_gone {s t : Store} {p : Place} (put : s.put p none = some t) (whole : p.path = []) :
    t.root? p.root = none := by
  obtain ⟨w, rfl, empty, _⟩ := Occupancy.put_root put
  rw [Store.root?_setRoot_self]
  exact empty whole

/-- A root that a row consumed whole on its way to a call is empty in the store
it leaves: it writes nothing before the call. -/
theorem emptied {row : Row P} (h : CallsUnwritten row) {r : StrandReach} {ctl : Control P} (calls : ctl.Calls)
    {ρ : Root} {t : Store} {evs : List RowEvent} : ∀ {s : Store} {acc : List RowEvent},
      (∀ a held, RowEvent.access a held ∈ acc → a.kind = .consume → a.place = ⟨ρ, []⟩ → s.root? ρ = none) →
      execRow r row s acc = .ok t evs ctl →
      ∀ a held, RowEvent.access a held ∈ evs → a.kind = .consume → a.place = ⟨ρ, []⟩ → t.root? ρ = none := by
  induction h with
  | outside why =>
    intro s acc _ run
    simp [execRow] at run
  | read p k _ ih =>
    intro s acc before run
    simp only [execRow] at run
    split at run
    · refine ih _ (fun a held he take lies => ?_) run
      rcases List.mem_append.1 he with he | he
      · exact before a held he take lies
      · cases List.mem_singleton.1 he
        cases take
    · cases run
  | consume p k _ ih =>
    intro s acc before run
    simp only [execRow] at run
    split at run
    · rename_i put
      refine ih _ (fun a held he take lies => ?_) run
      rcases List.mem_append.1 he with he | he
      · exact MovedRows.put_none_gone put (before a held he take lies)
      · cases List.mem_singleton.1 he
        have gone := put_whole_gone put (congrArg Place.path lies)
        rw [show (p.redirectBy r.redirect).root = ρ from congrArg Place.root lies] at gone
        exact gone
    · cases run
  | finish c =>
    intro s acc before run
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, _⟩ := run
    exact before
  | apart no =>
    intro s acc _ run
    exact absurd calls (own_execRow_finishes r no run)

end Emptied

/-! ## The arguments -/

section Sent

variable {σ : StateSetting}

/-- What the call gives a reference parameter is the reference its caller names,
of a reference type. -/
theorem sent_reference {st : State σ} {info : CallInfo σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    (formed : CallReads.Formed info st) (args : ReturnArgs σ st info v params) {x r : String}
    (mem : (x, r) ∈ info.refs) :
    ∃ e ∈ params, e.name = x ∧ contentIn (evalAll σ v st) (st.canon r) = some e.held ∧
      st.tyOf (st.canon r) = some e.ty ∧ e.held.targets.isSome = true ∧ ∃ rty, σ.referent e.ty = some rty := by
  obtain ⟨e, he, name, content, type⟩ := WaysKept.argument_named formed args mem
  obtain ⟨_, _, same⟩ := CallReads.passed_of formed args he
  have shape := (same r (by rw [name]; exact mem)).2
  refine ⟨e, he, name, content, type, ?_, ?_⟩
  · rcases shape with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [eq] <;> rfl
  · rcases (args.2.2 e he).2 with ⟨_, w, _, owned, _⟩ | ⟨_, rty, _, _, _, refers, _⟩
    · rcases shape with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases owned.symm.trans eq
    · exact ⟨rty, refers⟩

/-- A reference that valid bindings hold is held under its canonical name too. -/
theorem held_canonical {st : State σ} {a : ArrivalAt σ} {v : SValuation} {r : String}
    (twice : st.canon (st.canon r) = st.canon r) (valid : heldReferenceValid st a v r = true)
    (holders : st.holdersOf r ≠ []) :
    heldReferenceValid st a v (st.canon r) = true ∧ st.holdersOf (st.canon r) ≠ [] := by
  have same : st.holdersOf (st.canon r) = st.holdersOf r := by
    simp only [State.holdersOf, twice]
  refine ⟨?_, by rw [same]; exact holders⟩
  have some_ : (st.holdersOf r).isEmpty = false := by
    cases e : st.holdersOf r with
    | nil => exact absurd e holders
    | cons _ _ => rfl
  unfold heldReferenceValid validReferenceSource at valid ⊢
  simp only [same, twice, some_, Bool.false_eq_true, ↓reduceIte] at valid ⊢
  exact valid

/-- A live reference whose evaluation only reads, forms and moves, and whose moves
spare it, is a source of an argument. -/
theorem source_of_live {st : State σ} {a0 a : ArrivalAt σ} {inputs out : SValuation → Prop} {pre : List (Act σ)}
    {v : SValuation} {r : String} {h : Held} (live : LiveReference st a0 inputs pre a out v r)
    (evals : ArgumentActs pre) (spare : PassedLive.Spared h a0 pre) (places : a.place = a0.place)
    (twice : (st.applyAll pre).canon ((st.applyAll pre).canon r) = (st.applyAll pre).canon r) :
    ArgumentSource st pre a v ((st.applyAll pre).canon r) h := by
  unfold ArgumentSource
  dsimp only
  cases live with
  | held _ _ _ _ _ valid holders => exact .inl (held_canonical twice valid holders)
  | made before since act _ _ _ _ _ _ _ _ _ _ _ gives old new _ _ _ =>
    refine .inr (.inr ⟨before, act, since, rfl, gives, ?_, ?_, fun z hz => ?_, fun root ver p mem at_ => ?_⟩)
    · rw [twice]
      exact old
    · rw [twice]
      exact new
    · rcases PassedLive.argument_act_cases (evals z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))) with
        moved | quiet
      · exact .inr moved
      · exact .inl quiet.1
    · exact spare root ver p (List.mem_append_right _ (List.mem_cons_of_mem _ mem)) (by rw [← places]; exact at_)

end Sent

/-! ## The row that makes the call -/

section Machines

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The acts of a continuation evaluate the arguments of a call in a scope of the
caller's own names, but at the join of a started call. -/
theorem argument_scope (reads : R.Reads src) {pt : SourcePt} (plain : pt.caller = none) {q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of pt) before info after) (five : pt.phase ≠ 5) :
    ∃ g ∈ (R.source src).fns, pt.fn = g.name ∧ ∃ names dc, FormsProof.ScopeOwn names ∧
      CallEdges.GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) g pt.pos) (R.stateParams src) dc before
        info := by
  obtain ⟨f, hf, e, he, same, acts, c, called, given⟩ := InPlaceCalls.continuation_edge reads into
  obtain ⟨here, named, caller⟩ := edge_from he
  obtain ⟨s0, stands⟩ := InPlaceCalls.edge_stands here
  have at_ : pt = e.src := of_inj plain caller (congrArg SPt.fn same) same
  rw [← at_] at here named stands
  have own := FormsProof.params_own reads hf
  refine ⟨f, hf, named, ?_⟩
  rcases CallEdges.symEdges_sited stands here (.inl (by rw [called]; exact Option.some_ne_none _)) with
    ⟨_, _, _, _, _, _, place, measure, names, _, _, _, _, _, _, dc, _, _, _, _, _, made, called', read⟩ |
    ⟨joins, _⟩ | ⟨_, _, _, _, _, ⟨place, measure⟩, ⟨_, names, _⟩, x, sited, _, callEq, actsEq⟩ | ⟨_, _, _, stage⟩
  · obtain rfl := Option.some.inj (called.symm.trans called')
    have one := CallEdges.given_of measure (CallEdges.declared_tail made).1 read.1
    rw [place, names.names] at one
    rw [acts, given]
    exact ⟨_, dc, EntryCalls.rowNames_own own _ _, one⟩
  · exact absurd joins five
  · rw [called] at callEq
    obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
    rcases sited.1 c' called' with ⟨joins, _⟩ | ⟨_, dc, making, read⟩
    · cases joins
    · rw [actsEq (by rw [called]; exact Option.some_ne_none _), infoEq] at read
      have one := read.given measure making
      rw [place, names.names] at one
      rw [acts, given]
      exact ⟨_, dc, EntryCalls.rowNames_own own _ _, one⟩
  · obtain ⟨_, dc, _, _, one⟩ := (CallEdges.symEdges_stage stands stage here).2.1 c called
    rw [acts, given]
    exact ⟨_, dc, EntryCalls.stageNames_own own _ _ _, one⟩

/-- Each binding that the arguments of a call move is empty in the store its row
leaves, and the row consumed it whole. -/
theorem moved_empty (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {made : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {s : StrandId} {g : Frame SourcePt} (ready : Ready made s g) {strand : Strand SourcePt}
    (running : made.strand? s = some strand) {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c)
    (calls : Entering c) {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after) {y : String}
    (moved : MovedRows.MovedAmong y before) :
    store.root? (.binding g.act y) = none ∧
      ∃ a ∈ RowEvent.accesses events, a.kind = .consume ∧ a.place = Place.binding g.act y := by
  obtain ⟨_, mem⟩ := moved
  obtain ⟨held, there⟩ := moved_called h free reach ready running row calls into mem
    (p := Place.binding g.act y) fun _ => rfl
  have leaves : c.Calls := by
    cases c <;> first
      | exact trivial
      | exact (calls : False).elim
  refine ⟨emptied (SiteCode.rowAt_unwritten (R.code src) g.point g.act) leaves (fun _ _ no => by cases no) row _ _
    there rfl rfl, _, List.mem_filterMap.2 ⟨_, there, rfl⟩, rfl, rfl⟩

/-- A reference passed by a row that enters a body or calls the host is live
and supplies the argument source, where no binding the row left empty ends what its
name holds. -/
theorem row_argument (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (made :: earlier))
    {s : StrandId} {g : Frame SourcePt} (ready : Ready made s g) {strand : Strand SourcePt}
    (running : made.strand? s = some strand) {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c)
    (calls : Entering c) {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    {S : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some S)
    {a1 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (hv : args v) (cover : CoversUnder (R.setting src) (S.applyAll before) a1 v)
    {x r : String} {u : Held} {ty rty : (R.setting src).Ty} (ref : (x, r) ∈ info.refs)
    (content : contentIn (evalAll (R.setting src) v (S.applyAll before)) ((S.applyAll before).canon r) = some u)
    (isRef : u.targets.isSome = true) (type : (S.applyAll before).tyOf ((S.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty)
    (clear : ∀ z, args z → CoversUnder (R.setting src) (S.applyAll before) a1 z → ∀ k,
      contentIn (evalAll (R.setting src) z (S.applyAll before)) ((S.applyAll before).canon r) = some k →
        ∀ y, store.root? (.binding g.act y) = none → k.endedBy (.consume (Place.binding g.act y)) = false) :
    LiveReference S (R.reading src made earlier s g) inputs before a1 args v r ∧
      ArgumentSource S before a1 v ((S.applyAll before).canon r) u := by
  have reach := newest_reached ex
  have plain := Others.ready_plain (h.runsAt free reach) ready
  have read : g.readAct = g.act := Others.read_ready (h.runsAt free reach).toLandsAt ready
  have know := FormalsApart.runsKnown covered formed h.static
  have five : g.point.phase ≠ 5 := by
    intro joins
    rw [ClauseReads.five_passes_none h.reads (by simp [SourcePt.sourcePhase, plain]) into joins] at ref
    cases ref
  obtain ⟨f, hf, named, names, dc, own, givenBy⟩ := argument_scope h.reads plain into five
  have empty := fun y (moved : MovedRows.MovedAmong y before) =>
    moved_empty h free reach ready running row calls into moved
  obtain ⟨live, evals, spare⟩ := passed_spared h.accepts h.reads h.laws plain state
    (EntryCalls.continuation_member h.accepts h.reads into) (call_transfer h.accepts h.reads into state).1 hf named own
    givenBy taken (act := g.act)
    (fun y p none_ at_ => by
      rw [← read]
      exact Option.some.inj (at_.symm.trans (FormsProof.reading_place none_)))
    hv cover ref content isRef type referent (fun z admitted covers k held y moved => clear z admitted covers k held y (empty y moved).1)
    fun y moved held stored => EntryRows.consumed_owned h free reach ready running row (empty y moved).2 stored
  obtain ⟨_, acts, wf, _⟩ := call_continues know h.accepts into state
  refine ⟨live, ?_⟩
  exact source_of_live live evals spare (PassedLive.operands_place evals acts taken ⟨v, hv⟩)
    (canon_of_has wf (has_of_tyOf type))

/-- **The references a call writes through are among those that the evaluation of its
arguments leaves**, for each way the call ends. -/
theorem arguments_held (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms) :
    ArgumentsHeld R src ms := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs _ taken v hv cover ref region held mem content _
  obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, within, row, rfl, rfl, ends, given,
    _, body, hostArgs⟩ := ended
  have sub := (List.suffix_cons now prior).trans within
  have exMade := execution_suffix ms made earlier ex (row.before.trans sub)
  have know := FormalsApart.runsKnown covered formed h.static
  have call := (call_transfer h.accepts h.reads into state).2.2
  have sent := given _ _ _ _ into state v hv cover
  obtain ⟨⟨x, region0⟩, _, actual⟩ := List.mem_filterMap.1 mem
  obtain ⟨r, listed, canonical⟩ := WaysKept.actual_ref actual
  change (x, r) ∈ info.refs at listed
  change ref = (S.applyAll pre).canon r at canonical
  subst canonical
  have named := (callFormed_of call).formed
  cases ends with
  | joined =>
    have plain := Others.ready_plain (h.runsAt free (newest_reached exMade)) row.ready
    rw [ClauseReads.joined_passes_none h.reads (by simp [SourcePt.sourcePhase, plain]) into row.row] at listed
    cases listed
  | inPlace _ _ _ _ _ _ _ _ _ _ _ owned =>
    rw [InPlaceCalls.refs_none (Bool.and_eq_true_iff.1 call).1 sent owned] at listed
    cases listed
  | host =>
    obtain ⟨_, _, passes, _⟩ := (hostArgs _ _ _ _ _ _ rfl).2 _ _ _ _ into state v hv cover
    obtain ⟨e, _, _, there, type, isRef, rty, referent⟩ := sent_reference named passes listed
    obtain rfl := Option.some.inj (content.symm.trans there)
    refine (row_argument h covered formed free exMade row.ready row.running row.row trivial into state taken hv cover
      listed there isRef type referent fun z admitted covers k held => ?_).2
    obtain ⟨_, _, passes, clear⟩ := (hostArgs _ _ _ _ _ _ rfl).2 _ _ _ _ into state z admitted covers
    obtain ⟨e, he, _, there, _⟩ := sent_reference named passes listed
    obtain rfl := Option.some.inj (held.symm.trans there)
    exact clear e he
  | body entry passed dests resume top rs _ _ =>
    obtain ⟨apart, passes⟩ := (body _ _ _ _ rfl).1
    obtain ⟨e, _, _, there, type, isRef, rty, referent⟩ := sent_reference named sent listed
    obtain rfl := Option.some.inj (content.symm.trans there)
    have plain := Others.ready_plain (h.runsAt free (newest_reached exMade)) row.ready
    have five : (SPt.of g.point).phase ≠ 5 := by
      intro joins
      rw [SPt.of_plain plain] at joins
      rw [ClauseReads.five_passes_none h.reads (by simp [SourcePt.sourcePhase, plain]) into joins] at listed
      cases listed
    have owed : (SPt.of g.point, pre, info) ∈ (R.symbolic src).owedCalls :=
      List.mem_append_left _ (List.mem_filter.2 ⟨EntryCalls.continuation_member h.accepts h.reads into,
        bne_iff_ne.2 five⟩)
    have back := FormsProof.acts_back taken ⟨v, hv, cover⟩
    have places := PassedLive.operands_place (WaysKept.call_operands h.reads into)
      (call_continues know h.accepts into state).2.1 taken ⟨v, hv⟩
    have arguments : ArgumentsGiven R src made s g S pre info (R.reading src made earlier s g) inputs store events
        (.call entry passed dests resume) a1 args :=
      ⟨taken, back.2.1, places, back.2.2.1, apart, passes _ _ _ _ into state⟩
    refine (row_argument h covered formed free exMade row.ready row.running row.row trivial into state taken hv cover
      listed there isRef type referent fun z admitted covers k held _ none_ => ?_).2
    obtain ⟨targets, selectors, _, _, based, _, _, _, _, _, ⟨_, fit⟩, _⟩ :=
      EntryRows.passed_store (h.runsAt free (newest_reached exMade)) row.ready row.running state owed row.row (.inl ⟨dests, resume, rfl⟩)
        arguments admitted covers (CallReads.lookup_of_mem (CallReads.nodup_right named.keys) listed) held type referent
    exact empty_spares fit targets selectors based none_

end Machines

end Kernel.DescribeProof.HeldReferences
