import Whitefoot.EntryReturnStatements
import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.DescribeProof.EntrySteps
import Whitefoot.DescribeProof.Runs
import Whitefoot.DescribeProof.Transfers

/-!
# The row that starts an activation, and what its edge gives (part L8, #1992)

An activation that arrives for the first time after the program's start was
started by the row its caller ran in the machine before (`first_began`). The
row is the source's (`source_begins`). Where it enters a function of the source,
the symbolic code gives what the function is given at the row's point
(`EntryCalls.row_begins`). `Passed` says all of this of the caller's row:
the state there covers the arrival its arguments are evaluated at, and the
call's requirements are derived in it. `entered` gives it of a first arrival,
whose store is the row's with the arguments bound (`Bound`).
-/

namespace Kernel.DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

/-! ## The row is the source's -/

theorem site_begins {prm : RowParams} {src : Source} {z : SourceSite} {p : SourcePt} {act : ActId} {ph : Nat} :
    RowFinishes (BeginsNone ph) (siteRow prm src z p act) := by
  unfold siteRow
  dsimp only
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
    | split

/-- A row that begins an activation is that of the source's statement: a site's
row begins the site or reads what its members are given, and the rows at a
loop's header and at the edge out of a run only go on. -/
theorem source_begins {R : Reader} {src : SourceProgram} {p : SourcePt} (caller : p.caller = none) {act : ActId}
    {r : StrandReach} {s store : Store} {events : List RowEvent} {ctl : Control SourcePt} {ph : Nat}
    (begins : ¬ BeginsNone ph ctl)
    (ran : execRow r (Code.rowAt (R.code src) p act) s [] = .ok store events ctl) :
    execRow r (sourceRowOf (R.params src) (R.source src) posInfo p act) s [] = .ok store events ctl := by
  change execRow r ((R.code src).rowAt p act) s [] = _ at ran
  cases site : (R.code src).siteAt p with
  | none =>
    have row : (R.code src).rowAt p act = (R.code src).plainRow p act := by
      simp only [SiteCode.rowAt, site, caller]
    rw [row] at ran
    unfold SiteCode.plainRow at ran
    split at ran
    · exact ran
    · split at ran
      · exact absurd (own_execRow_finishes r (loopHeaderRow_finishes (fun _ => True.intro) _ _ _) ran) begins
      · split at ran
        · exact absurd
            (own_execRow_finishes r (edge_finishes (fun _ => True.intro) fun _ _ _ _ => True.intro) ran) begins
        · exact ran
  | some z =>
    have row : (R.code src).rowAt p act = siteRow (R.params src) (R.source src) z p act := by
      simp only [SiteCode.rowAt, site]
      rfl
    rw [row] at ran
    exact absurd (own_execRow_finishes r site_begins ran) begins

/-! ## A call that owes its callee's requirements -/

section Owed

variable {R : Reader} {src : SourceProgram}

theorem owed_listed {c : SrcCode (R.setting src)} {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ c.owedCalls) :
    (p, before, info) ∈ c.continuations ++ c.starts := by
  unfold SrcCode.owedCalls at h
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ (List.mem_filter.1 h).1
  · exact List.mem_append_right _ h

/-- A continuation of an accepted program's code is one it lists. -/
theorem into_listed (accepts : R.Accepts src) (reads : R.Reads src) {p q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    (p, before, info) ∈ (R.symbolic src).continuations := by
  have found : ∃ i, (q, i) ∈ (R.symbolic src).table := by
    have into : (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) =
      .continuation p before info after := into
    cases here : (R.symbolic src).table.find? (·.1 == q) with
    | none =>
      rw [here] at into
      cases into
    | some x =>
      have is : x.1 = q := by simpa using List.find?_some here
      exact ⟨x.2, is ▸ List.mem_of_find?_eq_some here⟩
  obtain ⟨i, hx⟩ := found
  have hq : q ∈ (R.symbolic src).order :=
    (topo_spec _ (table_nodup R src reads)).2.2.2 _ hx fun d hd => table_fed R src accepts reads _ hx d hd
  unfold SrcCode.continuations
  exact List.mem_filterMap.2 ⟨q, hq, by rw [into]⟩

/-- The arguments of an accepted call are formed in the state at it. -/
theorem listed_formed (accepts : R.Accepts src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (h : (p, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    info.argumentsFormed (st.applyAll before) = true := by
  have state : (statesOf (R.symbolic src) (R.derives src)).lookup p = some st := state
  have none' := List.filterMap_eq_nil_iff.1 accepts.complete.2.2.1 _ h
  simp only [state, Option.any_some] at none'
  split at none'
  · rename_i formed
    simp only [Bool.and_eq_true] at formed
    exact formed.1.1.2
  · cases none'

theorem owed_formed (accepts : R.Accepts src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ (R.symbolic src).owedCalls)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    info.argumentsFormed (st.applyAll before) = true :=
  listed_formed accepts (owed_listed h) state

/-- No name in scope at an accepted call that has a value is a named
constant's. -/
theorem owed_apart (accepts : R.Accepts src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ (R.symbolic src).owedCalls)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    (st.applyAll before).bindingsApart ((st.applyAll before).names.map (·.1)) = true := by
  have state : (statesOf (R.symbolic src) (R.derives src)).lookup p = some st := state
  have none' := List.filterMap_eq_nil_iff.1 accepts.complete.2.2.1 _ (owed_listed h)
  simp only [state, Option.any_some] at none'
  split at none'
  · rename_i formed
    simp only [Bool.and_eq_true] at formed
    exact formed.2
  · cases none'

/-- The acts that evaluate a call's arguments are a transfer the judgments
walk over. -/
theorem listed_transfer (reads : R.Reads src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (h : (p, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    (p, some st, before) ∈ (R.symbolic src).transfers (R.derives src) := by
  have state : (statesOf (R.symbolic src) (R.derives src)).lookup p = some st := state
  rw [← state]
  unfold SrcCode.transfers
  dsimp only
  rcases List.mem_append.1 h with h | h
  · unfold SrcCode.continuations at h
    obtain ⟨q, hq, made⟩ := List.mem_filterMap.1 h
    split at made
    · rename_i p' before' info' after into
      cases made
      have hq : q ∈ topo (R.symbolic src).table := hq
      obtain ⟨⟨_, i⟩, hx, rfl⟩ := List.mem_map.1 ((topo_spec _ (table_nodup R src reads)).2.1 q hq)
      have same := into_entry (table_nodup R src reads) hx
      have is : i = _ := same.symm.trans into
      subst is
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx, List.mem_cons_self⟩))
    · cases made
  · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)

theorem owed_transfer (reads : R.Reads src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ (R.symbolic src).owedCalls)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    (p, some st, before) ∈ (R.symbolic src).transfers (R.derives src) :=
  listed_transfer reads (owed_listed h) state

/-- An accepted call's requirements are derived in the state at it. -/
theorem owed_derived (accepts : R.Accepts src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ (R.symbolic src).owedCalls)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) :
    rejectAt (stateDerivation (R.setting src) (R.derives src)) (callArgView (st.applyAll before) info).1 info.site
      (info.owed (callArgView (st.applyAll before) info).2) = none := by
  have state : stateAt (R.symbolic src) (R.derives src) p = some st := state
  have none' := List.filterMap_eq_nil_iff.1 accepts.requirements _ h
  simp only [state, callRejection] at none'
  exact none'

end Owed

/-! ## The caller's row -/

/-- What the row of the frame `h`, which the strand `caller` ran in the machine
`made`, passes the function `g` it enters with the arguments `args`. The call
of the symbolic code at the row's point is of `g`, given `info` by the acts
`before`, which are taken from the caller's arrival in the state `st` to `a1`.
The state after them covers that arrival, and the callee's requirements are
derived in it. -/
structure Passed (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (caller : StrandId) (h : Frame SourcePt) (strand : Strand SourcePt) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) (g : SourceFn) (args : List (String × Held)) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (inputs : SValuation → Prop)
    (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop where
  ready : Ready made caller h
  found : made.strand? caller = some strand
  ran : execRow strand.reach (Code.rowAt (R.code src) h.point h.act) made.store [] = .ok store events c
  mem : g ∈ (R.source src).fns
  enters : Entering c (entryOf g) args
  state : R.stateAt src (SPt.of h.point) = some st
  traced : R.Traced src caller h.readAct (made :: earlier) (SPt.of h.point) (R.reading src made earlier caller h) inputs
  owed : (SPt.of h.point, before, info) ∈ (R.symbolic src).owedCalls
  given : CallEdges.Given (R.stateParams src) before info
  callee : info.callee = g.name
  taken : ArgumentsGiven R src made caller h st before info (R.reading src made earlier caller h) inputs store events c a1 values
  wellFormed : (st.applyAll before).WellFormed = true
  folds : StoresFold a1
  covers : ∃ v, values v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v

/-- The activation `act` begins at the machine `m` with the arguments `args`
bound over the store `store` of its caller's row: each name once, in an
activation the row's store has no root of, and each reference valid. -/
structure Bound (m : Machine SourcePt) (store : Store) (act : ActId) (args : List (String × Held)) : Prop where
  stored : m.store = bindArgs store act args
  distinct : (args.map (·.1)).Nodup
  fresh : ∀ x, store.root? (.binding act x) = none
  valid : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → refValid m.trace (.binding act x) = true

/-- The entering row names exactly the bindings of the callee at its entry point. -/
theorem entering_names {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat}
    {st : Store} {act : ActId} {before : Nat → Option Store} {frames : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)}
    (enters : Entering c entry args)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store events c) = true) :
    ∃ i, nodeOf entry = some (i, 0) ∧ args.map (·.1) = ((prog[i]?).map Body.boundNames).getD [] := by
  unfold stepRealizes stepRealizesAt at h
  split at h
  · cases h
  · rename_i c0 st0 node _
    simp only [Bool.and_eq_true] at h
    have acts := h.1.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have control := acts.2
    unfold controlMatches at control
    generalize nodeReleases c0 st0 node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · dsimp only at control
      rw [Bool.and_eq_true] at control
      have control := control.2
      split at control
      · simp only [Bool.and_eq_true, beq_iff_eq] at control
        exact ⟨_, control.1.1.1, control.1.1.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at control
        exact ⟨_, control.1.1.1, control.1.1.2⟩
      · cases control
    · dsimp only at control
      rw [Bool.and_eq_true] at control
      have control := control.2
      split at control
      · simp only [Bool.and_eq_true, beq_iff_eq] at control
        exact ⟨_, control.1.1.1, control.1.1.2.1⟩
      · cases control

/-- A row that enters a function binds each of its body's names once. -/
theorem entering_distinct {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat}
    {st : Store} {act : ActId} {before : Nat → Option Store} {frames : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)}
    (named : namesFormed prog = true) (enters : Entering c entry args)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store events c) = true) :
    (args.map (·.1)).Nodup := by
  obtain ⟨f, _, eq⟩ := entering_names enters h
  rw [eq]
  cases body : prog[f]? with
  | none => exact List.nodup_nil
  | some b => exact boundNames_nodup named (List.mem_of_getElem? body)

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

/-- Identify the declaration for the given owed call from the caller's row,
without a step to a later machine. -/
theorem owed_row (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls)
    {act : ActId} {reach : StrandReach} {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    {args : List (String × Held)} (passed : ctl.passed = some args) :
    ∃ entry, Entering ctl entry args ∧ EntryOf (R.params src) (R.source src) p.fn entry info.callee ∧
      CallEdges.Given (R.stateParams src) before info ∧
      ((∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∨
       (SPt.of p, before, info) ∈ (R.symbolic src).starts) := by
  have begins : ¬ BeginsNone 0 ctl := by cases ctl <;> first | exact fun no => no | cases passed
  obtain ⟨f, hf, named, s0, stands, fired⟩ :=
    EntryCalls.row_fired accepts reads caller state (source_begins caller begins ran)
  cases ctl with
  | call entry xs dests resume =>
    cases passed
    obtain ⟨e, enters, placed⟩ := fired
    obtain ⟨at_, given, side⟩ := EntryCalls.owed_enters reads caller hf named stands enters placed listed
    exact ⟨entry, .inl ⟨dests, resume, rfl⟩, at_, given, side.imp And.right And.right⟩
  | start entry xs dest next walk =>
    cases passed
    obtain ⟨e, enters, placed⟩ := fired
    obtain ⟨at_, given, side⟩ := EntryCalls.owed_enters reads caller hf named stands enters (.inl placed) listed
    exact ⟨entry, .inr ⟨dest, next, walk, rfl⟩, at_, given, side.imp And.right And.right⟩
  | _ => cases passed

/-- What the row of a call or a start binds where it begins an activation that
the machine it ran in had none of the roots of. -/
theorem row_bound {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {made m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) made)
    {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events c)
    {entry : SourcePt} {args : List (String × Held)} (enters : Entering c entry args) {act : ActId}
    (new : act ∉ made.store.acts) (stored : m.store = bindArgs store act args)
    (valid : made.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      refValid m.trace (.binding act x) = true) : Bound m store act args := by
  obtain ⟨_, _, _, real⟩ := row.realized h free reach
  exact ⟨stored, entering_distinct (h.ownership.realizes free).2.1 enters real,
    fun x => StatementBindings.fresh_root (R := w.realized src env entryStart received)
      (Others.owned_reached h free reach).1 row.ran new x,
    valid (PlaceFrame.reached reach).1⟩

/-- At a described machine, a strand that executes a row next has a traced
arrival and a state of the symbolic code at its point. -/
theorem ready_state {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready made s f) (source : R.InSource src f.point) : ∃ inputs st,
      R.Traced src s f.readAct (made :: earlier) (SPt.of f.point) (R.reading src made earlier s f) inputs ∧
        R.stateAt src (SPt.of f.point) = some st := by
  obtain ⟨inputs, traced, _⟩ := described.1 s f ready source
  obtain ⟨st, _, state, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs h.laws h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) (traced_run traced)
  exact ⟨inputs, st, traced, state⟩

/-- No row at a described machine ends in a self-tail transfer: the arrival has
a state, and acceptance leaves no such call at a point with one
(`EntryCalls.no_transfer`). -/
theorem never_tails {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (ex : Execution (R.started src entryStart received) env (made :: earlier))
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {st0 : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} :
    ¬ RanRow (R.started src entryStart received) made s st0 f callers store events (.tail entry args rel) := by
  intro row
  have caller := Others.ready_plain h free (newest_reached ex) row.ready
  obtain ⟨_, _, _, state⟩ := ready_state h covered described row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.ran)
  exact EntryCalls.row_begins h.accepts h.reads caller state
    (source_begins (ph := 0) caller (by exact fun no => no) row.ran)

theorem noTransfer_before {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) :
    EntryRecords.NoTransfer R src entryStart received prior :=
  fun n later sub => never_tails h covered free
    (execution_suffix (m :: prior) n later so.execution (sub.trans (List.suffix_cons _ _))) (so.before _ sub)

theorem row_passed {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (ex : Execution (R.started src entryStart received) env (made :: earlier))
    (described : R.Described src env entryStart (made :: earlier))
    (calls : CallsTake R src env entryStart made earlier) {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events c)
    {entry : SourcePt} {args : List (String × Held)} (enters : Entering c entry args) (source : R.InSource src entry) :
    ∃ g st before info inputs a1 values, entry = entryOf g ∧
      Passed R src made earlier s f st0 store events c g args st before info inputs a1 values := by
  have caller := Others.ready_plain h free (newest_reached ex) row.ready
  obtain ⟨inputs, st, traced, state⟩ := ready_state h covered described row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.ran)
  suffices given : ∃ marked, (∃ name, EntryOf (R.params src) (R.source src) f.point.fn entry name ∧
        EntryCalls.Gives R src f.point marked name) ∧
      ∀ before info,
        ((marked = false ∧ ∃ q after,
            SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after) ∨
          marked = true ∧ (SPt.of f.point, before, info) ∈ (R.symbolic src).starts) →
        ArgumentsTaken R src made s f st before info (R.reading src made earlier s f) inputs store events c by
    obtain ⟨marked, ⟨name, at_, before, info, given, callee, owed, side⟩, takes⟩ := given
    obtain ⟨g, hg, at_, same⟩ : ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ g.name = name := by
      rcases at_ with own | ⟨offset, t, there, kind, _⟩
      · exact own
      · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
        have none_ := (agrees.entered entry kind).2.2
        have some_ : ((R.source src).fn? entry.fn).isSome = true := source
        rw [none_] at some_
        cases some_
    have callee : info.callee = g.name := callee.trans same.symm
    obtain ⟨a1, values, taken⟩ := takes before info side
    have transfer := owed_transfer h.reads owed state
    rw [← List.append_nil before] at transfer
    obtain ⟨wellFormed, folds, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound transfer state
      (traced_run traced) taken.1
    subst at_
    exact ⟨g, st, before, info, inputs, a1, values, rfl, row.ready, row.found, row.ran, hg, enters, state, traced, owed,
      given, callee, taken, wellFormed, folds, covers⟩
  rcases enters with ⟨dests, resume, rfl⟩ | ⟨dest, next, walk, rfl⟩
  · refine ⟨false, EntryCalls.row_begins h.accepts h.reads caller state
      (source_begins (ph := 0) caller (by exact fun no => no) row.ran), ?_⟩
    rintro before info (⟨_, q, after, into⟩ | ⟨no, _⟩)
    · exact (calls.calls described s f st0 row.ready row.found q before info after st inputs into state traced store
        events _ row.ran rfl).2
    · cases no
  · refine ⟨true, EntryCalls.row_begins h.accepts h.reads caller state
      (source_begins (ph := 0) caller (by exact fun no => no) row.ran), ?_⟩
    rintro before info (⟨no, _⟩ | ⟨_, starts⟩)
    · cases no
    · exact (calls.starts described s f st0 row.ready row.found before info st inputs starts state traced store events
        entry args dest next walk row.ran).2

/-- What an activation that arrives for the first time after the program's
start was started with: its caller's row passes it its function, and binds its
arguments over the row's store (`Bound`). -/
theorem entered {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env)
    {m made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    (calls : CallsTake R src env entryStart made earlier) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (source : R.InSource src f.point) (first : R.lastPoint src (made :: earlier) s f = none) :
    ∃ caller g st0 store events c fn args st before info inputs a1 values,
      f.point = entryOf fn ∧ Bound m store f.act args ∧
        Passed R src made earlier caller g st0 store events c fn args st before info inputs a1 values := by
  have ex := (execution_tail so.execution).2
  have described : R.Described src env entryStart (made :: earlier) := so.before _ (List.suffix_refl _)
  have began := first_began h free so.execution ready
    (fun n later sub => never_tails h covered free (execution_suffix _ n later ex sub) (so.before _ sub)) first
  have bounds := (PlaceFrame.reached (newest_reached ex)).2.2
  cases began with
  | call row stored valid =>
    have bound := row_bound h free (newest_reached ex) row (.inl ⟨_, _, rfl⟩)
      (fun mem => Nat.lt_irrefl _ (bounds.number _ mem)) stored valid
    obtain ⟨fn, st, before, info, inputs, a1, values, at_, passed⟩ :=
      row_passed h covered free ex described calls row (.inl ⟨_, _, rfl⟩) source
    exact ⟨_, _, _, _, _, _, fn, _, st, before, info, inputs, a1, values, at_, bound, passed⟩
  | start row stored valid =>
    have bound := row_bound h free (newest_reached ex) row (.inr ⟨_, _, _, rfl⟩)
      (fun mem => Nat.lt_irrefl _ (bounds.child _ _ mem)) stored valid
    obtain ⟨fn, st, before, info, inputs, a1, values, at_, passed⟩ :=
      row_passed h covered free ex described calls row (.inr ⟨_, _, _, rfl⟩) source
    exact ⟨_, _, _, _, _, _, fn, _, st, before, info, inputs, a1, values, at_, bound, passed⟩

end Source

end Kernel.DescribeProof.EntryRows
