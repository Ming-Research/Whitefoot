import Whitefoot.EntryReturnStatements
import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.DescribeProof.EntrySteps
import Whitefoot.DescribeProof.Runs
import Whitefoot.DescribeProof.Transfers
import Whitefoot.OwnProofs.Overlap

/-!
# The row that starts an activation, and what its edge gives (part L8, #1992)

An activation that arrives for the first time after the program's start was
started by an earlier row, possibly followed by cleanup (`first_origin`). The
row is the source's (`source_begins`), and it enters a function of the source or
a definition the build supplies. The symbolic code gives what the one entered is
given at the row's point (`EntryCalls.row_begins`). `PassedTo` says all of this
of the caller's row: the state there covers the arrival its arguments are
evaluated at, and the call's requirements are derived in it. `began_with` gives
it of each activation a step begins, whose store is the row's with the arguments
bound (`Bound`). `Passed` and `entered` say it of a function of the source, of a
first arrival.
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
loop's header, after its iterations and at the edge out of a run only go on. -/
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
        · exact absurd (own_execRow_finishes r (loopEndRow_finishes (fun _ => True.intro) _ _ _) ran) begins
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
    exact formed.2.1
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
`made`, passes the function or library definition it enters at `entry` with the
arguments `args`. The call of the symbolic code at the row's point is of the
name entered there, given `info` by the acts `before`, which are taken from the
caller's arrival in the state `st` to `a1`. The state after them covers that
arrival, and the callee's requirements are derived in it. -/
structure PassedTo (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (caller : StrandId) (h : Frame SourcePt) (strand : Strand SourcePt) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) (entry : SourcePt) (args : List (String × Held)) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (inputs : SValuation → Prop)
    (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop where
  ready : Ready made caller h
  found : made.strand? caller = some strand
  ran : execRow strand.reach (Code.rowAt (R.code src) h.point h.act) made.store [] = .ok store events c
  enters : Entering c entry args
  names : EntryOf (R.params src) (R.source src) h.point.fn entry info.callee
  state : R.stateAt src (SPt.of h.point) = some st
  traced : R.Traced src caller h.readAct (made :: earlier) (SPt.of h.point) (R.reading src made earlier caller h) inputs
  owed : (SPt.of h.point, before, info) ∈ (R.symbolic src).owedCalls
  given : CallEdges.Given (R.stateParams src) before info
  taken : ArgumentsGiven R src made caller h st before info (R.reading src made earlier caller h) inputs store events c a1 values
  wellFormed : (st.applyAll before).WellFormed = true
  folds : StoresFold a1
  covers : ∃ v, values v ∧ CoversUnder (R.setting src) (st.applyAll before) a1 v

/-- A row passes this to the function `g` of the source, which it enters. -/
structure Passed (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (caller : StrandId) (h : Frame SourcePt) (strand : Strand SourcePt) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) (g : SourceFn) (args : List (String × Held)) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (inputs : SValuation → Prop)
    (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop
    extends PassedTo R src made earlier caller h strand store events c (entryOf g) args st before info inputs a1 values
    where
  mem : g ∈ (R.source src).fns
  callee : info.callee = g.name

/-- The activation `act` begins at the machine `m` with the arguments `args`
bound over the store `store` of its caller's row: each name once, in an
activation the row's store has no root of, and each reference valid. -/
structure Bound (m : Machine SourcePt) (store : Store) (act : ActId) (args : List (String × Held)) : Prop where
  stored : m.store = bindArgs store act args
  distinct : (args.map (·.1)).Nodup
  fresh : ∀ x, store.root? (.binding act x) = none
  valid : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → refValid m.trace (.binding act x) = true

/-- The incoming activation still has exactly its initial bindings.
Cleanup may have removed roots of the outgoing activation. -/
structure EntryBindings (m : Machine SourcePt) (store : Store) (act : ActId) (args : List (String × Held)) : Prop where
  roots : ∀ x, m.store.root? (.binding act x) = (bindArgs store act args).root? (.binding act x)
  distinct : (args.map (·.1)).Nodup
  fresh : ∀ x, store.root? (.binding act x) = none

theorem Bound.bindings {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Bound m store act args) : EntryBindings m store act args :=
  ⟨fun _ => by rw [h.stored], h.distinct, h.fresh⟩

theorem EntryBindings.placed {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : EntryBindings m store act args) (x : String) (v : Held) (mem : (x, v) ∈ args) :
    m.store.root? (.binding act x) = some v := by
  rw [h.roots]
  exact bindArgs_lookup store act args h.distinct mem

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
  · rename_i c0 st0 node ctx
    simp only [Bool.and_eq_true] at h
    have acts := h.1.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have control := acts.2
    have matched := control
    unfold controlMatches at control
    generalize nodeReleases c0 st0 node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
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
    · obtain ⟨_, here, names, _⟩ := controlMatches_tail matched
      obtain ⟨b, hb, _, _, rfl⟩ := nodeAt?_some ctx
      exact ⟨fn, here, by rw [hb]; exact names⟩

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
    exact ⟨entry, .inr (.inl ⟨dest, next, walk, rfl⟩), at_, given, side.imp And.right And.right⟩
  | tail entry xs rel =>
    cases passed
    obtain ⟨point, s, e, rowed, kind, at_, transfers⟩ := fired
    obtain ⟨same, into, dc, given⟩ :=
      EntryCalls.transfer_listed reads caller hf named stands rowed kind at_ transfers listed
    exact ⟨entry, .inr (.inr ⟨rel, rfl⟩), .inl ⟨f, hf, point, same.symm⟩,
      ⟨_, _, _, _, dc, given⟩, .inl into⟩
  | _ => cases passed

/-- What the row of a call or a start binds where it begins an activation that
the machine it ran in had none of the roots of. -/
theorem row_bound {w : Witness R} {permits : HostPermits} {made : Machine SourcePt} (h : RunsAt w permits src env entryStart received made) {m : Machine SourcePt}
    {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events c)
    {args : List (String × Held)} (distinct : (args.map (·.1)).Nodup) {act : ActId}
    (new : act ∉ made.store.acts) (stored : m.store = bindArgs store act args)
    (valid : made.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      refValid m.trace (.binding act x) = true) : Bound m store act args := by
  exact ⟨stored, distinct,
    fun x => StatementBindings.fresh_root (R := w.realized src env entryStart received)
      h.source row.ran new x,
    valid (PlaceFrame.reached h.reaches).1⟩

private theorem replacement_bound {w : Witness R} {permits : HostPermits} {made installed : Machine SourcePt}
    {s : StrandId} {g : Frame SourcePt} {ps : List Pending} {held : List ObjId}
    (runs : RunsAt w permits src env entryStart received made)
    (replacement : Replaced (R.started src entryStart received) made installed s g ps held)
    {old : ActId} (initial : ∀ j ∈ ps, EntryRecords.Cleanup old j) :
    ∃ st f callers store events args rel,
      RanRow (R.started src entryStart received) made s st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ ¬ FrameStep.Allocated made g.act ∧ Bound installed store g.act args ∧
      f.act = old ∧ st.holding = held ∧ Pending.drop f.act ∈ ps := by
  have fresh := EntryRecords.transfer_fresh replacement
  cases replacement with
  | @tail _ f _ _ _ entry args rel row stored valid =>
    obtain ⟨_, _, _, real⟩ := row.realized runs
    have enters : Entering (.tail entry args rel) entry args := .inr (.inr ⟨rel, rfl⟩)
    have distinct := entering_distinct runs.source.1.2.2.2.2.2.2.2.2.1 enters real
    have bounds := (PlaceFrame.reached runs.reaches).2.2
    have bound := row_bound runs row distinct (fun mem => Nat.lt_irrefl _ (bounds.number _ mem)) stored valid
    exact ⟨_, _, _, _, _, _, _, row, rfl, fresh, bound,
      initial (.drop f.act) (List.mem_append.mpr (.inr List.mem_cons_self)), rfl,
      List.mem_append.mpr (.inr List.mem_cons_self)⟩

/-- Recover the actual argument row and its immediate binding store from
the path to first readiness. The suffix includes the installation step so
that intervening turns cannot change which argument evaluation is used.
Only the installation store is claimed to be exactly the bound store. -/
theorem clearing_bound {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {y : Strand SourcePt} {g : Frame SourcePt}
    (path : Clearing (R.started src entryStart received) env g m prior y)
    (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) :
    ∃ made earlier installed st f callers store events args rel,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      RanRow (R.started src entryStart received) made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ ¬ FrameStep.Allocated made g.act ∧ Bound installed store g.act args ∧
      ConstantsKept.ConstsSame made.store m.store ∧ installed.trace.toList <+: m.trace.toList ∧
      (∀ x, lastBind m.trace (.binding g.act x) = lastBind installed.trace (.binding g.act x)) ∧
      EntryBindings m store g.act args ∧
      (∀ x, EntryRecords.Survives y.id y.holding f.act (.binding g.act x)) ∧
      (∀ x v ts, (x, v) ∈ args → v.targets = some ts → ∀ p ∈ ts ++ v.support.places,
        EntryRecords.Survives y.id y.holding f.act p.root) ∧
      (m.ended = none → EntryRecords.Preserved (EntryRecords.Survives y.id y.holding f.act) installed m) ∧
      (∀ a : ActId, a.1 = y.id → a ≠ f.act → a ≠ g.act → ∀ x,
        m.store.root? (.binding a x) = store.root? (.binding a x)) ∧
      (∃ z ∈ installed.strands, g ∈ z.frames) ∧
      ∀ x v ts, (x, v) ∈ args → v.targets = some ts → ∃ i event,
        installed.trace[i]? = some event ∧ event.kind = .refBind (.binding g.act x) ts v.support ∧
        lastBind m.trace (.binding g.act x) = some (i, ts, v.support) := by
  obtain ⟨made, _, installed, _, _, _, sub, before, _, row, _, grows, bindings, id_, _, ne,
    initial, witness, heldSame, _, copies, preserved⟩ := EntryRecords.clearing_installation path h ex
  have runs := h.earlier ex before
  obtain ⟨st, f, callers, store, events, args, rel, ran, dests, fresh, bound, outgoing, held, drop⟩ :=
    replacement_bound runs row initial
  refine ⟨_, _, _, _, _, _, _, _, _, _, sub, before, ran, dests, fresh, bound, ?_, grows, bindings,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((reaches_keeps_constants (newest_reached ex)).1 x).trans
      ((reaches_keeps_constants (h.earlier ex before).reaches).1 x).symm
  · exact ⟨fun x => (copies g.act id_ ne x).trans (bound.bindings.roots x), bound.distinct, bound.fresh⟩
  · exact fun _ => ⟨id_, fun _ eq => ne ((Root.binding.inj eq).1.trans outgoing)⟩
  · intro x v ts mem targets p hp
    obtain ⟨z, hz, pending, rest, top⟩ := witness
    have below := StackOrder.replacedRefs (h.suffix ex sub).landed.arrived hz (a := f.act)
      (by rw [pending]; exact drop) top (bound.bindings.placed x v mem) targets
    obtain ⟨live, t, found, _, empty, mode, _, _⟩ := ran.ready
    have same := Option.some.inj (found.symm.trans ran.found)
    subst t
    have run : RunningFrame (R.started src entryStart received) env made y.id st f :=
      ⟨runs.reaches, live, ran.found, empty, mode, callers, ran.frames⟩
    have here : f ∈ st.frames := by rw [ran.frames]; exact List.mem_cons_self
    have fid := (ExitHistory.frame_ids runs.source live (List.mem_of_find?_eq_some ran.found) f here).trans
      (ReplaySteps.foundId ran.found)
    have leaves := StateHeld.row_leaves atomicStackHolds runs.source run ran.frames
      (show (w.realized src env entryStart received).result made st f =
        .ok store events (.tail g.point args rel) from ran.ran)
    have states : ExitFacts.rootsOf ts v.support (ExitFacts.stateHeld y.holding) := by
      apply uses_held
      intro o uses
      rw [← heldSame, ← held]
      exact StateHeld.named_held atomicStackHolds runs.source live ran.found f here o
        (leaves.tails _ _ _ rfl o ⟨x, v, ts, mem, targets, uses⟩)
    have safe : ExitFacts.rootsOf ts v.support (EntryRecords.Survives y.id y.holding f.act) :=
      StrandLocal.rootsOf_and below states fun r near state =>
        ⟨StrandLocal.readable_of_accessible fid r near.1 state, near.2⟩
    exact (List.mem_append.mp hp).elim (safe.1 p) (safe.2 p)
  · rw [outgoing]
    exact preserved
  · intro a strand outside different x
    rw [copies a strand (fun eq => outside (eq.trans outgoing.symm)), bound.stored]
    exact bindArgs_other _ _ _ _ (fun _ eq => different (Root.binding.inj eq).1)
  constructor
  · obtain ⟨z, hz, _, _, top⟩ := witness
    exact ⟨z, hz, by rw [top]; simp⟩
  intro x v ts mem targets
  have root : installed.store.root? (.binding g.act x) = some v := by
    rw [bound.stored]
    exact bindArgs_lookup _ _ _ bound.distinct mem
  obtain ⟨i, _, last, event, atIndex, kind⟩ :=
    ExitHistory.recordedAt (h.suffix ex sub).landed.arrived _ _ _ root targets
  exact ⟨i, event, atIndex, kind, (bindings x).trans last⟩

/-- At a described machine, a strand that executes a row next has a traced
arrival and a state of the symbolic code at its point. -/
theorem ready_state {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env entryStart received)
    (covered : StepStaysCovered) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready made s f) (source : R.InSource src f.point) : ∃ inputs st,
      R.Traced src s f.readAct (made :: earlier) (SPt.of f.point) (R.reading src made earlier s f) inputs ∧
        R.stateAt src (SPt.of f.point) = some st := by
  obtain ⟨inputs, traced, _⟩ := described.1 s f ready source
  obtain ⟨st, _, state, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs h.laws h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) (traced_run traced)
  exact ⟨inputs, st, traced, state⟩

/-- No row of the source at a described machine ends in a self-tail transfer:
the arrival has a state, and acceptance leaves no such call at a point with one
(`EntryCalls.no_transfer`). -/
theorem source_never_tails {w : Witness R} {permits : HostPermits} {made : Machine SourcePt} (h : RunsAt w permits src env entryStart received made)
    (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {st0 : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events (.tail entry args rel))
    (source : R.InSource src f.point) : False := by
  have caller := Others.ready_plain h row.ready
  obtain ⟨_, _, _, state⟩ := ready_state h.static covered described row.ready source
  exact EntryCalls.row_no_transfer h.accepts h.reads caller state
    (source_begins (ph := 0) caller (by exact fun no => no) row.ran)

/-- So no row does, as only points of the source have one (`SiteCode.has_of_ran`). -/
theorem never_tails {w : Witness R} {permits : HostPermits} {made : Machine SourcePt} (h : RunsAt w permits src env entryStart received made)
    (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {st0 : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} :
    ¬ RanRow (R.started src entryStart received) made s st0 f callers store events (.tail entry args rel) :=
  fun row => source_never_tails h covered described row
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain h row.ready) row.ran)

/-- The transfer installs the entry of the very function whose statement
ran, including when the statement uses a moved part. -/
theorem transfer_entry {w : Witness R} {permits : HostPermits} {made : Machine SourcePt}
    (h : RunsAt w permits src env entryStart received made)
    (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (row : RanRow (R.started src entryStart received) made s st f callers store events (.tail entry args rel)) :
    ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ f.point.fn = g.name := by
  have caller := Others.ready_plain h row.ready
  obtain ⟨_, _, _, state⟩ := ready_state h.static covered described row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.ran)
  obtain ⟨g, mem, named, _, _, fired⟩ := EntryCalls.row_fired h.accepts h.reads caller state
    (source_begins (ph := 0) caller (by exact fun no => no) row.ran)
  obtain ⟨point, _⟩ := fired
  exact ⟨g, mem, point, named⟩

theorem passArgs_names : ∀ (ps : List (String × PassMode)) (hs : List Held) (args : List (String × Held)),
    passArgs ps hs = .ok args → args.map (·.1) = ps.map (·.1)
  | [], [], args, h => by
    simp only [passArgs, Except.ok.injEq] at h
    subst h
    rfl
  | [], _ :: _, _, h => by simp [passArgs] at h
  | _ :: _, [], _, h => by simp [passArgs] at h
  | (x, m) :: ps, v :: hs, args, h => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i args' rest
      have names := passArgs_names ps hs args' rest
      split at h <;> cases h <;> simp [names]

/-- The names a row binds at a library definition's entry are distinct: they are
those of the instance's declared parameters and, for each reference parameter,
the name its argument keeps at entry (`DeclarationAgrees`). -/
theorem supplied_distinct (accepts : R.Accepts src) (reads : R.Reads src) (declarations : DeclarationsAgree R src)
    {p : SourcePt} (caller : p.caller = none) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach} {store store' : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    {entry : SourcePt} {args : List (String × Held)} (enters : Entering ctl entry args)
    (outside : ¬ R.InSource src entry) : (args.map (·.1)).Nodup := by
  have begins : ¬ BeginsNone 0 ctl := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun no => no
  obtain ⟨f, hf, named, s0, stands, fired⟩ :=
    EntryCalls.row_fired accepts reads caller state (source_begins caller begins ran)
  obtain ⟨marked, e, bound⟩ : ∃ marked e, Enters (R.params src) (R.source src) f.name marked e entry args := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨e, enters, _⟩ := fired
      exact ⟨_, e, enters⟩
    · obtain ⟨e, enters, _⟩ := fired
      exact ⟨_, e, enters⟩
    · obtain ⟨point, _⟩ := fired
      apply False.elim
      apply outside
      show ((R.source src).fn? entry.fn).isSome = true
      rw [point, (entry_point f).1]
      exact Option.isSome_iff_exists.2 ⟨f, found_fn reads hf⟩
  rcases bound.bound with ⟨g, hg, rfl⟩ | ⟨offset, t, there, kind, hs, xs, passes, rfl⟩
  · refine absurd ?_ outside
    show ((R.source src).fn? (entryOf g).fn).isSome = true
    rw [(entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, found_fn reads hg⟩
  · obtain ⟨sig, _, _, _, _, _, agrees⟩ := declarations _ _ _ there
    have names : xs.map (·.1) = t.params.map (·.1) := passArgs_names _ _ _ passes
    have nodup : (xs.map (·.1)).Nodup := by
      rw [names, ← agrees.params.1]
      exact List.pairwise_map.2 (StateProof.params_apart agrees.formed).1
    have plain : ∀ a ∈ xs, isEntryName a.1 = false := fun a ha =>
      (agrees.plain a.1 (by rw [← names]; exact List.mem_map.2 ⟨a, ha, rfl⟩)).2.2
    unfold boundArgs
    rw [List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨nodup, ?_, ?_⟩
    · have kept : ((xs.filter fun a => (referencesOf t.params).contains a.1).map (·.1)).Nodup :=
        nodup.sublist (List.filter_sublist.map _)
      refine List.pairwise_map.2 ((List.pairwise_map.1 kept).imp fun apart same => apart ?_)
      exact (String.append_right_inj "$in").mp same
    · rintro x hx y hy rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, _, same⟩ := List.mem_map.1 hy
      have same : entryName b.1 = a.1 := same
      have entry_ := ov_isEntryName b.1
      rw [same, plain a ha] at entry_
      cases entry_

/-- What a row of the source that enters a function or a library definition
passes it. -/
theorem row_passes {w : Witness R} {permits : HostPermits} {made : Machine SourcePt}
    (h : RunsAt w permits src env entryStart received made)
    (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier))
    (calls : CallsTake R src env entryStart made earlier) {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events c)
    {entry : SourcePt} {args : List (String × Held)} (enters : Entering c entry args)
    (stands : R.InSource src f.point) :
    ∃ st before info inputs a1 values,
      PassedTo R src made earlier s f st0 store events c entry args st before info inputs a1 values := by
  have caller := Others.ready_plain h row.ready
  obtain ⟨inputs, st, traced, state⟩ := ready_state h.static covered described row.ready stands
  suffices given : ∃ marked, (∃ name, EntryOf (R.params src) (R.source src) f.point.fn entry name ∧
        EntryCalls.Gives R src f.point marked name) ∧
      ∀ before info,
        ((marked = false ∧ ∃ q after,
            SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after) ∨
          marked = true ∧ (SPt.of f.point, before, info) ∈ (R.symbolic src).starts) →
        ArgumentsTaken R src made s f st before info (R.reading src made earlier s f) inputs store events c by
    obtain ⟨marked, ⟨name, at_, before, info, given, callee, owed, side⟩, takes⟩ := given
    obtain ⟨a1, values, taken⟩ := takes before info side
    have transfer := owed_transfer h.reads owed state
    rw [← List.append_nil before] at transfer
    obtain ⟨wellFormed, folds, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound transfer state
      (traced_run traced) taken.1
    exact ⟨st, before, info, inputs, a1, values, row.ready, row.found, row.ran, enters, by rw [callee]; exact at_,
      state, traced, owed, given, taken, wellFormed, folds, covers⟩
  rcases enters with ⟨dests, resume, rfl⟩ | ⟨dest, next, walk, rfl⟩ | ⟨_, rfl⟩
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
  · refine ⟨false, EntryCalls.row_begins h.accepts h.reads caller state
      (source_begins (ph := 0) caller (by exact fun no => no) row.ran), ?_⟩
    rintro before info (⟨_, q, after, into⟩ | ⟨no, _⟩)
    · exact (calls.calls described s f st0 row.ready row.found q before info after st inputs into state traced store
        events _ row.ran rfl).2
    · cases no

/-- Where the point entered is in the source, the row passes this to a function
of the source. -/
theorem PassedTo.source {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {caller : StrandId}
    {h : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    {entry : SourcePt} {args : List (String × Held)} {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {inputs : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {values : SValuation → Prop} (declarations : DeclarationsAgree R src)
    (passed : PassedTo R src made earlier caller h strand store events c entry args st before info inputs a1 values)
    (source : R.InSource src entry) :
    ∃ g, entry = entryOf g ∧ Passed R src made earlier caller h strand store events c g args st before info inputs a1 values := by
  rcases passed.names with ⟨g, hg, rfl, same⟩ | ⟨offset, t, there, kind, _⟩
  · exact ⟨g, rfl, { toPassedTo := passed, mem := hg, callee := same.symm }⟩
  · obtain ⟨_, _, _, _, _, _, agrees⟩ := declarations _ _ _ there
    have none_ := (agrees.entered entry kind).2.2
    have some_ : ((R.source src).fn? entry.fn).isSome = true := source
    rw [none_] at some_
    cases some_

/-- The names a row binds are distinct: a source body's by the node it enters,
and a library definition's by its declaration. -/
theorem row_distinct {w : Witness R} {permits : HostPermits} {made : Machine SourcePt}
    (h : RunsAt w permits src env entryStart received made)
    (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (described : R.Described src env entryStart (made :: earlier)) {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src entryStart received) made s st0 f callers store events c)
    {entry : SourcePt} {args : List (String × Held)} (enters : Entering c entry args)
    (stands : R.InSource src f.point) : (args.map (·.1)).Nodup := by
  by_cases source : R.InSource src entry
  · obtain ⟨_, _, _, real⟩ := row.realized h
    exact entering_distinct h.source.1.2.2.2.2.2.2.2.2.1 enters real
  · obtain ⟨_, _, _, state⟩ := ready_state h.static covered described row.ready stands
    exact supplied_distinct h.accepts h.reads h.declarations (Others.ready_plain h row.ready)
      state row.ran enters source

/-- What a step gives the activation it begins: its caller's row passes it what
`PassedTo` says, and binds its arguments over the row's store (`Bound`).
`stands` says that a row which calls or starts is one of the source. -/
theorem began_with {w : Witness R} {permits : HostPermits} {m made : Machine SourcePt}
    (h : LandsAt w permits src env entryStart received m) (covered : StepStaysCovered) {earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m (made :: earlier))
    (calls : CallsTake R src env entryStart made earlier)
    (stands : ∀ {s st g callers store events c entry args},
      RanRow (R.started src entryStart received) made s st g callers store events c → Entering c entry args →
        R.InSource src g.point) {s : StrandId} {f : Frame SourcePt}
    (began : Began (R.started src entryStart received) made m s f) :
    ∃ caller g st0 store events c args st before info inputs a1 values, Bound m store f.act args ∧
      PassedTo R src made earlier caller g st0 store events c f.point args st before info inputs a1 values := by
  have runs := h.earlier so.execution (List.suffix_refl _)
  have described : R.Described src env entryStart (made :: earlier) := so.before _ (List.suffix_refl _)
  have bounds := (PlaceFrame.reached runs.reaches).2.2
  cases began with
  | call row stored valid =>
    have bound := row_bound runs row
      (row_distinct runs covered described row (.inl ⟨_, _, rfl⟩) (stands row (.inl ⟨_, _, rfl⟩)))
      (fun mem => Nat.lt_irrefl _ (bounds.number _ mem)) stored valid
    obtain ⟨st, before, info, inputs, a1, values, passed⟩ :=
      row_passes runs covered described calls row (.inl ⟨_, _, rfl⟩) (stands row (.inl ⟨_, _, rfl⟩))
    exact ⟨_, _, _, _, _, _, _, st, before, info, inputs, a1, values, bound, passed⟩
  | start row stored valid =>
    have bound := row_bound runs row
      (row_distinct runs covered described row (.inr (.inl ⟨_, _, _, rfl⟩)) (stands row (.inr (.inl ⟨_, _, _, rfl⟩))))
      (fun mem => Nat.lt_irrefl _ (bounds.child _ _ mem)) stored valid
    obtain ⟨st, before, info, inputs, a1, values, passed⟩ :=
      row_passes runs covered described calls row (.inr (.inl ⟨_, _, _, rfl⟩)) (stands row (.inr (.inl ⟨_, _, _, rfl⟩)))
    exact ⟨_, _, _, _, _, _, _, st, before, info, inputs, a1, values, bound, passed⟩

end Source

end Kernel.DescribeProof.EntryRows
