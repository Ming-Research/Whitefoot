module

public import Whitefoot.DescribeProof.CalmRows
public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Scopes
public import Whitefoot.DescribeProof.PassedStore
public import Whitefoot.DescribeProof.RangeOrigins
public import Whitefoot.OwnProofs.ExitHoldBase

/-!
# Each row that enters a function passes live references of their types (part L8, #2162)

The names and types of what a row binds, and that it writes nothing below a
passed reference once the arguments are evaluated, are `passed_entry` and
`passed_store`. That the reference is live is `PassedLive.passed_live`, whose
conditions on the bindings moved among the arguments come from the completed row:

- a moved binding is the function's own, by the name the argument has in scope
  (`call_by`), and the row consumes it, so its store has no value there
  (`OwedMoves.owed_gone`);
- what the reference selects, each key set it depends on, and the binding its
  range's base lies in have values in that store, so none lies in a moved
  binding (`empty_spares`, `Spared`);
- a moved binding is declared an owner, so it held no reference.

An empty range selects no place, and its base is compared by itself.
-/

@[expose] public section


namespace Kernel.DescribeProof

namespace EntryCalls

open CallEdges SourceStarts MovedRows FormsProof
open _root_.Kernel.DescribeProof.Formed (edge_from same_of_nodup_map)

section Source

variable {R : Reader} {src : SourceProgram}

theorem held_own (m : PartMove) (pos : SPos) : ScopeOwn (m.names pos) := by
  intro e mem
  obtain ⟨⟨x, _⟩, _, rfl⟩ := List.mem_map.1 mem
  exact own_binder x pos

theorem rowNames_own {f : SourceFn} (own : NamesOwn f.params) (pos : SPos) (s0 : Tree) :
    ScopeOwn (rowNames f pos s0) := by
  unfold rowNames
  split
  · exact scopeAt_own own pos
  · exact scope_append (held_own _ pos) (scopeAt_own own pos)

theorem stageNames_own {f : SourceFn} (own : NamesOwn f.params) (pos : SPos) (es : List Tree) (i : Nat) :
    ScopeOwn (stageNames (scopeAt f pos) pos es i) := by
  unfold stageNames
  split
  · exact scopeAt_own own pos
  · exact scope_append (held_own _ pos) (scopeAt_own own pos)

/-- The listed call at a row that calls a function is a continuation's, and its
acts evaluate the arguments in a scope of the function's own names. -/
theorem call_by (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) {s0 : Tree}
    (stands : stmtAt f.body p.pos = some s0) {e : Tree} {entry : SourcePt}
    {args : List (String × Held)} (enters : Enters (R.params src) (R.source src) f.name false e entry args)
    (placed : Placed (R.params src) (R.source src) f p s0 e)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) :
    (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∧
      ∃ names dc, ScopeOwn names ∧ GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) f p.pos)
        (R.stateParams src) dc before info := by
  have own : NamesOwn f.params := params_own reads hf
  obtain ⟨name, names, _⟩ := enters.names
  rcases placed with placed | ⟨_, _, _, stage, _⟩
  · obtain ⟨_, _, _, ⟨dc, q, after, into, _, given⟩ | ⟨_, _, _, _, spawned⟩⟩ :=
      placed_listed reads caller hf named stands placed listed (by rw [SPt.of_plain caller]; exact named)
        (by rw [SPt.of_plain caller])
    · exact ⟨⟨q, after, into⟩, _, dc, rowNames_own own _ _, given⟩
    · cases (names_started names spawned).1
  · obtain ⟨g, hg, ed, mem, lies, kind⟩ := owed_edge reads listed
    obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from mem
    rw [SPt.of_plain caller, SPt.of_plain edgeCaller] at lies
    have point : p = ed.src := point_ext (congrArg SPt.fn lies) (congrArg SPt.pos lies)
      (congrArg SPt.phase lies) (caller.trans edgeCaller.symm)
    subst p
    obtain rfl : g = f := same_of_nodup_map reads.functionKeys g hg f hf (edgeFn.symm.trans named)
    obtain ⟨none_, call, _⟩ := symEdges_stage stands stage here
    rcases kind with ⟨into, _, acts, c, called, eq⟩ | ⟨_, started⟩
    · obtain ⟨_, dc, _, _, given⟩ := call c called
      rw [← acts, ← eq] at given
      exact ⟨into, _, dc, stageNames_own own _ _ _, given⟩
    · rw [none_] at started
      cases started

/-- What goes on by a call's return is among the continuations the code lists. -/
theorem continuation_member (accepts : R.Accepts src) (reads : R.Reads src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    (p, before, info) ∈ (R.symbolic src).continuations := by
  have mem := into_mem into fun _ _ is => nomatch is
  have reached : q ∈ topo (R.symbolic src).table :=
    (Formed.topo_spec _ (Formed.table_nodup R src reads)).2.2.2 _ mem fun d hd =>
      Formed.table_fed R src accepts reads _ mem d hd
  refine List.mem_filterMap.2 ⟨q, reached, ?_⟩
  rw [into]

/-- The same of a completed row. -/
theorem call_given (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (calls : ¬ NoCall ctl)
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] =
      .ok store' events ctl)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) :
    (SPt.of p, before, info) ∈ (R.symbolic src).continuations ∧ ∃ f ∈ (R.source src).fns, p.fn = f.name ∧
      ∃ names dc, ScopeOwn names ∧ GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) f p.pos)
        (R.stateParams src) dc before info := by
  obtain ⟨f, hf, named, s0, stands, fired⟩ := row_fired accepts reads caller state ran
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have placed : (∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) ∧
      ∃ names dc, ScopeOwn names ∧ GivenBy (R.params src) (R.source src) names (referentPlaceAt f p.pos)
        (R.stateParams src) dc before info := by
    cases ctl with
    | call =>
      obtain ⟨e, enters, placed⟩ := fired
      exact call_by reads caller hf named stands enters placed listed
    | tail =>
      obtain ⟨_, s, e, rowed, kind, at_, transfers⟩ := fired
      obtain ⟨_, into, dc, given⟩ := transfer_listed reads caller hf named stands rowed kind at_ transfers listed
      exact ⟨into, _, dc, rowNames_own (params_own reads hf) _ _, given⟩
    | _ => exact (calls True.intro).elim
  obtain ⟨⟨q, after, into⟩, given⟩ := placed
  refine ⟨?_, f, hf, named, given⟩
  have mem := into_mem into fun _ _ is => nomatch is
  have reached : q ∈ topo (R.symbolic src).table :=
    (Formed.topo_spec _ (Formed.table_nodup R src reads)).2.2.2 _ mem fun d hd =>
      Formed.table_fed R src accepts reads _ mem d hd
  refine List.mem_filterMap.2 ⟨q, reached, ?_⟩
  rw [into]
=======
  obtain ⟨e, enters, placed⟩ := fired
  obtain ⟨⟨q, after, into⟩, given⟩ := call_by reads caller hf named stands enters placed listed
  exact ⟨continuation_member accepts reads into, f, hf, named, given⟩
>>>>>>> de7dcff8b2

end Source

end EntryCalls

open StateProof StateProof.Extend

/-! ## A reference the evaluated arguments pass -/

section Passed

variable {R : Reader} {src : SourceProgram}

/-- A binding that is empty in a store where all a reference selects and depends
on has values ends nothing of it, consumed. -/
theorem empty_spares {store : Store} {rt : Root → Option R.BodyTy} {t : R.BodyTy} {u : Held} {act : ActId} {y : String}
    (fit : ReferenceAt (R.cells src) store rt t u) (targets : u.targets = some (heldPlaces u))
    (selectors : selectorRootsLive store u = true)
    (based : ∀ b, u.base = some b → ∀ y, b.toPlace.root = .binding act y → store.root? (.binding act y) ≠ none)
    (none_ : store.root? (.binding act y) = none) : u.endedBy (.consume (Place.binding act y)) = false := by
  refine unrooted_spares (fun q within root => ?_) selectors none_
  rcases within with mem | ⟨b, hb, rfl⟩
  · rw [targets] at mem
    obtain ⟨_, there⟩ := CallWrites.occupied_of fit targets q mem
    have empty : store.get? q = none := FrameStep.get?_of_root?_none (by rw [root]; exact none_)
    rw [empty] at there
    cases there
  · exact based b hb y root none_

/-- A reference a listed call is passed is live once its arguments are evaluated,
where no binding they move ends it (`clear`) and none of those held a reference
(`owners`). -/
theorem passed_spared (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {pt : SourcePt} (caller : pt.caller = none) {act : ActId} {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of pt) = some st) {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (member : (SPt.of pt, before, info) ∈ (R.symbolic src).continuations)
    (transfer : (SPt.of pt, some st, before) ∈ (R.symbolic src).transfers (R.derives src))
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (named : pt.fn = g.name) {names : List (String × String)}
    {dc : DeclaredCall (R.setting src)} (own : FormsProof.ScopeOwn names)
    (givenBy : CallEdges.GivenBy (R.params src) (R.source src) names (selectedReferent ((R.params src).storage (R.source src)) g pt.pos) (R.stateParams src) dc
      before info)
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st before a a1 inputs values)
    (placed : ∀ y p, referentBinding y = none → a.place y = some p → p = Place.binding act y)
    {v : SValuation} (holds : values v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {x r : String} {u : Held} {ty rty : (R.setting src).Ty} (ref : (x, r) ∈ info.refs)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some u)
    (isRef : u.targets.isSome = true) (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty)
    (clear : ∀ y, MovedRows.MovedAmong y before → u.endedBy (.consume (Place.binding act y)) = false)
    (owners : ∀ y, MovedRows.MovedAmong y before → ∀ held, a.store.get? (Place.binding act y) = some held →
      held.targets = none) :
    LiveReference st a inputs before a1 values v r ∧ Formed.ArgumentActs before ∧ PassedLive.Spared u a before := by
  -- the state the arguments are evaluated in
  have codeFormed := acceptedCodeFormed R src accepts reads
  have wellFormed := Formed.accepted_wellFormed R src accepts reads laws
  have wf : WF st := wellFormed_iff.1 (wellFormed _ _ state)
  have formed : st.actsFormed before = true := transfers_formed R src accepts reads _ _ _ transfer
  obtain ⟨evals, gives⟩ := CallEdges.Given.evaluated ⟨_, _, _, _, dc, givenBy⟩
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hg
  have fn_ : (SPt.of pt).fn = g.name := by rw [SPt.of_plain caller]; exact named
  have rooted := fun first rest eq =>
    RootTypes.sourceRootsTyped R src accepts reads laws g hg rootTy pageTy map.pages map.given _ st before first rest
      transfer fn_ eq
  have ranges : PassedLive.RangeParents st before :=
    PassedLive.ranges_from laws wf formed taken ⟨v, holds⟩ givenBy.2.2.2 fun first rest _ _ _ eq known root =>
      PassedLive.known_refers accepts reads hg map.toMapGiven (rooted first _ eq) (by
        simpa only [selectedReferent, Option.isSome_map] using known) root
  -- a reference is read of a binding of the function's own
  have readOwn : ∀ y, Act.read r y [] ∈ before → referentBinding y = none := by
    intro y mem
    obtain ⟨first, rest, eq⟩ := List.append_of_mem mem
    have formed' := formed
    rw [eq] at formed'
    obtain ⟨t, root, value⟩ := PassedLive.read_typed laws wf formed'
    rw [← eq] at value
    have same : ty = t := Option.some.inj (type.symm.trans value)
    subst same
    exact PassedLive.reading_own accepts reads laws hg (rooted first _ eq) named caller state
      (PassedLive.root_before laws wf (RootTypes.formed_append formed').1 fun a mem => evals a (by rw [eq]; simp [mem]))
      root referent
  -- so is a binding the arguments move
  have movedOwn : ∀ y, MovedRows.MovedAmong y before → referentBinding y = none := by
    intro y moved
    obtain ⟨_, _, moves⟩ := givenBy.2.2.1 y moved
    obtain ⟨_, inScope⟩ := moves.1.2.2.1
    exact (own _ (StateProof.mem_of_lookup _ inScope)).1
  have spare : PassedLive.Spared u a before := by
    intro y ver p mem at_
    have moved : MovedRows.MovedAmong y before := ⟨ver, mem⟩
    obtain rfl := placed y p (movedOwn y moved) at_
    exact clear y moved
  refine ⟨PassedLive.passed_live laws wf formed evals (PassedLive.continuation_kept accepts reads member state) ranges
    taken (gives x r ref) holds covers content isRef type referent
    (fun y mem => (FormsProof.states_referents laws codeFormed wellFormed _ _ state).own (readOwn y mem)) spare ?_ ?_,
    evals, spare⟩
  · intro y ver p mem at_
    exact (congrArg Place.path (placed y p (movedOwn y ⟨ver, mem⟩) at_)).trans rfl
  · intro y ver p z q mem at_ read at' stored same
    have moved : MovedRows.MovedAmong y before := ⟨ver, mem⟩
    obtain rfl := placed y p (movedOwn y moved) at_
    obtain rfl := placed z q (readOwn z read) at'
    obtain rfl : y = z := (Root.binding.inj same).2
    rw [owners y moved u stored] at isRef
    cases isRef

end Passed

/-! ## A row that enters a function -/

/-- A row that enters a function passes references that are live, hold what
the callee's entry observes, and were not written since. It takes the steps that led to
the row's machine, and that the row was executed as its node has it. -/
theorem passes_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    (h : RunsAt w permits src env start received m) (prior : List (Machine SourcePt)) : RowPassesArguments R src env start m prior := by
  intro _ s f strand ready found st before info inputs state listed _ store events c entry args ran enters a1 values given
  have caller := Others.ready_plain h ready
  have act : f.readAct = f.act := Others.read_ready h.toLandsAt ready
  refine ⟨(EntryRows.passed_entry h ready found state listed ran enters).1, ?_⟩
  intro v holds covers x r u ty rty ref content type referent
  obtain ⟨targets, selectors, kept, owners, based, _, _, _, _, _, ⟨_, fit⟩, capture⟩ :=
    EntryRows.passed_store h ready found state listed ran enters given holds covers ref content type referent
  refine ⟨?_, capture, kept⟩
  obtain ⟨_, _, isRef, control⟩ :=
    reference_call ran enters.passes given (EntryRows.owed_formed h.accepts listed state) holds covers ref content type
  have calls : ¬ MovedRows.NoCall c := by
    rcases control with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun no => no
  have begins : ¬ BeginsNone 0 c := by
    rcases control with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun no => no
  have ran' := EntryRows.source_begins caller begins ran
  obtain ⟨member, g, hg, named, names, dc, own, givenBy⟩ :=
    EntryCalls.call_given h.accepts h.reads caller state calls ran' listed
  have redirect : strand.reach.redirect = [] := Hold.reach_redirect_nil strand
    ((reached_strands h.source.1 h.source.2.2.1).2.2 strand (List.mem_of_find?_eq_some found)).redirect
  refine (passed_spared h.accepts h.reads h.laws caller state member
    (EntryRows.owed_transfer h.reads listed state) hg named own givenBy given.1 (act := f.act) ?_ holds covers
    (StateProof.mem_of_lookup _ ref) content isRef type referent ?_ ?_).1
  · intro y p none_ at_
    rw [← act]
    exact Option.some.inj (at_.symm.trans (FormsProof.reading_place none_))
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have gone : ∀ y, MovedRows.MovedAmong y before → store.root? (.binding f.act y) = none := fun y moved =>
    OwedMoves.owed_gone h.reads caller listed moved redirect calls ran'
  have spare : PassedLive.Spared u (R.reading src m prior s f) before := by
    intro y ver p mem at_
    have moved : MovedRows.MovedAmong y before := ⟨ver, mem⟩
    obtain rfl := placed y p (movedOwn y moved) at_
    have none_ := gone y moved
    have empty : ∀ q : Place, (Place.binding f.act y).covers q = true → store.get? q = none := fun q cover =>
      FrameStep.get?_of_root?_none (by rw [(ov_covers_iff.1 cover).1]; exact none_)
    refine Bool.eq_false_iff.2 fun ends => ?_
    unfold Held.endedBy at ends
    rw [targets] at ends
    rcases Bool.or_eq_true_iff.1 ends with ends | ends
    · obtain ⟨q, hq, cover⟩ := List.any_eq_true.1 ends
      obtain ⟨_, there⟩ := CallWrites.occupied_of fit targets q hq
      rw [empty q cover] at there
      cases there
    · have ends : (u.base.toList.map (·.toPlace) ++ u.selectors).any
          (fun q => (Place.binding f.act y).covers q) = true := ends
      obtain ⟨q, hq, cover⟩ := List.any_eq_true.1 ends
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
        exact based b (Option.mem_toList.1 hb) y (ov_covers_iff.1 cover).1 none_
      · have live : selectorBacked (store.get? q) = true := List.all_eq_true.1
          (show (u.selectors.all fun q => selectorBacked (store.get? q)) = true from selectors) q hq
        rw [empty q cover] at live
        exact absurd (show false = true from live) Bool.false_ne_true
  refine PassedLive.passed_live h.laws wf formed evals
    (PassedLive.continuation_kept h.accepts h.reads member state) ranges given.1
    (gives x r (StateProof.mem_of_lookup _ ref)) holds covers content isRef type referent
    (fun y mem => (FormsProof.states_referents h.laws codeFormed wellFormed _ _ state).own (readOwn y mem)) spare ?_ ?_
  · intro y ver p mem at_
    exact (congrArg Place.path (placed y p (movedOwn y ⟨ver, mem⟩) at_)).trans rfl
  · intro y ver p z q mem at_ read at' stored same
    have moved : MovedRows.MovedAmong y before := ⟨ver, mem⟩
    obtain rfl := placed y p (movedOwn y moved) at_
    obtain rfl := placed z q (readOwn z read) at'
    obtain rfl : y = z := (Root.binding.inj same).2
    obtain ⟨a, hm, take, lies⟩ := OwedMoves.owed_consumes h.reads caller listed moved calls ran'
    have none_ := owners y ⟨a, hm, take, by simpa [redirect, Place.redirectBy] using lies⟩ u stored
    rw [none_] at isRef
    cases isRef
=======
  · exact fun y moved => empty_spares fit targets selectors based
      (OwedMoves.owed_gone h.reads caller listed moved redirect ran')
  · intro y moved held stored
    obtain ⟨a, hm, take, lies⟩ := OwedMoves.owed_consumes h.reads caller listed moved ran'
    exact owners y
      ⟨a, hm, take, by simpa [redirect, Place.redirectBy] using lies⟩ held stored
>>>>>>> de7dcff8b2

/-- The same of every row of a run. -/
theorem _root_.Kernel.rowsPassArguments : RowsPassArguments := by
  intro _ _ _ _ _ R w permits src env start received h free m prior so
  exact passes_at (h.runsAt free (newest_reached so.execution)) prior

end Kernel.DescribeProof
