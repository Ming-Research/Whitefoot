module

public import Whitefoot.DescribeProof.ReferentVersions.Occupied
public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.SafetyProof.WalkPath

/-! # Transfer evidence before reaching a header or invariant

The source run already has coverage. Its acts supply an output valuation
even when there is no run yet at the destination. A back edge uses the
entering passage on that same source trace. -/

@[expose] public section


namespace Kernel.StateProof

open DescribeProof DescribeProof.FormalsApart ReferentVersions

variable {R : Reader} {src : SourceProgram} {s : StrandId} {act : ActId}
  {m : Machine SourcePt} {xs history : List (Machine SourcePt)} {f : Frame SourcePt}
  {p q : SPt} {st : State (R.setting src)} {a mid b : ArrivalAt (R.setting src)}
  {before out after : SValuation → Prop} {acts : List (Act (R.setting src))}
  {t : FormalTracking}

/-- No destination run is required for the two conclusions of
EdgeSupport.acts. The source valuation witnesses nonemptiness only. -/
theorem onWay_acts (know : RunsKnown R src) (accepts : R.Accepts src)
    (sub : m :: xs <:+ history) (same : f.readAct = act)
    (steps : TraceCases R src s act p.fn t.row t.known t.used history)
    (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a mid before out)
    (goes : FormsProof.Arriving (R.symbolic src) (R.derives src) p acts st mid out q b after)
    (way : R.OnTheWay src m xs s f p a before q b after) :
    ActsSupport t.row act st acts a before ∧ t.before a mid := by
  subst act
  obtain ⟨initial, v, found, input, cover⟩ := know.covered _ _ _ (traced_run way.1)
  have eq : initial = st := Option.some.inj (found.symm.trans state)
  subst initial
  have formed := transfers_formed R src accepts know.reads _ _ _ (goes_listed know.reads state goes)
  obtain ⟨w, given, _⟩ := acts_inputs know.laws taken (know.states _ _ state) formed input cover
  exact (steps.acts _ _ _ _ sub way.1 rfl st state acts mid out taken ⟨w, given⟩ q b after goes).2

/-- Both kinds of header input use the next states in code order.
The comparison at the cut is for the requested valuation, even if the
source run was covered by another one. -/
theorem onWay_header (know : RunsKnown R src) (sub : m :: xs <:+ history) (same : f.readAct = act)
    (steps : TraceCases R src s act p.fn t.row t.known t.used history)
    (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a mid before out)
    {e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (enter : R.stateAt src e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    (way : R.OnTheWay src m xs s f p a before q mid
      (FromHeader (est.applyAll eacts) (st.applyAll acts) h mid out))
    {u : SValuation} (given : out u) (cover : CoversUnder (R.setting src) (st.applyAll acts) mid u) :
    HeaderCuts t.row (t.live mid) (est.applyAll eacts) (st.applyAll acts) h
      (headerInputs (R.symbolic src) (R.derives src) q) mid u := by
  subst act
  obtain ⟨L, over⟩ := traced_over way.1
  have all := steps.over know over sub rfl
  obtain ⟨passed, facts⟩ := steps.header L _ _ _ _ sub over rfl st state acts mid out taken q e eacts h est
    into enter edge
  have lasts : Lasting t.known t.used (t.live mid) mid := fun _ d live => live.2 d
  have goes : FormsProof.Arriving (R.symbolic src) (R.derives src) p acts st mid out q mid
      (FromHeader (est.applyAll eacts) (st.applyAll acts) h mid out) := by
    rcases edge with eq | next
    · cases eq
      cases Option.some.inj (enter.symm.trans state)
      exact .headerEnter h into
    · exact .headerNext e eacts h est into next enter
  obtain ⟨formed, support, back⟩ := steps.acts _ _ _ _ sub way.1 rfl st state acts mid out taken ⟨u, given⟩ q _ _ goes
  have values := support.apply know.laws (know.states _ _ state) formed taken
    ((all _ over.newest).values _ (lasts.back back) st state)
  exact facts _ lasts values u given cover fun next =>
    steps.enteredWith know.laws know.states all into enter lasts (passed next u given cover)

/-- A continuation can be checked even for a different proposed result.
Use the actual call for reference validity and the requested input
predicate at each write. No valuation has to exist for that predicate. -/
theorem return_occupancy {fn : SourceFn}
    (know : RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (keep : HeldReferences.ReturnsKeep R src (m :: xs))
    (sources : HeldReferences.ArgumentsHeld R src (m :: xs))
    (validity : HeldReferences.ReturningValidity R src (m :: xs))
    (resume : HeldReferences.ReturningEmptyTags R src (m :: xs))
    (member : fn ∈ (R.source src).fns) (name : p.fn = fn.name)
    (trace : R.Traced src s act (m :: xs) p a before)
    (points : HeldReferences.HoldsInState R src (HeldReferences.AtPoint True) p a before)
    (state : R.stateAt src p = some st) {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (returned : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after)
    (ended : R.CallEnded src s act (m :: xs) p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : SymCode.into (R.symbolic src) q = .continuation p pre info post) (value : Held) :
    FillsAt (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 value args) := by
  cases returned with
  | mk _ _ _ _ _ original _ _ _ _ _ _ _ params result view into at_ taken ret _ _ _ _ _ =>
    have eq : original = st := Option.some.inj (at_.symm.trans state)
    subst original
    rw [listed] at into
    cases into
    have initial := HeldReferences.Ordinary.continuation_points know accepts plain
      (fun _ => HeldReferences.typed_steps know accepts) keep sources validity resume trace ended listed state
      taken ret value points
    obtain ⟨_, ok, call⟩ := call_transfer accepts know.reads listed state
    have grown := (Identities.acts_ok know.laws _ _ (know.states _ _ state) ok).2
    have well := ((transfersExtend _ (R.derives src) know.laws).2.2.2.2.1 _ _ grown call).2
    have edge := post_listed listed state
    intro left action right splitAt writes c d inputs prefixTaken x batch present fresh cover one
    rw [splitAt] at edge
    have names := listed_names accepts know.reads know.laws member name edge action
      (List.mem_append_right _ List.mem_cons_self)
    cases action with
    | write root path wk ver =>
      exact ⟨names.2, write_beside accepts know.reads know.laws member name edge names.1⟩
    | through ref path wk ver =>
      exact ⟨names, HeldReferences.prefix_filled know accepts plain edge well initial prefixTaken present fresh cover one⟩
    | _ => cases writes

/-- The compatible return fixes the three segments and gives the cuts
at every covered argument valuation. These cuts do not mention a result.
The continuation does, so retain its actual value and expose exactly the
write obligation for other values. -/
theorem walked_return {w : Witness R} {env : Env} {start : EntryStart}
    {fn : SourceFn} {body : Body R.BodyTy} {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (know : RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) (filled : ThroughWritesFilled R src env start n later)
    (row : FnRow R w src fn body) (member : fn ∈ (R.source src).fns) (name : p.fn = fn.name)
    (startRow : RowStart (knownOf R src fn) body act st a)
    (steps : TraceCases R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs))
    (cuts : RunCuts R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs))
    (sub : n :: later <:+ m :: xs) (walk : R.Walked src s act (n :: later) p a before)
    (state : R.stateAt src p = some st) {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (returned : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after)
    (ended : R.CallEnded src s act (n :: later) p q a a1 args a2) :
    Back (knownOf R src fn) (UsedIn R src fn.name) a a1 ∧
    Back (knownOf R src fn) (UsedIn R src fn.name) a1 a2 ∧
    Back (knownOf R src fn) (UsedIn R src fn.name) a2 b ∧
    ∀ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsSupport body.row act st pre a before ∧
      (∀ alive, Lasting (knownOf R src fn) (UsedIn R src fn.name) alive a2 →
        ∀ u, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
          ReturnCuts body.row alive (st.applyAll pre) info u a1 a2) ∧
      ∃ actual : Held, ∀ result : Held,
        (result = actual ∨ FillsAt (callContinuation (R.setting src) (st.applyAll pre) info) post a2
          (FromCall (st.applyAll pre) info a1 a2 result args)) →
        ActsSupport body.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
          (FromCall (st.applyAll pre) info a1 a2 result args) := by
  have trace := walk.traced
  obtain ⟨_, v, _, input, _⟩ := know.covered _ _ _ (return_run (traced_run trace) returned)
  cases returned with
  | mk _ _ pre post info original _ _ _ _ _ _ _ params result view into at_ taken ret entry posts invs rest _ =>
    have eq : original = st := Option.some.inj (at_.symm.trans state)
    subst original
    obtain ⟨support, continuation, earlier, across, since, argsRow, selected⟩ :=
      return_transfers know accepts ends entries filled row member startRow cuts.kept
        trace sub name ended into state taken ret entry posts invs rest ⟨v, input⟩
    refine ⟨earlier, across, since, ?_⟩
    intro pre' info' post' listed
    rw [into] at listed
    cases listed
    obtain ⟨_, formed, call⟩ := call_transfer accepts know.reads into state
    refine ⟨support, ?_, result.held, ?_⟩
    · intro alive lasts u given cov
      have source := steps.traced know trace sub name ((lasts.back across).back earlier)
      have values := support.apply know.laws (know.states _ _ state) formed taken (source st state)
      have cut := argsRow.returned know.laws selected call cov (ret u given cov).1 (values u given cov)
        (cuts.returned _ _ _ _ sub trace name q a1 args a2 ended pre post info st into state taken
          alive lasts values params result view ret u given cov)
      exact ⟨cut.apart, fun r d h old new ty formal tracked cap root typed ver diff => by
        obtain ⟨there, paths⟩ := cut.changed r d h old new ty formal tracked cap root typed ver diff
        refine ⟨there, fun w value p path => ?_⟩
        have kept := paths w value p path
        exact ⟨kept.physical, kept.replacement⟩, cut.window⟩
    · rintro value (rfl | fills)
      · exact continuation
      obtain ⟨_, ⟨first, holds, cover, _⟩, _⟩ := (unplaced_kept rest ⟨v, input⟩).1
      obtain ⟨kept, place, _⟩ : a1.sameBut a2 := (ret first holds cover).1.1
      have edge := post_listed into state
      refine (argsRow.called know.laws call kept place).support know.laws
        (transfers_formed R src accepts know.reads _ _ _ edge) ?_ fills
      intro left right eq
      rw [eq] at edge
      exact ⟨(known_along_source accepts know.reads know.laws member edge name).2,
        row.selected_of_regions accepts know.reads know.laws ends entries member edge name⟩

/-- The return field for this function's tracking data, including
every result admitted by the query. The restrictions on reference
formation enter only through the current occupancy proof. -/
theorem walked_return_of_points {w : Witness R} {env : Env} {start : EntryStart}
    {fn : SourceFn} {body : Body R.BodyTy} {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (know : RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) (filled : ThroughWritesFilled R src env start n later)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (keep : HeldReferences.ReturnsKeep R src (n :: later))
    (sources : HeldReferences.ArgumentsHeld R src (n :: later))
    (validity : HeldReferences.ReturningValidity R src (n :: later))
    (resume : HeldReferences.ReturningEmptyTags R src (n :: later))
    (points : HeldReferences.HoldsInState R src (HeldReferences.AtPoint True) p a before)
    (row : FnRow R w src fn body) (member : fn ∈ (R.source src).fns) (name : p.fn = fn.name)
    (startRow : RowStart (knownOf R src fn) body act st a)
    (steps : TraceCases R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs))
    (cuts : RunCuts R src s act fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (m :: xs))
    (sub : n :: later <:+ m :: xs) (walk : R.Walked src s act (n :: later) p a before)
    (state : R.stateAt src p = some st) {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (returned : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after)
    (ended : R.CallEnded src s act (n :: later) p q a a1 args a2) :
    let track : FormalTracking := ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩
    track.before a a1 ∧ track.before a1 a2 ∧ track.before a2 b ∧
    ∀ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsSupport track.row act st pre a before ∧
      ∀ u params result view, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
        CallReturned (R.setting src) (st.applyAll pre) info u a1 { a2 with history := view } params result →
        ReturnCuts track.row (track.live a2) (st.applyAll pre) info u a1 a2 ∧
        ActsSupport track.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
          (FromCall (st.applyAll pre) info a1 a2 result.held args) := by
  obtain ⟨earlier, across, since, transfers⟩ := walked_return know accepts ends entries filled row member name
    startRow steps cuts sub walk state returned ended
  refine ⟨earlier, across, since, ?_⟩
  intro pre info post into
  obtain ⟨support, compare, _, continuation⟩ := transfers pre info post into
  refine ⟨support, ?_⟩
  intro u params result _ given cover _
  let t : FormalTracking := ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩
  have lasts : Lasting t.known t.used (t.live a2) a2 := fun _ d live => live.2 d
  refine ⟨compare _ lasts u given cover, continuation result.held (.inr ?_)⟩
  exact return_occupancy know accepts plain keep sources validity resume member name walk.traced points
    state returned ended into result.held

#print axioms walked_return_of_points
#print axioms walked_return
#print axioms onWay_acts
#print axioms onWay_header

end Kernel.StateProof
