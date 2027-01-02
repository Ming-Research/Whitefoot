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

/-- The return field for this function's row. The comparison at the cut is for
any covered argument valuation. The acts after the call are supported from each
result the return admits, since each is a start of a transfer. -/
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
      ∀ alive, Lasting (knownOf R src fn) (UsedIn R src fn.name) alive a2 →
        ∀ u params result view, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
          ReturnAdmits (st.applyAll pre) info post args a1 a2 params result view →
          ReturnCuts body.row alive (st.applyAll pre) info u a1 a2 ∧
          ActsSupport body.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
            (FromCall (st.applyAll pre) info a1 a2 result.held args) := by
  have trace := walk.traced
  obtain ⟨_, v, _, input, _⟩ := know.covered _ _ _ (return_run (traced_run trace) returned)
  cases returned with
  | mk _ _ pre post info original _ _ _ _ _ _ _ params result view into at_ taken ret entry posts invs rest _ =>
    have eq : original = st := Option.some.inj (at_.symm.trans state)
    subst original
    obtain ⟨support, _, earlier, across, since, argsRow, selected⟩ :=
      return_transfers know accepts ends entries filled row member startRow cuts.kept
        trace sub name ended into state taken ret entry posts invs rest ⟨v, input⟩
    refine ⟨earlier, across, since, ?_⟩
    intro pre' info' post' listed
    rw [into] at listed
    cases listed
    obtain ⟨_, formed, call⟩ := call_transfer accepts know.reads into state
    refine ⟨support, ?_⟩
    intro alive lasts u params' result' view' given cov admits
    constructor
    · have source := steps.traced know trace sub name ((lasts.back across).back earlier)
      have values := support.apply know.laws (know.states _ _ state) formed taken (source st state)
      have cut := argsRow.returned know.laws selected call cov (ret u given cov).1 (values u given cov)
        (cuts.returned _ _ _ _ sub trace name q a1 args a2 ended pre post info st into state taken
          alive lasts values params result view ret u given cov)
      exact ⟨cut.apart, fun r d h old new ty formal tracked cap root typed ver diff => by
        obtain ⟨there, paths⟩ := cut.changed r d h old new ty formal tracked cap root typed ver diff
        refine ⟨there, fun w value p path => ?_⟩
        have kept := paths w value p path
        exact ⟨kept.physical, kept.replacement⟩, cut.window⟩
    · obtain ⟨b', out', taken', some_⟩ := admits.rest
      exact (return_transfers know accepts ends entries filled row member startRow cuts.kept
        trace sub name ended into state taken admits.call admits.entry admits.posts admits.invs taken' some_).2.1

#print axioms walked_return
#print axioms onWay_acts
#print axioms onWay_header

end Kernel.StateProof
