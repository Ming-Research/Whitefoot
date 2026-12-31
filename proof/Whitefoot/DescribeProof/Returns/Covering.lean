module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.StateProof.Selections

/-!
# A covering write has the same symbolic root

The caller's row separates the written regions of distinct formal
parameters, even when their referents share a physical root. Use the
entries actually selected in the caller's machine, including reached
window slots that the caller does not observe individually.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof RootsMade FormalsApart OwnWriteApart StateProof.UnderRow CallWriteApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy} {st0 : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {held : SValuation → Prop} {v : SValuation}

theorem covering_root (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {start : SPt} (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0)
    (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (placed : RootsPlaced R src m prior s f a) (hv : held v)
    (cover : CoversUnder (R.setting src) (st0.applyAll before) a v)
    (rooted : (st0.applyAll before).formalsRooted = true)
    (auth : ∀ z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
      attributedWrite (st0.applyAll before) a z.1 z.2 = true) :
    ∀ x ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
      ∀ y ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
        y.2.covers x.2 = true → y.1 = x.1 := by
  letI := R.bodyTypes src
  obtain ⟨wf, _, sep, t, D, O, trail⟩ := trail_on K outside on ⟨v, hv⟩
  have source : ∀ z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
      ∀ d, (st0.applyAll before).formal? z.1 = some d →
        UnderRow.Placed fn.boundary o (w.callVal m f) m.store f.act d.parameter z.2 := by
    intro z hz d hd
    obtain ⟨ver, _, mem, hver, _, _⟩ := place_root K.premises.laws cover hz
    obtain ⟨_, _, _, _, _, hty, F, content, _⟩ := formal_at K on cover rooted mem hd (trail.at_ mem hd)
    refine placed_of_attributed (step := false) K.node.lawful K.node.cells trail.wrote F K.node.whole K.node.below
      trail.since hd hver hty ?_
    rw [attributed_at (a := a) (b := { a with store := t }) hd F.held F.held rfl rfl content]
    exact auth z hz
  intro x hx y hy over
  apply Classical.byContradiction
  intro ne
  obtain ⟨vx, px, mx, _, ax, rx⟩ := place_root K.premises.laws cover hx
  obtain ⟨vy, py, my, _, ay, ry⟩ := place_root K.premises.laws cover hy
  have eq : px.root = py.root := rx.symm.trans ((ov_covers_iff.mp over).1.trans ry)
  cases dx : (st0.applyAll before).formal? x.1 with
  | none =>
    have unknown := (Iterations.formal?_known wf x.1).symm.trans dx
    cases dy : (st0.applyAll before).formal? y.1 with
    | none =>
      have once := K.reach.calledOnce start before info after st0 a held into state on v hv cover x hx
      rw [rx] at once
      exact ordinary_apart K.reach outside placed ⟨vy, my⟩ ⟨vx, mx⟩ dy dx ne once ay ax eq.symm
    | some d =>
      exact sep.roots x.1 ⟨vx, mx⟩ unknown px ax y.1 ⟨vy, my⟩
        (by rw [← Iterations.formal?_known wf, dy]; rfl) py ay eq
  | some d =>
    cases dy : (st0.applyAll before).formal? y.1 with
    | none =>
      exact sep.roots y.1 ⟨vy, my⟩ ((Iterations.formal?_known wf y.1).symm.trans dy) py ay x.1 ⟨vx, mx⟩
        (by rw [← Iterations.formal?_known wf, dx]; rfl) px ax eq.symm
    | some e =>
      have different : e.parameter ≠ d.parameter := by
        intro same
        apply ne
        rw [sep.named y.1 e (by rw [← Iterations.formal?_known wf]; exact dy),
          sep.named x.1 d (by rw [← Iterations.formal?_known wf]; exact dx), same]
      obtain ⟨p, entry, cp⟩ := source y hy e dy
      obtain ⟨q, ⟨_, _, _, _, X, hc, res, nd, reached, root, now, mem⟩, cq⟩ := source x hx d dx
      have apart := (entry.away K.node.whole K.node.below different hc res nd reached root).1 X now q mem
      rw [overlaps_of_common (ov_covers_trans cp over) cq] at apart
      cases apart

/-- The views of chapters 7 and 9 at a call, on the edge that leads to where its
arguments are evaluated. -/
theorem facts_at_call_of_reach {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (reach : ParametersReachAtRows) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct ∧
      OnEdge R src made earlier s g [] (st.applyAll before) a1 args ∧
      ∃ i j body fn b n o rt, RowFacts R w permits src env entryStart received made earlier s g i j body fn b n o rt := by
  have soMade := soFar_before so row.before
  have runs := h.runsAt free (newest_reached soMade.execution)
  have noTail := EntryRows.noTransfer_before (h.lands free soMade.execution) covered soMade
  obtain ⟨i, j, body, fn, b, n, o, node⟩ := nodeRow_of runs (h.rowsApart free soMade.inOrder) row.ready
  obtain ⟨rt, reaches⟩ := reach R w permits src env entryStart received h free made earlier soMade s g row.ready
    i j node.node body fn b n o node.code node.view
  exact ⟨EntryRecords.reading_outside runs.toLandsAt noTail soMade.execution row.ready,
    ⟨st, R.reading src made earlier s g, before, [], inputs,
      by simpa using (call_formed h.accepts h.reads atArgs.into atArgs.state).2, rfl,
      .point st inputs atArgs.state ⟨_, atArgs.traced, .inl rfl⟩, atArgs.taken⟩,
    i, j, body, fn, b, n, o, rt, runs, (h.tries free).attempts,
      runsKnown covered acceptedCodeFormed h.static, node, reaches⟩

theorem facts_at_call {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct ∧
      OnEdge R src made earlier s g [] (st.applyAll before) a1 args ∧
      ∃ i j body fn b n o rt, RowFacts R w permits src env entryStart received made earlier s g i j body fn b n o rt :=
  facts_at_call_of_reach h (reach frames) covered free so row atArgs

/-- Specialize to the prefix that led to the argument evaluation. -/
theorem covering_at_call {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (hv : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (auth : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      attributedWrite (st.applyAll before) a1 z.1 z.2 = true) :
    ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∀ y ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1 := by
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ := facts_at_call h frames reach covered free so row atArgs
  exact covering_root K outside atArgs.into atArgs.state on (fun r => .inl (congrFun atArgs.place r)) hv cover
    (formed_roots (call_formed h.accepts h.reads atArgs.into atArgs.state).1) auth

end Kernel.DescribeProof.Returns
