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

/-- Of places written under roots of the caller (`RowWrite`), one that covers another
is written under the same root. -/
theorem covering_writes (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct) {S : State (R.setting src)}
    (on : OnEdge R src m prior s f [] S a held) (placed : RootsPlaced R src m prior s f a) (hv : held v)
    {ws : List (String × Place)} (good : ∀ z ∈ ws, RowWrite R w src m f fn.boundary o rt S a z)
    (once : ∀ x ∈ ws, ∀ y ∈ ws, S.formal? x.1 = none → S.formal? y.1 = none → y.1 ≠ x.1 →
      OpenedOnce S a x.2.root) :
    ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1 := by
  letI := R.bodyTypes src
  obtain ⟨wf, _, sep, _⟩ := trail_on K outside on ⟨v, hv⟩
  intro x hx y hy over
  apply Classical.byContradiction
  intro ne
  obtain ⟨⟨vx, px, mx, _, ax, rx⟩, underX⟩ := good x hx
  obtain ⟨⟨vy, py, my, _, ay, ry⟩, underY⟩ := good y hy
  have eq : px.root = py.root := rx.symm.trans ((ov_covers_iff.mp over).1.trans ry)
  cases dx : S.formal? x.1 with
  | none =>
    have unknown := (Iterations.formal?_known wf x.1).symm.trans dx
    cases dy : S.formal? y.1 with
    | none =>
      have once := once x hx y hy dx dy ne
      rw [rx] at once
      exact ordinary_apart K.reach outside placed ⟨vy, my⟩ ⟨vx, mx⟩ dy dx ne once ay ax eq.symm
    | some d =>
      exact sep.roots x.1 ⟨vx, mx⟩ unknown px ax y.1 ⟨vy, my⟩
        (by rw [← Iterations.formal?_known wf, dy]; rfl) py ay eq
  | some d =>
    cases dy : S.formal? y.1 with
    | none =>
      exact sep.roots y.1 ⟨vy, my⟩ ((Iterations.formal?_known wf y.1).symm.trans dy) py ay x.1 ⟨vx, mx⟩
        (by rw [← Iterations.formal?_known wf, dx]; rfl) px ax eq.symm
    | some e =>
      have different : e.parameter ≠ d.parameter := by
        intro same
        apply ne
        rw [sep.named y.1 e (by rw [← Iterations.formal?_known wf]; exact dy),
          sep.named x.1 d (by rw [← Iterations.formal?_known wf]; exact dx), same]
      obtain ⟨p, entry, cp⟩ := (underY e dy).2
      obtain ⟨q, ⟨_, _, _, _, X, hc, res, nd, reached, root, now, mem⟩, cq⟩ := (underX d dx).2
      have apart := (entry.away K.node.whole K.node.below different hc res nd reached root).1 X now q mem
      rw [overlaps_of_common (ov_covers_trans cp over) cq] at apart
      cases apart

/-- The places of a call are such writes. -/
theorem covering_root (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {start : SPt} (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0)
    (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (placed : RootsPlaced R src m prior s f a) (hv : held v)
    (cover : CoversUnder (R.setting src) (st0.applyAll before) a v) :
    ∀ x ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
      ∀ y ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
        y.2.covers x.2 = true → y.1 = x.1 :=
  covering_writes K outside on placed hv (fun _ hz => call_row_write K outside into state on hv cover hz)
    fun x hx _ _ _ _ _ => K.reach.calledOnce start before info after st0 a held into state on v hv cover x hx

/-- The views of chapters 7 and 9 at a call, on the edge that leads to where its
arguments are evaluated. -/
theorem facts_at_call {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct ∧
      OnEdge R src made earlier s g [] (st.applyAll before) a1 args ∧
      ∃ i j body fn b n o rt, RowFacts R w permits src env entryStart received made earlier s g i j body fn b n o rt := by
  exact facts_at_arguments h frames reach covered acceptedCodeFormed free (soFar_before so row.before)
    row.ready atArgs

/-- Specialize to the prefix that led to the argument evaluation. -/
theorem covering_at_call {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (hv : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∀ y ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1 := by
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ := facts_at_call h frames reach covered free so row atArgs
  exact covering_root K outside atArgs.into atArgs.state on (fun r => .inl (congrFun atArgs.place r)) hv cover

end Kernel.DescribeProof.Returns
