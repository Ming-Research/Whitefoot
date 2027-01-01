module

public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.HeaderCounters
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.StateProof.CallAttributed
public import Whitefoot.StateProof.CallSpared
public import Whitefoot.StateProof.CallWrites

/-!
# What a call writes is apart from what the other roots read (part L8, #2178)

A call writes what its row says through the references it is passed (`callPlaces`), and
its arguments are evaluated at an arrival on the way of the row that makes it. There a
place it writes of a parameter's storage lies under a compared written entry of the
caller's own row (`ParametersReach.called`), so the write is attributed to that row
(`call_written`) and is apart from what every other parameter is observed for
(`formal_spared_call`). At a root that is no parameter's referent it is apart from the
other roots as a write of the function's own is (`call_apart`).

None of it asks what kind of call the row makes: a call of a body, of a library function
or of the host writes what its row says, and a started call, which is passed no
reference, writes nothing.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.CallWriteApart

open StateProof RootsMade FormalsApart OwnWriteApart StateProof.UnderRow StateProof.CallWrites

/-! ## The call -/

section Formed

variable {R : Reader} {src : SourceProgram}

/-- A call of the code is formed in the state its arguments are evaluated in, and the
acts before it are those of an edge. -/
theorem call_formed (accepts : R.Accepts src) (reads : R.Reads src) {start p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) start = .continuation p before info after) {st0 : State (R.setting src)}
    (state : R.stateAt src p = some st0) :
    info.formedIn (st0.applyAll before) = true ∧
      (p, some st0, before) ∈ (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem into fun e => by cases e
  have state : stateAt (R.symbolic src) (R.derives src) p = some st0 := state
  constructor
  · have here := (acceptedCodeFormed R src accepts reads).2 start (RootsLive.listed_order accepts reads mem)
    unfold SymCode.formedAt at here
    dsimp only at here
    rw [into, Bool.and_eq_true] at here
    have formed := here.2
    simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    exact formed.1.2
  · have listed := Formed.listed_transfer (R.symbolic src) (R.derives src) (p := p) (acts := before)
      (.inl ⟨_, mem, List.mem_singleton.2 rfl⟩)
    have found : (statesOf (R.symbolic src) (R.derives src)).lookup p = some st0 := state
    rw [found] at listed
    exact listed

theorem formed_roots {σ : StateSetting} {info : CallInfo σ} {st : State σ} (formed : info.formedIn st = true) :
    st.formalsRooted = true := by
  unfold CallInfo.formedIn at formed
  rw [Bool.and_eq_true] at formed
  have h := formed.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact h

end Formed

/-- A place a call writes lies under the root of the place its root has. -/
theorem place_root {σ : StateSetting} (laws : StateLaws σ) {S : State σ} {a : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ S a v) {info : CallInfo σ} {r : String} {z : Place} (hz : (r, z) ∈ callPlaces σ S info v a.store) :
    ∃ ver p0, (r, ver) ∈ S.roots ∧ S.rootVer r = some ver ∧ a.place r = some p0 ∧ z.root = p0.root := by
  obtain ⟨e, _, t, _, rfl, among⟩ := mem_callPlaces.1 hz
  cases hp : rowPlaces σ S v a.store e.1 t e.2 with
  | none =>
    rw [hp] at among
    cases among
  | some ps =>
    rw [hp] at among
    obtain ⟨_, _, _, _, _, _, _, hw, _, _, _, each⟩ := rowPlaces_spec hp
    obtain ⟨q, path, _⟩ := each z among
    obtain ⟨ver, hver, _⟩ := Option.bind_eq_some_iff.1 hw
    have mem := mem_of_lookup _ hver
    obtain ⟨p0, hp0, agree⟩ := cover.2.2.2.1 (t.root, ver) mem
    dsimp only at hp0 agree
    refine ⟨ver, p0, mem, hver, hp0, ?_⟩
    unfold pathOf RangeSource.versionPath State.rangeSource at path
    dsimp only at path
    rw [cover.2.1, hp0] at path
    cases hq : S.projectionOf t.root with
    | none =>
      rw [hq] at path
      dsimp only at path
      obtain ⟨b, hb, path⟩ := Option.bind_eq_some_iff.1 path
      cases hb
      obtain ⟨_, covers, _⟩ := Option.bind_eq_some_iff.1 path
      exact (covers_iff.1 (of_guard_some covers)).1
    | some x =>
      rw [hq] at path
      dsimp only [Option.bind_some] at path
      cases hf : S.formal? t.root with
      | none =>
        unfold State.projectionOf at hq
        rw [hf] at hq
        cases hq
      | some d =>
        have hx : d.capture = x := by
          unfold State.projectionOf at hq
          rw [hf] at hq
          cases hm : d.mode with
          | none => simp [hm, guard, option_failure] at hq
          | some _ => simpa [hm, guard] using hq
        unfold RootAgreement at agree
        rw [hf] at agree
        dsimp only at agree
        obtain ⟨c, _, F⟩ := Iterations.formalParts_of laws agree
        have capture := F.capture
        rw [hx] at capture
        rw [capture] at path
        cases c with
        | owned => cases path
        | ref => cases path
        | range b es ks =>
          dsimp only at path
          obtain ⟨e', found, _⟩ := Option.bind_eq_some_iff.1 path
          have covers : e'.covers z = true := List.find?_some (p := fun q : Place => q.covers z) found
          rw [(covers_iff.1 covers).1]
          exact (covers_iff.1 (held_covered F.held e' (List.mem_of_find?_eq_some found))).1

/-! ## A place it writes -/

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy} {st0 : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {held : SValuation → Prop} {v : SValuation}

/-- A place a call writes of a parameter's storage is attributed to the function's row,
and a call can write it. -/
theorem call_written (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0) (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (hv : held v) (cover : CoversUnder (R.setting src) (st0.applyAll before) a v) {z : String × Place}
    (hz : z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store) {d : FormalReads}
    (hd : (st0.applyAll before).formal? z.1 = some d) :
    CallWritable (R.cells src) rt a.store z.2 ∧ attributedWrite (st0.applyAll before) a z.1 z.2 = true := by
  letI := R.bodyTypes src
  have laws := K.premises.laws
  have rooted := formed_roots (call_formed K.premises.accepts K.premises.reads into state).1
  obtain ⟨ver, _, mem, hver, _, _⟩ := place_root laws cover hz
  obtain ⟨y, hy, writes, param, steps, l, x, res, sel, reaches, found⟩ :=
    K.reach.called start before info after st0 a held into state on v hv cover z hz d hd
  obtain ⟨ty, t', _, h, x', hty, F, _, _, member⟩ := formal_at K on cover rooted mem hd (t := a.store) fun _ _ => rfl
  rw [F.root] at sel
  cases sel
  obtain ⟨e, k, us, entry, res', sh, vals⟩ := OwnEntry.written_entry K.node.eff2 K.node.bound hy writes param
    steps res (w.callVal m f) (K.node.projection y hy _ param)
  have direct := (ViewsProof.stepwise_at steps res).2.1
  obtain ⟨X, stands, q, hq, under⟩ := reaches.stands
  refine ⟨reaches.writable, CallAttributed.call_attributed (k := k) F.listed F.read
    (K.reach.evaluated [] _ a held on z.1 d hd).1 entry res' sh vals hd F.held hver hty F.mode F.sel stands reaches.variants
    reaches.fits (CallProof.deref_of.1 direct) reaches.measures hq under reaches.around
    (fun row mem => found ver ty t' h k hver hty member F.held row mem us sh vals)⟩

/-- What the comparisons at the arguments use of a place written under a root: it lies
where the root is, and under a parameter's root it can be written and lies under what
the caller's row selects in the machine that evaluates the arguments. A call's places
have it (`call_row_write`), and so can a place the caller writes the result back to. -/
def RowWrite (R : Reader) (w : Witness R) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (own : Boundary R.BodyTy R.Clause) (o : OverlapAt R.BodyTy) (rt : Root → Option R.BodyTy)
    (S : State (R.setting src)) (a : ArrivalAt (R.setting src)) (z : String × Place) : Prop :=
  letI := R.bodyTypes src
  (∃ ver p0, (z.1, ver) ∈ S.roots ∧ S.rootVer z.1 = some ver ∧ a.place z.1 = some p0 ∧ z.2.root = p0.root) ∧
    ∀ d, S.formal? z.1 = some d → CallWritable (R.cells src) rt a.store z.2 ∧
      UnderRow.Placed own o (w.callVal m f) m.store f.act d.parameter z.2

theorem call_row_write (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0) (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (hv : held v) (cover : CoversUnder (R.setting src) (st0.applyAll before) a v) {z : String × Place}
    (hz : z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store) :
    RowWrite R w src m f fn.boundary o rt (st0.applyAll before) a z := by
  letI := R.bodyTypes src
  have laws := K.premises.laws
  have rooted := formed_roots (call_formed K.premises.accepts K.premises.reads into state).1
  obtain ⟨_, _, _, t, D, O, T⟩ := trail_on K outside on ⟨v, hv⟩
  obtain ⟨ver, p0, mem, hver, hp, root⟩ := place_root laws cover hz
  refine ⟨⟨ver, p0, mem, hver, hp, root⟩, fun d hd => ?_⟩
  obtain ⟨writable, attributed⟩ := call_written K into state on hv cover hz hd
  obtain ⟨_, _, _, _, _, hty, F, content, _⟩ := formal_at K on cover rooted mem hd (T.at_ mem hd)
  refine ⟨writable, placed_of_attributed (step := false) K.node.lawful K.node.cells T.wrote F K.node.whole K.node.below
    T.since hd hver hty ?_⟩
  rw [attributed_at (a := a) (b := { a with store := t }) hd F.held F.held rfl rfl content]
  exact attributed

/-- The trail of the arguments keeps the store at a parameter's referent, so a place
that can be written at the arrival can be written in the trail's store. -/
theorem RowWrite.writable_at {S : State (R.setting src)} {t : Store} {D : List Place} {O : Root → Prop}
    {z : String × Place} (good : RowWrite R w src m f fn.boundary o rt S a z)
    (T : Trail R w src m f fn.boundary o rt S a t D O) {d : FormalReads} (hd : S.formal? z.1 = some d) :
    CallWritable (R.cells src) rt t z.2 := by
  obtain ⟨⟨ver, p0, mem, _, hp, root⟩, parts⟩ := good
  have there : ∀ c : Place, c.root = z.2.root →
      RowEdit.addressTy (R.cells src) t rt c = RowEdit.addressTy (R.cells src) a.store rt c := fun c eq =>
    RowOperands.addressTy_congr (by rw [eq, root]; exact T.at_ mem hd p0 hp) rfl
  rcases (parts d hd).1 with typed | ⟨c, u, e, addr, elem, eq⟩
  · exact .inl (by rw [there _ rfl]; exact typed)
  · exact .inr ⟨c, u, e, by rw [there c (by rw [eq]; rfl)]; exact addr, elem, eq⟩

/-- Such a place is apart from what every other root of the caller reads, but for the
lengths elements are looked up by. -/
theorem row_write_apart (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct) {S : State (R.setting src)}
    (on : OnEdge R src m prior s f [] S a held) (placed : RootsPlaced R src m prior s f a) (hv : held v)
    (cover : CoversUnder (R.setting src) S a v) (rooted : S.formalsRooted = true) {z : String × Place}
    (good : RowWrite R w src m f fn.boundary o rt S a z)
    (once : S.formal? z.1 = none → OpenedOnce S a z.2.root) :
    PlaceApart S a z.1 z.2 (atCall := true) := by
  letI := R.bodyTypes src
  obtain ⟨wf, _, sep, t, D, O, T⟩ := trail_on K outside on ⟨v, hv⟩
  obtain ⟨⟨ver0, p0, mem0, _, hp0, root⟩, parts⟩ := id good
  refine List.all_eq_true.2 fun ⟨r, ver⟩ mem => ?_
  show (r == z.1 || match S.formal? r with
    | none => (a.place r).all fun q => !q.overlaps z.2
    | some d => protectedApart S a d ver z.2 (atCall := true)) = true
  by_cases same : r = z.1
  · rw [same]
    simp
  rw [beq_eq_false_iff_ne.2 same, Bool.false_or]
  cases hd : S.formal? r with
  | none =>
    dsimp only
    cases hq : a.place r with
    | none => rfl
    | some q =>
      have unknown := (Iterations.formal?_known wf r).symm.trans hd
      have ne : q.root ≠ z.2.root := by
        rw [root]
        cases hd0 : S.formal? z.1 with
        | none =>
          have once := once hd0
          rw [root] at once
          exact ordinary_apart K.reach outside placed ⟨ver, mem⟩ ⟨ver0, mem0⟩ hd hd0 same once hq hp0
        | some d0 =>
          exact sep.roots r ⟨ver, mem⟩ unknown q hq z.1 ⟨ver0, mem0⟩
            (by rw [← Iterations.formal?_known wf, hd0]; rfl) p0 hp0
      show (!q.overlaps z.2) = true
      rw [FormalsApart.apart_of_root ne]
      rfl
  | some d =>
    dsimp only
    obtain ⟨q, hq, _⟩ := cover.2.2.2.1 (r, ver) mem
    have hq : a.place r = some q := hq
    cases hd0 : S.formal? z.1 with
    | none =>
      obtain ⟨ty, _, _, h, _, hty, F, _, under, _⟩ := formal_at K on cover rooted mem hd (t := a.store) fun _ _ => rfl
      have ne : p0.root ≠ q.root := sep.roots z.1 ⟨ver0, mem0⟩ ((Iterations.formal?_known wf z.1).symm.trans hd0) p0
        hp0 r ⟨ver, mem⟩ (by rw [← Iterations.formal?_known wf, hd]; rfl) q hq
      refine protectedApart_call F.held hty F.typed fun y _ _ z' hz' => .inr (.of_apart (FormalsApart.apart_of_root ?_))
      obtain ⟨e, he, eq⟩ := physical_root hz'
      rw [root, eq, under e he q hq]
      exact ne
    | some d0 =>
      obtain ⟨ty, _, _, h, _, hty, F, content, _⟩ := formal_at K on cover rooted mem hd (T.at_ mem hd)
      have ne : d0.parameter ≠ d.parameter := by
        intro eq
        refine same ?_
        rw [sep.named r d (by rw [← Iterations.formal?_known wf]; exact hd),
          sep.named z.1 d0 (by rw [← Iterations.formal?_known wf]; exact hd0), eq]
      rw [← protected_at (a := a) (b := { a with store := t }) F.held F.held rfl rfl content ver z.2 true]
      exact formal_spared_call K.node.lawful K.node.cells T.wrote F K.node.whole K.node.below T.since hty
        (good.writable_at T hd0) ne (parts d0 hd0).2

/-- A place a call writes is attributed to the caller's row, and is apart from what every
other root of the caller reads, but for the lengths elements are looked up by. -/
theorem call_apart (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0) (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (placed : RootsPlaced R src m prior s f a) (hv : held v)
    (cover : CoversUnder (R.setting src) (st0.applyAll before) a v) {z : String × Place}
    (hz : z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store) :
    attributedWrite (st0.applyAll before) a z.1 z.2 = true ∧
      PlaceApart (st0.applyAll before) a z.1 z.2 (atCall := true) := by
  refine ⟨?_, row_write_apart K outside on placed hv cover
    (formed_roots (call_formed K.premises.accepts K.premises.reads into state).1)
    (call_row_write K outside into state on hv cover hz)
    fun _ => K.reach.calledOnce start before info after st0 a held into state on v hv cover z hz⟩
  cases hd : (st0.applyAll before).formal? z.1 with
  | none => simp only [attributedWrite, hd]
  | some d => exact (call_written K into state on hv cover hz hd).2

/-- The prefix up to argument evaluation suffices even when the frame
will be replaced and never receive another arrival. -/
theorem facts_at_arguments {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt}
    {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received made earlier)
    (ready : Ready made s g)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    EntryRecords.OutsideRefs (R.reading src made earlier s g).entry g.readAct ∧
      OnEdge R src made earlier s g [] (st.applyAll before) a1 args ∧
      ∃ i j body fn b n o rt, RowFacts R w permits src env entryStart received made earlier s g i j body fn b n o rt := by
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨i, j, body, fn, b, n, o, node⟩ := nodeRow_of runs (h.rowsApart free so.inOrder) ready
  obtain ⟨rt, reaches⟩ := reach frames R w permits src env entryStart received h free made earlier so s g ready
    i j node.node body fn b n o node.code node.view
  exact ⟨EntryRecords.reading_outside runs.toLandsAt so.execution ready,
    ⟨st, R.reading src made earlier s g, before, [], inputs,
      by simpa using (call_formed h.accepts h.reads atArgs.into atArgs.state).2, rfl,
      .point st inputs atArgs.state ⟨_, atArgs.traced, .inl rfl⟩, atArgs.taken⟩,
    i, j, body, fn, b, n, o, rt, runs, (h.tries free).attempts,
      runsKnown covered formed h.static, node, reaches⟩

theorem apart_at_arguments {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt}
    {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {q : SPt}
    (h : DescribePremises w permits src env entryStart received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received made earlier)
    (ready : Ready made s g)
    (atArgs : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (hv : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      attributedWrite (st.applyAll before) a1 z.1 z.2 = true ∧
      PlaceApart (st.applyAll before) a1 z.1 z.2 (atCall := true) := by
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ :=
    facts_at_arguments h frames reach covered formed free so ready atArgs
  intro z hz
  exact call_apart K outside atArgs.into atArgs.state on (fun r => .inl (congrFun atArgs.place r)) hv cover hz

/-- The call is made in a machine preceding this arrival. Its arguments
are evaluated on the edge from the calling frame's point. -/
theorem _root_.Kernel.callWritesApartBefore : CallWritesApartBefore := by
  intro frames reach covered formed _ _ _ _ _ _ R w permits src env start received h free m prior so
    s f _ _ made earlier g strand store events c row q before info after st inputs a1 args atArgs v hv cover z hz
  exact apart_at_arguments h frames reach covered formed free (soFar_before so row.before)
    row.ready atArgs hv cover z hz

/-- Combine the two conclusions only after specializing to the same call,
arrival and valuation. -/
theorem _root_.Kernel.callWritesApart (frames : FramesAgree) (reach : ParametersReachStorage)
    (windows : WindowComparisonsAtCalls) (later : CallWritesApartAfter) : CallWritesApart := by
  intro covered formed typed others rows ways refs reads R w permits src env start received h free m prior so
    s f ready arrives made earlier g strand store events c row q before info after st inputs a1 args atArgs v hv cover
  exact ⟨callWritesApartBefore frames reach covered formed typed others rows ways refs reads R w permits src env
      start received h free m prior so s f ready arrives made earlier g strand store events c row q before info
      after st inputs a1 args atArgs v hv cover,
    later frames reach windows covered formed typed others rows ways refs reads R w permits src env start received h free
      m prior so s f ready arrives made earlier g strand store events c row q before info after st inputs a1 args
      atArgs v hv cover⟩

end DescribeProof.CallWriteApart
end Kernel
