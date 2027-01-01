module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.Headers.Carry
public import Whitefoot.DescribeProof.Headers.Chain
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.KnownReferents.SourceFixes

/-!
# Valuations carried back around a loop (part L8, #2183)

`IterationKeeps` asks, for each valuation a further iteration admits, for one
the header's last visit admitted. `since_back` finds it back along the stretch
of the run since that visit: each edge gives the valuation it came from
(`edge_back`, `return_back`), and what other sources did at a point is taken
back by what the state reads there (`settles_back`): a parameter's referent is
read where the parameter pointed at the entry, the same under every valuation
the run admits (`entering_captures`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Iterations FormsProof _root_.Kernel.DescribeProof.Formed

/-! ## One edge back -/

private theorem batch_back {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {before after : SValuation → Prop} (taken : ActsTaken σ st acts a b before after) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ w, after w → ∃ v, before v ∧ KeepsInputs st v w ∧
      (CoversUnder σ (st.applyAll acts) b w → CoversUnder σ st a v) := by
  induction taken with
  | nil => exact fun _ _ w hw => ⟨w, hw, fun _ _ => rfl, fun h => h⟩
  | cons st act acts a a' b before after _ _ ih =>
    intro wf formed w hw
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨u, from_, keep, _⟩ := ih next formed.2 w hw
    obtain ⟨v, hv, covers, first⟩ := fromAct_keeps from_
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf next sub keep), fun _ => covers⟩
  | known st act acts a a' b before x h after _ _ _ ih =>
    intro wf formed w hw
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨u, from_, keep, _⟩ := ih next formed.2 w hw
    obtain ⟨v, hv, covers, first⟩ := fromAct_keeps from_.1
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf next sub keep), fun _ => covers⟩

variable {R : Reader} {src : SourceProgram}

/-- A valuation covers an arrival at the state of the point. -/
def CoversAt (R : Reader) (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src)) (v : SValuation) : Prop :=
  ∀ st, R.stateAt src p = some st → CoversUnder (R.setting src) st a v

/-- A point has one state. -/
private theorem one_state {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (state : R.stateAt src p = some st) (covers : CoversUnder (R.setting src) st a v) : CoversAt R src p a v :=
  fun _ other => by
    obtain rfl := Option.some.inj (state.symm.trans other)
    exact covers

section Edges

variable (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
include accepts reads laws

/-- An edge's acts, back from a valuation `w` with the values their last one, `y`,
has in the state they leave. -/
private theorem acted {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {before out : SValuation → Prop} {y w : SValuation}
    (state : R.stateAt src p = some st) (ok : st.actsFormed acts = true)
    (taken : ActsTaken (R.setting src) st acts a b before out) (hy : out y)
    (covers : CoversUnder (R.setting src) (st.applyAll acts) b y) (keep : KeepsInputs (st.applyAll acts) y w) :
    ∃ v, before v ∧ KeepsInputs st v w ∧ CoversUnder (R.setting src) st a v := by
  have wf := accepted_wellFormed R src accepts reads laws _ _ state
  obtain ⟨v, hv, first, cov⟩ := batch_back laws taken wf ok y hy
  obtain ⟨sub, grown⟩ := Identities.acts_ok laws acts st wf ok
  exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf grown sub keep), cov covers⟩

/-- Each valuation an edge leaves comes from one it was reached with. -/
theorem edge_back {p r : SPt} {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before r b after) (run : R.Run src r b after)
    {w : SValuation} (hw : after w) :
    ∃ v, before v ∧ StepKeeps R src p r v w ∧ (CoversAt R src r b w → CoversAt R src p a v) := by
  have forms := acceptedTransfersFormed R src accepts reads laws
  have code := acceptedCodeFormed R src accepts reads
  have wf := accepted_wellFormed R src accepts reads laws
  obtain ⟨t, here, _⟩ := forms.state r b after run
  cases step with
  | step _ _ acts st _ _ _ _ into state taken =>
    have ok := forms.step _ _ _ _ into state
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 here)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    obtain ⟨v, hv, keep, cov⟩ := batch_back laws taken (wf _ _ state) ok w hw
    exact ⟨v, hv, keeps_step state (wf _ _ state) keep, fun full => one_state state
      (cov (covers_down laws (Identities.acts_ok laws acts _ (wf _ _ state) ok).2 (eq ▸ full t here)))⟩
  | join _ j fork ins i _ acts st _ a' _ out into input state taken =>
    obtain ⟨ok, fresh⟩ := forms.join _ _ _ _ _ _ _ into (List.mem_of_getElem? input) state
    obtain ⟨y, hy, covers, rfl⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ :=
      acted accepts reads laws state ok taken hy covers (Identities.keeps_atJoin fresh y a' i)
    exact ⟨v, hv, keeps_step state (wf _ _ state) keep, fun _ => one_state state cov⟩
  | headerEnter _ _ acts h st _ _ _ out into state taken =>
    obtain ⟨y, hy, covers, same, _⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ :=
      acted accepts reads laws state (forms.header _ _ _ _ _ into state) taken hy covers same
    exact ⟨v, hv, keeps_step state (wf _ _ state) keep, fun _ => one_state state cov⟩
  | headerNext _ _ e acts eacts h st est _ _ _ out into next entering state taken =>
    obtain ⟨y, hy, covers, same, _⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ :=
      batch_back laws taken (wf _ _ state) ((formed_into code here).1 p acts next st state) y hy
    have outer := (Identities.acts_ok laws eacts est (wf _ _ entering) (forms.header _ _ _ _ _ into entering)).2
    exact ⟨v, hv, keeps_header state (wf _ _ state) into entering outer keep same,
      fun _ => one_state state (cov covers)⟩
  | invariant _ _ acts inv site st _ _ _ out into state taken =>
    obtain ⟨y, hy, covers, same⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ :=
      acted accepts reads laws state (forms.invariant _ _ _ _ _ _ into state) taken hy covers same
    exact ⟨v, hv, keeps_step state (wf _ _ state) keep, fun _ => one_state state cov⟩

/-- And so does each one a call's return leaves. -/
theorem return_back {p r : SPt} {a a1 a2 b : ArrivalAt (R.setting src)} {before args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 r b after) {w : SValuation}
    (hw : after w) :
    ∃ v, before v ∧ StepKeeps R src p r v w ∧ CoversAt R src p a v := by
  have forms := acceptedTransfersFormed R src accepts reads laws
  have wf := accepted_wellFormed R src accepts reads laws
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result into state taken _ _ _ _ rest =>
    obtain ⟨okPre, okCall, okPost⟩ := forms.call _ _ _ _ _ _ into state
    have grown := (Identities.acts_ok laws pre _ (wf _ _ state) okPre).2
    obtain ⟨adds, called⟩ := Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 grown) okCall
    obtain ⟨u, ⟨⟨y, hy, covers, same⟩, _⟩, keep, _⟩ := batch_back laws rest called.wellFormed okPost w hw
    obtain ⟨v, hv, kept, cov⟩ := acted accepts reads laws state okPre taken hy covers
      (Identities.keeps_trans same (Identities.keeps_down grown called.wellFormed adds.nodes keep))
    exact ⟨v, hv, keeps_step state (wf _ _ state) kept, one_state state cov⟩

end Edges

/-! ## The formals of a loop's body -/

/-- The states of a function have the same formals. -/
theorem same_known (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {p q : SPt} (hp : p.fn = f.name) (hq : q.fn = f.name)
    {S T : State (R.setting src)} (stateP : R.stateAt src p = some S) (stateQ : R.stateAt src q = some T) :
    S.known = T.known := by
  have good := KnownReferents.good_states (G := KnownReferents.sourceFixes (R.params src) (R.source src) (R.stateParams src)) accepts reads laws
    (KnownReferents.source_sound accepts reads laws) (KnownReferents.source_walks R src accepts reads laws)
  exact (good p S stateP f hf hp).2.known.trans (good q T stateQ f hf hq).2.known.symm

/-- A loop's entering state reads each formal's referent where its parameter
pointed at the entry, under every valuation the run admits at the header. -/
theorem entering_captures {σ : StateSetting} (laws : StateLaws σ) {E : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a0 a : ArrivalAt σ} {v0 u : SValuation} (parts : HeaderParts E h nexts) (rooted : E.knownRooted = true)
    (F : FromFirst E h a0 v0 a u) {r : String} {d : FormalReads} (known : E.formal? r = some d) :
    E.has d.capture = true ∧ contentIn (evalAll σ u E) d.capture = a.capture d := by
  have mem := Growing.known_of_formal known
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 rooted (r, d) mem)
  obtain ⟨p, _, agree⟩ := F.covers.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ found)
  unfold RootAgreement at agree
  dsimp only at agree
  rw [known] at agree
  obtain ⟨c, ty, A⟩ := formalParts_of laws agree
  obtain ⟨⟨pv, pmem⟩, plain, _⟩ := parts.params _ mem d.parameter List.mem_cons_self
  have held := entry_held F.covers pmem plain (has_of_content A.parameter)
  have first : a0.capture d = some c := held.symm.trans A.parameter
  have has := has_of_content A.capture
  obtain ⟨n, node, name⟩ := node_of_has has
  refine ⟨has, ?_⟩
  rw [← name, ← F.inputs n node, name, A.capture, ← first]
  exact (capture_of_places (F.place _ ⟨pv, pmem⟩) F.entry).symm

/-- The state at a loop's header, from the state entering the loop. -/
theorem header_state {env : Env} {start : EntryStart} {received : start.Formed} {w0 : Witness R} {permits : HostPermits}
    (h : StaticPremises w0 permits src env start received) {q e : SPt} {eacts : List (Act (R.setting src))}
    {i : HeaderInfo} {est Q : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (stateE : R.stateAt src e = some est) (stateQ : R.stateAt src q = some Q) :
    Q = (header (R.setting src) (R.derives src) (est.applyAll eacts) i).readMeasures := by
  obtain ⟨est', stateE', made⟩ := RootsLive.header_made h into stateQ
  rw [stateE] at stateE'
  rw [made, Option.some.inj stateE']

/-! ## Back to the visit -/

variable {env : Env} {start : EntryStart} {received : start.Formed} {s : StrandId} {act : ActId}

theorem since_run {passes : SPt → Prop} {q p : SPt} {visited ms : List (Machine SourcePt)}
    {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}
    (since : R.Since src s act passes q visited previous earlier ms p a inputs) : R.Run src p a inputs :=
  traced_run (since_traced since)

/-- A step of another source at a point, back: a valuation that covers what it
left covers the arrival before, where it reads the formals' referents at the
places a covering valuation of that arrival, `v0`, reads them. -/
theorem settles_back {σ : StateSetting} {T : State σ} {a b : ArrivalAt σ} {v0 w : SValuation}
    (wf : T.WellFormed = true) (after : CoversUnder σ T b w) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took) (same : Untouched σ T v0 a b)
    (formals : ∀ r d, T.formal? r = some d →
      contentIn (evalAll σ w T) d.capture = contentIn (evalAll σ v0 T) d.capture) : CoversUnder σ T a w := by
  obtain ⟨vt, vp, chooses, roots, facts⟩ := after
  have places : coverPlaces σ T w b = coverPlaces σ T v0 a := by
    unfold coverPlaces
    dsimp only
    congr 1
    funext r
    cases formal : T.formal? r.1 with
    | none => simp only [place]
    | some d => simp only [formals r.1 d formal]
  have kept : ∀ q ∈ coverPlaces σ T w b, b.store.get? q = a.store.get? q := fun q mem =>
    (sameHeld_eq (List.all_eq_true.1 same.1 q (places ▸ mem))).symm
  refine ⟨vt.trans took, vp.trans place, chooses, fun r mem => ?_, ?_⟩
  · obtain ⟨p, at_, agree⟩ := roots r mem
    refine ⟨p, by rw [← place]; exact at_, ?_⟩
    rw [← entry]
    exact rootAgreement_untouched mem at_ kept agree
  · refine factsHold_of_agreement wf (fun _ _ => rfl) (fun _ _ h => h) ?_ ?_ facts
    · rw [entry]
      exact fun _ _ _ _ => rfl
    · exact fun x ty k h => (same.2 x ty k h).symm

/-- Every state in the body includes the nodes of this visit to the header.
The induction over the code starts after the header, so its own back edges
do not enter the argument. -/
theorem visit_nodes {w0 : Witness R} {permits : HostPermits}
    (h : StaticPremises w0 permits src env start received) {q e : SPt} {eacts : List (Act (R.setting src))}
    {i : HeaderInfo} {Q : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (stateQ : R.stateAt src q = some Q) {p : SPt} (at_ : p = q ∨ InBody R src q p)
    {T : State (R.setting src)} (state : R.stateAt src p = some T) : ∀ n ∈ Q.nodes, n ∈ T.nodes := by
  rcases at_ with rfl | within
  · obtain rfl := Option.some.inj (stateQ.symm.trans state)
    exact fun _ mem => mem
  have grown := grows_past h.laws (acceptedCodeFormed R src h.accepts h.reads)
    (accepted_wellFormed R src h.accepts h.reads h.laws) stateQ (before := []) (In := InBody R src q)
    (fun _ _ here _ enters => entry_outside h.reads into enters here)
    (fun _ _ here _ acts taken => by
      rcases body_edge h.reads into (.inl (taken_incoming taken)) here with same | inside
      · exact .inr ⟨same, acts, rfl⟩
      · exact .inl inside) p T state within
  exact grown.nodes

/-- Even the entering state of an inner loop contains this visit's nodes. -/
theorem visit_keeps {w0 : Witness R} {permits : HostPermits}
    (h : StaticPremises w0 permits src env start received) {q e : SPt} {eacts : List (Act (R.setting src))}
    {i : HeaderInfo} {Q : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (stateQ : R.stateAt src q = some Q) {p r : SPt} (from_ : p = q ∨ InBody R src q p) (within : InBody R src q r)
    {v w : SValuation} (keep : StepKeeps R src p r v w) : KeepsInputs Q v w := by
  have wf := accepted_wellFormed R src h.accepts h.reads h.laws
  refine keep Q (wf _ _ stateQ) (fun _ state => visit_nodes h into stateQ from_ state)
    fun e' acts i' est into' state => ?_
  have edge := body_edge h.reads into (p := e') (.inl (by rw [into']; exact List.mem_singleton.2 rfl)) within
  have ok := (acceptedTransfersFormed R src h.accepts h.reads h.laws).header _ _ _ _ _ into' state
  exact fun n mem => (Identities.acts_ok h.laws acts est (wf _ _ state) ok).1 n
    (visit_nodes h into stateQ edge state n mem)

/-- Each valuation the run admits since the header's last visit has, on the
header's nodes, the values of one admitted at that visit, and covers it where
it covers the arrival now. -/
theorem since_back (covered : StepStaysCovered) {w0 : Witness R} {permits : HostPermits}
    (h : StaticPremises w0 permits src env start received) {q e : SPt} {eacts : List (Act (R.setting src))}
    {i : HeaderInfo} {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (stateE : R.stateAt src e = some est) {Q : State (R.setting src)} (stateQ : R.stateAt src q = some Q)
    {visited ms : List (Machine SourcePt)} {p : SPt}
    {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}
    (since : R.Since src s act (InBody R src q) q visited previous earlier ms p a inputs) :
    ∀ w, inputs w → ∃ u, earlier u ∧ KeepsInputs Q u w ∧
      (CoversAt R src p a w → CoversAt R src q previous u) := by
  have wfE := body_wf h.accepts h.reads h.laws into stateE
  have code := acceptedCodeFormed R src h.accepts h.reads
  induction since with
  | visit _ => exact fun w hw => ⟨w, hw, fun _ _ => rfl, fun f => f⟩
  | along ms p r a b before after past step run within ih =>
    intro w hw
    obtain ⟨v, hv, keeps, cov⟩ := edge_back h.accepts h.reads h.laws step run hw
    obtain ⟨u, hu, first, covU⟩ := ih v hv
    exact ⟨u, hu, Identities.keeps_trans first
      (visit_keeps h into stateQ (since_ends past) within keeps),
      fun full => covU (cov full)⟩
  | returned ms p r a b before after a1 args a2 past back ended within ih =>
    intro w hw
    obtain ⟨v, hv, keeps, cov⟩ := return_back h.accepts h.reads h.laws back hw
    obtain ⟨u, hu, first, covU⟩ := ih v hv
    exact ⟨u, hu, Identities.keeps_trans first
      (visit_keeps h into stateQ (since_ends past) within keeps),
      fun _ => covU cov⟩
  | later _ _ _ _ _ _ ih => exact ih
  | settles m prior f a inputs past _ _ settled _ took ih =>
    intro w hw
    obtain ⟨u, hu, first, covU⟩ := ih w hw
    refine ⟨u, hu, first, fun full => covU fun T state => ?_⟩
    obtain ⟨v0, hv0, covers⟩ : ∃ v0, inputs v0 ∧ CoversUnder (R.setting src) T a v0 := by
      obtain ⟨T', v0, state', hv0, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ a inputs
        h.laws h.sound h.accepts.headers code (since_run past)
      have same := Option.some.inj ((show R.stateAt src _ = some T' from state').symm.trans state)
      exact ⟨v0, hv0, same ▸ covers⟩
    obtain ⟨u0, hu0, first0, _⟩ := ih v0 hv0
    have wfT := accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    have grows := body_grows h.accepts h.reads h.laws into stateE state (since_ends past)
    obtain ⟨nexts, _, _, formedIn, _, _, _, keptBy⟩ :=
      DescribeProof.header_formed (table_listed R src h.accepts h.reads) code into stateE
    have rooted : (est.applyAll eacts).knownRooted = true := by
      unfold HeaderInfo.keptByNexts at keptBy
      exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 keptBy).1).1
    have parts := headerParts_of h.laws formedIn
    have visit := traced_run (since_visit past)
    have grown := body_grows h.accepts h.reads h.laws into stateE stateQ (.inl rfl)
    have fromE := Identities.keeps_down wfE grown.two grown.nodes first
    have fromE0 := Identities.keeps_down wfE grown.two grown.nodes first0
    have made := header_state h into stateE stateQ
    have known : T.known = (est.applyAll eacts).known := by
      obtain ⟨g, hg, pos, eq, _⟩ := loop_header h.reads into
      have at_ : q.fn = g.name := by rw [eq]
      have there : (SPt.of f.point).fn = g.name := by
        rcases since_ends past with same | within
        · rw [same]; exact at_
        · exact within.1.1.trans at_
      rw [same_known h.accepts h.reads h.laws hg there at_ state stateQ, made]
      exact (RootsLive.header_keeps h.laws (R.derives src) wfE formedIn).1.known
    refine settles_back wfT (full T state) settled.1 settled.2.1 took (settled.2.2 T state v0 hv0 covers)
      fun r d formal => ?_
    have formalE : (est.applyAll eacts).formal? r = some d := by
      rw [formal?_known wfE, ← known, ← formal?_known wfT]
      exact formal
    obtain ⟨a0, z, F, _⟩ := run_from_first covered h into stateE wfE formedIn visit hu
    obtain ⟨a0', z', F', _⟩ := run_from_first covered h into stateE wfE formedIn visit hu0
    obtain ⟨has, one⟩ := entering_captures h.laws parts rooted F formalE
    obtain ⟨_, two⟩ := entering_captures h.laws parts rooted F' formalE
    obtain ⟨n, node, name⟩ := node_of_has has
    rw [← name, content_sub w wfE wfT grows.nodes n node, content_sub v0 wfE wfT grows.nodes n node, ← fromE n node,
      ← fromE0 n node, name, one, two]

/-- What `IterationKeeps` says of the valuations: each one a further
iteration's edge leaves, where it covers the arrival, has the values of the
entering state of one that covers the header's last visit. -/
theorem next_back (covered : StepStaysCovered) {w0 : Witness R} {permits : HostPermits}
    (h : StaticPremises w0 permits src env start received) {q e p : SPt} {acts eacts : List (Act (R.setting src))}
    {i : HeaderInfo} {est st : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (stateE : R.stateAt src e = some est)
    (state : R.stateAt src p = some st) {visited ms : List (Machine SourcePt)}
    {previous a a' : ArrivalAt (R.setting src)} {earlier inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) {v : SValuation} (admits : out v)
    (covers : CoversUnder (R.setting src) (st.applyAll acts) a' v) :
    ∃ u, earlier u ∧
      CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) i) previous u ∧
      KeepsInputs (est.applyAll eacts) u v ∧
      KeepsInputs (header (R.setting src) (R.derives src) (est.applyAll eacts) i).readMeasures u v := by
  have code := acceptedCodeFormed R src h.accepts h.reads
  have wfE := body_wf h.accepts h.reads h.laws into stateE
  have wf := accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  have within := next_edge h.reads into next
  have inside := since_inside h.reads into since (.inr within)
  have visit := traced_run (since_visit since)
  obtain ⟨Q, _, stateQ, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q previous earlier
    h.laws h.sound h.accepts.headers code visit
  have made := header_state h into stateE stateQ
  obtain ⟨w, hw, keep, cov⟩ := batch_back h.laws taken wf ((formed_into code stateQ).1 p acts next st state) v admits
  obtain ⟨u, hu, first, covU⟩ := since_back covered h into stateE stateQ inside w hw
  obtain ⟨_, _, _, formedIn, _⟩ := RootsLive.header_formed h into stateE
  have grown := body_grows h.accepts h.reads h.laws into stateE stateQ (.inl rfl)
  have kept := Identities.keeps_trans first (Identities.keeps_down grown.two wf
    (visit_nodes h into stateQ (.inr within) state) keep)
  refine ⟨u, hu, ?_, Identities.keeps_down wfE grown.two grown.nodes kept, made ▸ kept⟩
  have full := covU (one_state state (cov covers)) Q stateQ
  rw [made] at full
  have values := (Extend.headerValues_wf h.laws (R.derives src) (Extend.wellFormed_iff.1 wfE)
    (Extend.headerOk_of formedIn)).2
  exact covers_down h.laws (Extend.header_wf h.laws (R.derives src) values).2.wellFormed full

end Kernel.DescribeProof.Headers
