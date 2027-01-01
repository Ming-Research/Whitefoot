module

public import Whitefoot.SafetyProof.ReaderPath

/-! # The path of edges a walk of a source activation takes

`Reader.Walked` reads the execution, and each of its edges is on the way to a
machine's arrival. `walkPath` lists the same edges as a `StatePath`,
each with what `EdgeFacts` gives there. No state is said to cover an
arrival, and no valuation is chosen.

The path is inside the loops whose body or header its last point is in. Each has the
last visit of its header, which is the visit `Headers.Visits` keeps, so what
`IterationKeeps` says of the stretch since is said of that visit. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions DescribeProof.Formed

variable {R : Reader} {src : SourceProgram}

/-- The visit of the header `q` at the arrival `a` is among `inside`. -/
def VisitListed (R : Reader) (src : SourceProgram) (inside : List (Visit (R.setting src))) (q : SPt)
    (a : ArrivalAt (R.setting src)) (prior : SValuation → Prop) (_ : SValuation) : Prop :=
  ∀ e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    stateAt (R.symbolic src) (R.derives src) e = some est → ⟨q, a, prior, est.applyAll eacts, h⟩ ∈ inside

/-- `Headers.Visits` compares valuations too. A list of visits has none, so
one valuation stands for each of them. -/
def anyValues : SValuation := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- The loops the point `p` of a run is in are listed by the last visits of
their headers, and only visits of the code's own headers are listed. -/
structure LoopsListed (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId)
    (inside : List (Visit (R.setting src))) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) : Prop where
  around : Headers.Visits R src s act (VisitListed R src inside) ms p a prior anyValues
  here : ∀ e eacts h, SymCode.into (R.symbolic src) p = .header e eacts h →
    VisitListed R src inside p a prior anyValues
  entered : ∀ V ∈ inside, ∃ e eacts est, SymCode.into (R.symbolic src) V.point = .header e eacts V.info ∧
    stateAt (R.symbolic src) (R.derives src) e = some est ∧ V.enter = est.applyAll eacts

open Classical in
/-- The visits whose loops have the point `r` in their body. -/
noncomputable def staying (inside : List (Visit (R.setting src))) (r : SPt) : List (Visit (R.setting src)) :=
  inside.filter fun V => decide (Headers.InBody R src V.point r)

private theorem mem_staying {inside : List (Visit (R.setting src))} {r : SPt} {V : Visit (R.setting src)} :
    V ∈ staying inside r ↔ V ∈ inside ∧ Headers.InBody R src V.point r := by
  simp [staying]

variable {s : StrandId} {act : ActId} {inside : List (Visit (R.setting src))} {ms : List (Machine SourcePt)}
  {p q r : SPt} {a b : ArrivalAt (R.setting src)} {prior after : SValuation → Prop}

/-- The state at a point of a loop's body has every node the loop was entered
with. -/
theorem LoopsListed.stay (rules : MeasureRules R src) (h : LoopsListed R src s act inside ms p a prior)
    {t : State (R.setting src)} (state : stateAt (R.symbolic src) (R.derives src) r = some t) :
    StaysInside inside (staying inside r) t := by
  intro V mem
  obtain ⟨old, within⟩ := mem_staying.1 mem
  obtain ⟨_, _, _, into, entered, eq⟩ := h.entered V old
  rw [eq]
  exact ⟨old, (Headers.body_grows rules.accepts rules.reads rules.laws into entered state (.inr within)).nodes⟩

/-- So has the state an inner loop is entered with. -/
theorem LoopsListed.stayOuter (rules : MeasureRules R src)
    (h : LoopsListed R src s act inside ms p a prior) {e : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo}
    {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) r = .header e eacts i)
    (state : stateAt (R.symbolic src) (R.derives src) e = some est) :
    StaysInside inside (staying inside r) (est.applyAll eacts) := by
  intro V mem
  obtain ⟨old, within⟩ := mem_staying.1 mem
  obtain ⟨_, _, _, enters, entered, eq⟩ := h.entered V old
  rw [eq]
  exact ⟨old, (Headers.body_entering rules.accepts rules.reads rules.laws enters entered into state within).nodes⟩

/-- The visits of the loops a point is in stay listed in each list that keeps
those loops. -/
private theorem listed_in {new : List (Visit (R.setting src))}
    (sub : ∀ V ∈ inside, Headers.InBody R src V.point r → V ∈ new)
    (h : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues) :
    Headers.Visits R src s act (VisitListed R src new) ms r b after anyValues := by
  intro q e eacts i est into state within
  obtain ⟨visited, previous, earlier, u, since, known, keep⟩ := h q e eacts i est into state within
  exact ⟨visited, previous, earlier, u, since,
    fun e' eacts' i' est' into' state' => sub _ (known e' eacts' i' est' into' state') within, keep⟩

theorem LoopsListed.plain (h : LoopsListed R src s act inside ms p a prior)
    (around : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues)
    (other : ∀ e eacts i, SymCode.into (R.symbolic src) r ≠ .header e eacts i) :
    LoopsListed R src s act (staying inside r) ms r b after where
  around := listed_in (fun _ mem within => mem_staying.2 ⟨mem, within⟩) around
  here := fun e eacts i into => (other e eacts i into).elim
  entered := fun V mem => h.entered V (mem_staying.1 mem).1

theorem LoopsListed.header (h : LoopsListed R src s act inside ms p a prior)
    (around : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues) {e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) r = .header e eacts i)
    (state : stateAt (R.symbolic src) (R.derives src) e = some est) :
    LoopsListed R src s act (⟨r, b, after, est.applyAll eacts, i⟩ :: staying inside r) ms r b after where
  around := listed_in (fun _ mem within => List.mem_cons_of_mem _ (mem_staying.2 ⟨mem, within⟩)) around
  here := by
    intro _ _ _ _ e' eacts' i' est' into' state'
    rw [into] at into'
    cases into'
    obtain rfl := Option.some.inj (state.symm.trans state')
    exact List.mem_cons_self
  entered := by
    intro V mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨e, eacts, est, into, state, rfl⟩
    · exact h.entered V (mem_staying.1 mem).1

private theorem keeps_any : Headers.StepKeeps R src p r anyValues anyValues :=
  fun E _ _ _ => Identities.keeps_refl E anyValues

/-- Fixed parameters of this activation. Membership is tested at the
arrival where a selection or an overlay uses it. -/
structure FormalTracking where
  row : List RowEntry
  known : List (String × FormalReads)
  used : String → Prop

def FormalTracking.live {σ : StateSetting} (t : FormalTracking) (a : ArrivalAt σ) (r : String) : Prop :=
  (∃ d, t.known.lookup r = some d) ∧ ∀ d, t.known.lookup r = some d → t.used r ∧ Unended a d

def FormalTracking.before {σ : StateSetting} (t : FormalTracking) (a b : ArrivalAt σ) : Prop :=
  Back t.known t.used a b

theorem FormalTracking.sub {σ : StateSetting} (t : FormalTracking) {a b : ArrivalAt σ}
    (back : t.before a b) : ∀ r, t.live b r → t.live a r := by
  have lasts : Lasting t.known t.used (t.live b) b := fun _ d h => h.2 d
  exact fun r h => ⟨h.1, fun d => lasts.back back r d h⟩

/-- Per-edge acts, selection and cut evidence, independent of the description proof. -/
structure EdgeSupport (R : Reader) (src : SourceProgram) (track : ActId → FormalTracking) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  acts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ act, f.readAct = act → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q b after, FormsProof.Arriving (R.symbolic src) (R.derives src) p acts st mid out q b after →
      R.OnTheWay src m prior s f p a before q b after → ActsSupport (track act).row act st acts a before ∧ (track act).before a mid
  invariantSelections : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ act, f.readAct = act →
    ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q inv site, SymCode.into (R.symbolic src) q = .invariant p acts inv site →
      R.OnTheWay src m prior s f p a before q mid (FromInput (st.applyAll acts) mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        ClauseSelections (st.applyAll acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
          (SelectionTyped (track act).row ((track act).live mid) (st.applyAll acts) u)
  enterCuts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ act, f.readAct = act → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q h, SymCode.into (R.symbolic src) q = .header p acts h →
      R.OnTheWay src m prior s f p a before q mid (FromHeader (st.applyAll acts) (st.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        HeaderCuts (track act).row ((track act).live mid) (st.applyAll acts) (st.applyAll acts) h (headerInputs (R.symbolic src) (R.derives src) q) mid u ∧
        HeaderSelections (track act).row ((track act).live mid) (R.derives src) (st.applyAll acts) h u
  nextCuts : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ act, f.readAct = act → ∀ p a before st, R.stateAt src p = some st →
    ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → R.stateAt src e = some est →
      R.OnTheWay src m prior s f p a before q mid (FromHeader (est.applyAll eacts) (st.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        HeaderCuts (track act).row ((track act).live mid) (est.applyAll eacts) (st.applyAll acts) h (headerInputs (R.symbolic src) (R.derives src) q) mid u ∧
        HeaderSelections (track act).row ((track act).live mid) (R.derives src) (est.applyAll eacts) h u
  returned : ∀ s act p a before st, R.Walked src s act (m :: prior) p a before →
    stateAt (R.symbolic src) (R.derives src) p = some st →
    ∀ a1 args a2 q b out, SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b out →
      R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    (track act).before a a1 ∧ (track act).before a1 a2 ∧ (track act).before a2 b ∧
    ∀ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ActsSupport (track act).row act st pre a before ∧
      ∀ u params result view, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
        CallReturned (R.setting src) (st.applyAll pre) info u a1 { a2 with history := view } params result →
        ReturnCuts (track act).row ((track act).live a2) (st.applyAll pre) info u a1 a2 ∧
        ActsSupport (track act).row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
          (FromCall (st.applyAll pre) info a1 a2 result.held args)

  settles : ∀ s f, Ready m s f ∨ Reader.WaitsAtGuard m s f → ∀ act, f.readAct = act → ∀ a inputs,
    R.Walked src s act (m :: prior) (SPt.of f.point) a inputs →
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
    (track act).before a (R.reading src m prior s f)

/-- What one machine gives of the edges on the way to its arrivals, of every
activation, where `track` gives the effect row of each. None of it says that a
state covers an arrival. -/
structure EdgeFacts (R : Reader) (src : SourceProgram) (track : ActId → FormalTracking) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop extends EdgeSupport R src track m prior where
  reads : InvariantReads R src m prior
  joins : JoinsEnter R src m prior
  iterates : IterationKeeps R src m prior

/-- One edge on the way to a machine's arrival continues a path that ends where
the edge begins, with what the machine gives of the edge. It takes the state at
the point reached and asks nothing of a run there. Where the last visits
before the edge are still the last ones after it, the loops the path is then
inside are listed by theirs. -/
private theorem edge_path (rules : MeasureRules R src) {track : ActId → FormalTracking} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (facts : EdgeFacts R src track m prior) {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) (same : f.readAct = act) {before : SValuation → Prop}
    (path : StatePath (R.symbolic src) (R.derives src) (track act).row act ((track act).live a) inside p a before)
    (loops : LoopsListed R src s act inside (m :: prior) p a before)
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (way : R.OnTheWay src m prior s f p a before q b after) {t : State (R.setting src)}
    (atQ : stateAt (R.symbolic src) (R.derives src) q = some t) :
    ∃ next, StatePath (R.symbolic src) (R.derives src) (track act).row act ((track act).live b) next q b after ∧
      (Headers.Visits R src s act (VisitListed R src inside) (m :: prior) q b after anyValues →
        LoopsListed R src s act next (m :: prior) q b after) := by
  obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
  obtain ⟨support, back⟩ := facts.acts _ f ready arrives _ same _ _ _ _ found _ _ _ taken _ _ _ goes way
  have path := path.fewer ((track act).sub back)
  have stay := loops.stay rules atQ
  cases goes with
  | step into =>
    exact ⟨_, .acts inside _ p q a _ _ before _ _ acts st t path found atQ taken support
        (.inl ⟨into, rfl, rfl⟩) stay,
      fun around => loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
  | join j fork inputs i into input =>
    exact ⟨_, .acts inside _ p q a mid _ before out _ acts st t path found atQ taken support
        (.inr ⟨j, fork, inputs, i, into, input, rfl, rfl⟩) stay,
      fun around => loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
  | invariant inv site into =>
    have apart := facts.joins.apart _ _ _ inv site _ into found
    obtain ⟨available, held⟩ := facts.reads.invariants _ f ready arrives _ _ _ inv site _ _ _ _ _ into found
      taken way
    exact ⟨_, .invariant inside _ p q a _ before out acts st t inv site path found atQ taken support into apart
        available held (facts.invariantSelections _ f ready arrives _ same _ _ _ _ found _ _ _ taken
          _ inv site into way) stay,
      fun around => loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
  | headerEnter info into =>
    obtain ⟨binder, summary, _⟩ := facts.joins.enters _ f ready arrives _ _ _ info _ _ _ _ _ into found
      taken way
    obtain ⟨available, ends, batch, sources⟩ := facts.reads.enters _ f ready arrives _ _ _ info _ _ _ _ _
      into found taken way
    exact ⟨_, .enters inside _ p q a _ before out acts st t info path found atQ taken support into
        ⟨binder, summary, ends, batch, sources, available, fun u input covered =>
          facts.enterCuts _ f ready arrives _ same _ _ _ _ found _ _ _ taken _ info into way u input covered⟩ stay,
      fun around => loops.header around into found⟩
  | headerNext e eacts info est into next entering =>
    obtain ⟨visited, prev, last, u, since, seen, _⟩ :=
      Headers.visits_next rules.accepts rules.reads rules.laws loops.around into next entering
        (keeps_any (R := R) (src := src))
    have since : R.Since src s f.readAct (· ≠ q) q visited prev last (m :: prior) p a before := by
      rw [same]
      exact since
    obtain ⟨unchanged, binder, counts, took, keeps⟩ := (facts.iterates _ f ready arrives _ _ _ _ _ info _ _ _ _
      _ _ into next entering found taken way).2 visited prev last since
    obtain ⟨available, batch, sources⟩ := facts.reads.goesOn _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into
      next entering found taken way
    exact ⟨_, .repeats inside _ p q e a _ prev before out last acts eacts st t est info path
        (seen _ _ _ _ into entering) found atQ entering taken support into next
        ⟨unchanged, binder, counts, took, fun y input covered =>
          facts.joins.describes _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into next entering found taken way
            prev last (traced_run (since_visit since)) unchanged y input covered (keeps y input covered),
          batch, sources, available, fun u input covered =>
          facts.nextCuts _ f ready arrives _ same _ _ _ _ found _ _ _ taken _ _ _ info _ into next entering way u
            input covered⟩
        stay (loops.stayOuter rules into entering),
      fun around => loops.header around into entering⟩

variable {x : MeasureHistory R src} {track : ActId → FormalTracking}

private theorem walkPath_at (view : Machine SourcePt → Machine SourcePt)
    (steps : ∀ k ≤ x.n, EdgeFacts R src track (view (x.ms k)) ((x.past k).map view))
    (rules : MeasureRules R src) (k : Nat) (le : k ≤ x.n)
    (walk : R.Walked src x.strand x.act (view (x.ms k) :: (x.past k).map view) p a prior) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track x.act).row x.act ((track x.act).live a) inside p a prior ∧
      LoopsListed R src x.strand x.act inside (view (x.ms k) :: (x.past k).map view) p a prior := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (view (x.ms k) :: (x.past k).map view) = ms at walk
    induction walk with
    | entry ms p sig a into arr atMachine begins =>
      obtain ⟨t, here, _⟩ := forms.state (good := R.Seen src) p a _ (.entry p sig a into arr)
      exact ⟨[], .entry p sig a t into here arr, Headers.visits_entry rules.reads into,
        fun _ _ _ is => (by rw [into] at is; cases is), fun _ mem => absurd mem List.not_mem_nil⟩
    | edge m prior f p q a b before after earlier ready arrives same step way run ih =>
      obtain ⟨inside, path, loops⟩ := ih eq
      obtain ⟨t, atQ, _⟩ := forms.state q b after run
      have around := Headers.visits_edge rules.accepts rules.reads rules.laws earlier.traced loops.around loops.here step
        run (keeps_any (R := R) (src := src))
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨next, reached, listed⟩ := edge_path rules (steps k le) ready arrives same path loops step way atQ
      exact ⟨next, reached, listed around⟩
    | returned ms p q a b before after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨inside, path, loops⟩ := ih rfl
      have trace := earlier.traced
      obtain ⟨s, atP, _⟩ := forms.state p a before (traced_run trace)
      obtain ⟨t, atQ, _⟩ := forms.state q b after
        (traced_run (Reader.Traced.returned _ _ _ _ _ _ _ _ _ _ trace back ended))
      obtain ⟨pre, info, post, into⟩ := RootsLive.return_into back
      obtain ⟨toArgs, toReturn, toEnd, cuts⟩ := (steps k le).returned _ _ _ _ _ _ earlier atP _ _ _ _ _ _ back ended
      have path := path.fewer ((track x.act).sub toArgs)
      have path := path.fewer ((track x.act).sub toReturn)
      exact ⟨_, .fewer (.returned inside _ p q a a1 a2 b before args after s t path atP atQ back
          cuts (loops.stay rules atQ)) ((track x.act).sub toEnd),
        loops.plain (Headers.visits_return rules.accepts rules.reads rules.laws trace loops.around loops.here back ended
          keeps_any) fun _ _ _ is => by rw [into] at is; cases is⟩
    | later m ms p a inputs earlier ih =>
      cases k with
      | zero => exact absurd (List.cons.inj eq).2.symm (traced_machine earlier.traced)
      | succ j =>
        have shorter : j ≤ x.n := Nat.le_trans (Nat.le_succ j) le
        have tail : (view (x.ms j) :: (x.past j).map view) = ms := by
          simp only [MeasureHistory.past, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.cons.injEq] at eq
          exact eq.2
        obtain ⟨inside, path, loops⟩ := past j (Nat.lt_succ_self j) shorter (tail ▸ earlier)
        refine ⟨inside, path, ?_, loops.here, loops.entered⟩
        have around := loops.around
        rw [tail] at around
        exact Headers.visits_later around _
    | settles m prior f a inputs earlier ready same settled valid took ih =>
      obtain ⟨inside, path, loops⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have back := (steps k le).settles _ f ready _ same a inputs earlier settled
      have path := path.fewer ((track x.act).sub back)
      exact ⟨inside, .others inside _ a _ inputs path settled.1 settled.2.1 took settled.2.2,
        Headers.visits_settles loops.around ready same settled valid took,
        fun _ _ _ into => (machine_no_header rules.reads f.point into).elim, loops.entered⟩

/-- Each point an activation's walk reaches, up to the newest machine, is
reached by a path of edges with their own evidence. -/
theorem walkPath (view : Machine SourcePt → Machine SourcePt)
    (steps : ∀ k ≤ x.n, EdgeFacts R src track (view (x.ms k)) ((x.past k).map view)) (rules : MeasureRules R src)
    (walk : R.Walked src x.strand x.act (view (x.ms x.n) :: (x.past x.n).map view) p a prior) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track x.act).row x.act ((track x.act).live a) inside p a prior := by
  obtain ⟨inside, path, _⟩ := walkPath_at (x := x) view steps rules x.n (Nat.le_refl _) walk
  exact ⟨inside, path⟩

/-- One more edge on the way to the newest machine's arrival goes on from where
such a walk ends. Whether a run reaches the arrival is left to the edge. -/
theorem walkPath_edge (view : Machine SourcePt → Machine SourcePt)
    (steps : ∀ k ≤ x.n, EdgeFacts R src track (view (x.ms k)) ((x.past k).map view)) (rules : MeasureRules R src)
    (walk : R.Walked src x.strand x.act (view (x.ms x.n) :: (x.past x.n).map view) p a prior) {f : Frame SourcePt}
    (ready : Ready (view (x.ms x.n)) x.strand f)
    (arrives : Reader.Arrives (view (x.ms x.n) :: (x.past x.n).map view) x.strand f) (same : f.readAct = x.act)
    (step : SymStep (R.symbolic src) (R.derives src) p a prior q b after)
    (way : R.OnTheWay src (view (x.ms x.n)) ((x.past x.n).map view) x.strand f p a prior q b after)
    {t : State (R.setting src)} (atQ : stateAt (R.symbolic src) (R.derives src) q = some t) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track x.act).row x.act ((track x.act).live b) inside q b after := by
  obtain ⟨_, path, loops⟩ := walkPath_at (x := x) view steps rules x.n (Nat.le_refl _) walk
  obtain ⟨next, reached, _⟩ := edge_path rules (steps x.n (Nat.le_refl _)) ready arrives same path loops step way atQ
  exact ⟨next, reached⟩

end Kernel.StateProof
