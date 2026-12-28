import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.MeasuredEdges
import Whitefoot.DescribeProof.MeasuredLoops

/-! # Coverage and measure typing along the trace of one activation

`MeasureSteps.measured` composes the entry and every symbolic edge up to
the newest machine of a `MeasureHistory`, which can be the one about to
launch the first overlapping member. Its premises are facts of single
edges. None of them is coverage of the destination, coverage of every run
or the typing of measures.

One valuation is carried. For each loop the activation is in, the evidence
at the last visit of its header is kept with the valuation `u` chosen there
and the stretch of the run since (`Reader.Since`), and the valuation carried
now agrees with `u` on the state on entering the loop (`OpenLoop`). -/

namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram}

/-- The same activation and execution, stopped at an earlier turn. -/
abbrev MeasureHistory.cut (x : MeasureHistory R src) (k : Nat) (le : k ≤ x.n) : MeasureHistory R src :=
  { x with
    n := k
    run := ⟨x.run.1, fun i lt => x.run.2 i (Nat.lt_of_lt_of_le lt le)⟩
    noneTaken := (recorded_turns x.run).2 x.noneTaken k le }

/-- The activation's trace at turn `k` reaches `p`. -/
def MeasureHistory.Reaches (x : MeasureHistory R src) (k : Nat) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) : Prop :=
  k ≤ x.n ∧ R.Traced src x.strand x.act (x.ms k :: (List.range k).reverse.map x.ms) p a prior

/-- What the store and the clauses give on entering a loop. -/
structure LoopEntered {σ : StateSetting} (row : List RowEntry) (derive : State σ → Obligation → Bool)
    (enter : State σ) (h : HeaderInfo) (nexts : List (State σ)) (a : ArrivalAt σ) (out : SValuation → Prop) :
    Prop where
  binder : BinderHolds σ h enter a false
  summary : ∀ u, out u → CoversUnder σ enter a u → SummaryInputs σ enter enter h u a
  ends : ReadsHeld σ enter a (enter.valueReads h.endpoints)
  batch : ReadsHeld σ (baseBatchState enter h) a ((baseBatchState enter h).readsFor h.stated)
  sources : ∀ u, out u → CoversUnder σ enter a u →
    ReadSources σ (baseBatchState enter h) u a (h.stated.flatMap Stated.readUses)
  available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter enter h a out)
  cuts : ∀ u, out u → CoversUnder σ enter a u → HeaderCuts row enter enter h nexts a u

/-- What a further iteration keeps of the last arrival `prev` at the header. -/
structure LoopRepeated {σ : StateSetting} (row : List RowEntry) (derive : State σ → Obligation → Bool)
    (enter s : State σ) (h : HeaderInfo) (nexts : List (State σ)) (prev : ArrivalAt σ)
    (a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  unchanged : UnwrittenKept σ enter h prev a
  binder : BinderHolds σ h enter a true
  next : NextBinder enter h prev a
  took : TookKept enter prev a
  summary : ∀ u, out u → CoversUnder σ s a u → SummaryInputs σ enter s h u a
  batch : ReadsHeld σ (nextBatchState s h) a
    ((nextBatchState s h).readsFor h.stated ++ (nextBatchState s h).valueReads h.endpoints)
  sources : ∀ u, out u → CoversUnder σ s a u →
    ReadSources σ (nextBatchState s h) u a (h.stated.flatMap Stated.readUses)
  available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter s h a out)
  cuts : ∀ u, out u → CoversUnder σ s a u → HeaderCuts row enter s h nexts a u

/-- The points `body q` inside the loop with header `q`. A run comes to one of
them only from another or from the header, and goes back to the header only
from one of them or from the header itself. This is of the code alone. -/
structure LoopBodies {σ : StateSetting} (c : SrcCode σ) (body : SPt → SPt → Prop) : Prop where
  entry : ∀ q p sig, SymCode.into c p = .entry sig → ¬ body q p
  enters : ∀ q r p, body q r → (p ∈ (SymCode.into c r).incoming ∨ ∃ acts, (p, acts) ∈ SymCode.nextInputs c r) →
    body q p ∨ p = q
  again : ∀ q p acts, (p, acts) ∈ SymCode.nextInputs c q → body q p ∨ p = q

/-- The facts of single edges that `MeasureSteps.measured` composes, each at
an edge the trace took. `row` is the activation's effect row. What a further
iteration keeps is asked of the visit any stretch since the header begins at. -/
structure MeasureSteps (x : MeasureHistory R src) (row : List RowEntry) : Prop where
  acts : ∀ k p a prior s, x.Reaches k p a prior → stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid prior out →
    ∀ q b after, FormsProof.Arriving (R.symbolic src) (R.derives src) p acts s mid out q b after →
      x.Reaches k q b after → ActsSupport row x.act s acts a prior
  invariant : ∀ k p a prior s, x.Reaches k p a prior → stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid prior out →
    ∀ q inv site, SymCode.into (R.symbolic src) q = .invariant p acts inv site →
      x.Reaches k q mid (FromInput (s.applyAll acts) mid out) →
      (s.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true ∧
      ReadsAvailable (R.setting src) (s.applyAll acts) mid [.rel inv.rel] out ∧
      ReadsHeld (R.setting src) (s.applyAll acts) mid ((s.applyAll acts).readsFor [.rel inv.rel])
  enters : ∀ k p a prior s, x.Reaches k p a prior → stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid prior out →
    ∀ q h, SymCode.into (R.symbolic src) q = .header p acts h →
      x.Reaches k q mid (FromHeader (s.applyAll acts) (s.applyAll acts) h mid out) →
      LoopEntered row (R.derives src) (s.applyAll acts) h (MeasuredPoint.loopStates R src q) mid out
  repeats : ∀ k p a prior s, x.Reaches k p a prior → stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid prior out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → stateAt (R.symbolic src) (R.derives src) e = some est →
      x.Reaches k q mid (FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out) →
      ∀ visited prev last, R.Since src x.strand x.act (· ≠ q) q visited prev last
          (x.ms k :: (List.range k).reverse.map x.ms) p a prior →
        LoopRepeated row (R.derives src) (est.applyAll eacts) (s.applyAll acts) h
          (MeasuredPoint.loopStates R src q) prev mid out
  returned : ∀ k p a prior s, x.Reaches k p a prior → stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ a1 args a2 q b out, SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b out →
      R.CallEnded src x.strand x.act (x.ms k :: (List.range k).reverse.map x.ms) p q a a1 args a2 →
    ∀ before info after, SymCode.into (R.symbolic src) q = .continuation p before info after →
      ActsSupport row x.act s before a prior ∧
      ∀ u params result, args u → CoversUnder (R.setting src) (s.applyAll before) a1 u →
        CallReturned (R.setting src) (s.applyAll before) info u a1 a2 params result →
        ReturnCuts row (s.applyAll before) info u a1 a2 ∧
        ActsSupport row x.act (callContinuation (R.setting src) (s.applyAll before) info) after a2
          (FromCall (s.applyAll before) info a1 a2 result.held args)

/-- The evidence kept of a loop the activation is in, whose entering state is
`enter`: the header at its last visit under the valuation `u` chosen there, the
stretch since, and that `v` agrees with `u` on `enter`, whose nodes are all
still in the state `s`. -/
structure OpenLoop (x : MeasureHistory R src) (row : List RowEntry) (ms : List (Machine SourcePt)) (q : SPt)
    (enter : State (R.setting src)) (h : HeaderInfo) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) (s : State (R.setting src)) (v : SValuation) : Prop where
  nodes : ∀ n ∈ enter.nodes, n ∈ s.nodes
  visit : ∃ visited prev last u first initial,
    R.Since src x.strand x.act (· ≠ q) q visited prev last ms p a prior ∧
    MeasuredHeader (R.derives src) enter h (MeasuredPoint.loopStates R src q) prev last u ∧
    HeaderStart row enter u first initial ∧ KeepsInputs enter u v

/-- The evidence the next edge takes, at one valuation: the point's, the
contents of the parameters' versions, and that of each loop around it. -/
structure MeasuredRun (x : MeasureHistory R src) (row : List RowEntry) (body : SPt → SPt → Prop) (p : SPt)
    (a : ArrivalAt (R.setting src)) (prior : SValuation → Prop) (s : State (R.setting src)) (v : SValuation) :
    Prop where
  point : MeasuredPoint x p a prior s v
  values : AtFormals s v (ValueAt (R.setting src) row a.store)
  loops : ∀ q e acts h est, SymCode.into (R.symbolic src) q = .header e acts h →
    stateAt (R.symbolic src) (R.derives src) e = some est → (body q p ∨ p = q) →
    OpenLoop x row x.turns q (est.applyAll acts) h p a prior s v
  /-- A loop around `p` inside another keeps the nodes of the other's entering state. -/
  nested : ∀ q e acts h est q' e' acts' h' est', SymCode.into (R.symbolic src) q = .header e acts h →
    stateAt (R.symbolic src) (R.derives src) e = some est →
    SymCode.into (R.symbolic src) q' = .header e' acts' h' →
    stateAt (R.symbolic src) (R.derives src) e' = some est' → body q q' → (body q' p ∨ p = q') →
    ∀ n ∈ (est.applyAll acts).nodes, n ∈ (est'.applyAll acts').nodes

/-- The state on entering a loop is formed before any coverage is used. -/
private theorem entering_wf (rules : MeasureRules R src) {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (enter : stateAt (R.symbolic src) (R.derives src) e = some est) : WF (est.applyAll acts) :=
  wellFormed_iff.mp (Identities.acts_ok rules.laws acts est
    (Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws e est enter)
    ((acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).header _ _ _ _ _ into enter)).2

variable {x : MeasureHistory R src} {row : List RowEntry} {body : SPt → SPt → Prop} {p r : SPt}
  {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop} {s t : State (R.setting src)}
  {v w : SValuation}

/-- An edge to a point that is no loop's header stays in the loops it is in. -/
private theorem MeasuredRun.goes (h : MeasuredRun x row body p a prior s v) (rules : MeasureRules R src)
    (bodies : LoopBodies (R.symbolic src) body) (point : MeasuredPoint x r b out t w)
    (values : AtFormals t w (ValueAt (R.setting src) row b.store)) (edge : EdgeKeeps s t v w)
    (plain : ∀ e acts info, SymCode.into (R.symbolic src) r ≠ .header e acts info)
    (inc : p ∈ (SymCode.into (R.symbolic src) r).incoming)
    (goes : ∀ q visited prev last, r ≠ q →
      R.Since src x.strand x.act (· ≠ q) q visited prev last x.turns p a prior →
      R.Since src x.strand x.act (· ≠ q) q visited prev last x.turns r b out) :
    MeasuredRun x row body r b out t w := by
  have inside : ∀ {q e acts info}, SymCode.into (R.symbolic src) q = .header e acts info → (body q r ∨ r = q) →
      r ≠ q ∧ (body q p ∨ p = q) := by
    intro q e acts info into at_
    have other : r ≠ q := by rintro rfl; exact plain _ _ _ into
    exact ⟨other, bodies.enters q r p (at_.resolve_right other) (.inl inc)⟩
  refine ⟨point, values, fun q e acts info est into enter at_ => ?_, ?_⟩
  · obtain ⟨other, before⟩ := inside into at_
    obtain ⟨nodes, visited, prev, last, u, first, initial, since, header, start, keep⟩ :=
      h.loops q e acts info est into enter before
    exact ⟨fun n hn => edge.nodes n (nodes n hn), visited, prev, last, u, first, initial,
      goes q visited prev last other since, header, start, Identities.keeps_trans keep
        (Identities.keeps_down (entering_wf rules into enter).wellFormed h.point.measured.wf.wellFormed nodes edge.keeps)⟩
  · intro q e acts info est q' e' acts' info' est' into enter into' enter' within at_
    exact h.nested q e acts info est q' e' acts' info' est' into enter into' enter' within (inside into' at_).2

/-- An arrival at the header `r` opens its loop at the valuation chosen
there, and stays in the loops around it. -/
private theorem MeasuredRun.visits (h : MeasuredRun x row body p a prior s v) (rules : MeasureRules R src)
    (bodies : LoopBodies (R.symbolic src) body) {e0 : SPt} {acts0 : List (Act (R.setting src))} {info0 : HeaderInfo}
    {est0 : State (R.setting src)} (into0 : SymCode.into (R.symbolic src) r = .header e0 acts0 info0)
    (enter0 : stateAt (R.symbolic src) (R.derives src) e0 = some est0)
    (point : MeasuredPoint x r b out t w) (values : AtFormals t w (ValueAt (R.setting src) row b.store))
    (nodes0 : ∀ n ∈ (est0.applyAll acts0).nodes, n ∈ t.nodes)
    (inc : p ∈ (SymCode.into (R.symbolic src) r).incoming ∨ ∃ acts, (p, acts) ∈ SymCode.nextInputs (R.symbolic src) r)
    (step : SymStep (R.symbolic src) (R.derives src) p a prior r b out) (run : R.Run src r b out)
    {first : ArrivalAt (R.setting src)} {initial : SValuation}
    (raw : MeasuredHeader (R.derives src) (est0.applyAll acts0) info0 (MeasuredPoint.loopStates R src r) b out w)
    (start : HeaderStart row (est0.applyAll acts0) w first initial)
    (inner : ∀ q e acts info est, SymCode.into (R.symbolic src) q = .header e acts info →
      stateAt (R.symbolic src) (R.derives src) e = some est → body q r →
      ∀ n ∈ (est.applyAll acts).nodes, n ∈ (est0.applyAll acts0).nodes)
    (link : ∀ E : State (R.setting src), WF E → (∀ n ∈ E.nodes, n ∈ s.nodes) →
      (∀ n ∈ E.nodes, n ∈ (est0.applyAll acts0).nodes) → KeepsInputs E v w) :
    MeasuredRun x row body r b out t w := by
  refine ⟨point, values, fun q e acts info est into enter at_ => ?_, ?_⟩
  · by_cases same : r = q
    · subst same
      rw [into0] at into
      cases into
      obtain rfl := Option.some.inj (enter0.symm.trans enter)
      exact ⟨nodes0, _, _, _, w, first, initial, .visit point.trace, raw, start, fun _ _ => rfl⟩
    · have within := at_.resolve_right same
      obtain ⟨nodes, visited, prev, last, u, first, initial, since, header, start, keep⟩ :=
        h.loops q e acts info est into enter (bodies.enters q r p within inc)
      have deep := inner q e acts info est into enter within
      exact ⟨fun n hn => nodes0 n (deep n hn), visited, prev, last, u, first, initial,
        .along _ _ _ _ _ _ _ since step run same, header, start,
        Identities.keeps_trans keep (link _ (entering_wf rules into enter) nodes deep)⟩
  · intro q e acts info est q' e' acts' info' est' into enter into' enter' within at_
    by_cases same : r = q'
    · subst same
      rw [into0] at into'
      cases into'
      obtain rfl := Option.some.inj (enter0.symm.trans enter')
      exact inner q e acts info est into enter within
    · exact h.nested q e acts info est q' e' acts' info' est' into enter into' enter' within
        (bodies.enters q' r p (at_.resolve_right same) inc)

private theorem traced_machine {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop} (trace : R.Traced src s act ms p a prior) :
    ms ≠ [] := by
  induction trace with
  | entry ms p sig a _ _ _ began =>
    obtain ⟨_, _, _, _, _, sub, _⟩ := began
    rintro rfl
    cases List.suffix_nil.mp sub
  | along _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later => exact List.cons_ne_nil _ _
  | settles => exact List.cons_ne_nil _ _

private theorem MeasureSteps.at_turn (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) (bodies : LoopBodies (R.symbolic src) body)
    (k : Nat) (le : k ≤ x.n) (trace : R.Traced src x.strand x.act (x.cut k le).turns p a prior) :
    ∃ s v, MeasuredRun (x.cut k le) row body p a prior s v := by
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (x.cut k le).turns = ms at trace
    induction trace with
    | entry ms p sig a into arr atMachine begins =>
      subst eq
      obtain ⟨_, point, values⟩ := MeasuredPoint.entry (x := x.cut k le) rules into arr atMachine begins
      have outside : ∀ {q e acts info}, SymCode.into (R.symbolic src) q = .header e acts info →
          ¬ (body q p ∨ p = q) := by
        rintro q e acts info header (within | rfl)
        · exact bodies.entry _ _ _ into within
        · rw [into] at header; cases header
      exact ⟨_, _, point, values row, fun _ _ _ _ _ header _ at_ => (outside header at_).elim,
        fun _ _ _ _ _ _ _ _ _ _ _ _ header _ _ at_ => (outside header at_).elim⟩
    | along ms p q a b prior after earlier step run ih =>
      subst eq
      obtain ⟨s, v, h⟩ := ih rfl
      have here := Reader.Traced.along _ _ _ _ _ _ _ earlier step run
      obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
      obtain rfl := Option.some.inj (h.point.lookup.symm.trans found)
      have support := steps.acts k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ goes ⟨le, here⟩
      cases goes with
      | step into =>
        obtain ⟨w, _, _, point, edge, values⟩ := h.point.step rules into taken
        exact ⟨_, w, h.goes rules bodies point (values row h.values support) edge
          (fun _ _ _ eq => by rw [into] at eq; cases eq) (by rw [into]; exact List.mem_singleton.2 rfl)
          fun _ _ _ _ other since => .along _ _ _ _ _ _ _ since step run other⟩
      | join j fork inputs i into input =>
        obtain ⟨_, _, _, _, _, point, edge, _, _, values⟩ := h.point.joinEdge rules into input taken
        exact ⟨_, _, h.goes rules bodies point (values row h.values support) edge
          (fun _ _ _ eq => by rw [into] at eq; cases eq)
          (by rw [into]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? input, rfl⟩)
          fun _ _ _ _ other since => .along _ _ _ _ _ _ _ since step run other⟩
      | invariant inv site into =>
        obtain ⟨apart, available, held⟩ := steps.invariant k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ into
          ⟨le, here⟩
        obtain ⟨_, _, _, _, _, point, edge, values⟩ := h.point.invariant rules sound into taken apart available held
          h.values support
        exact ⟨_, _, h.goes rules bodies point values edge
          (fun _ _ _ eq => by rw [into] at eq; cases eq) (by rw [into]; exact List.mem_singleton.2 rfl)
          fun _ _ _ _ other since => .along _ _ _ _ _ _ _ since step run other⟩
      | headerEnter info into =>
        have fact := steps.enters k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ into ⟨le, here⟩
        obtain ⟨w, acted, _, carry, edge⟩ := h.point.headerActs (info := info) rules (.inl into) taken
        have values := carry h.values support
        obtain ⟨hist, start⟩ := LoopInput.first (nexts := MeasuredPoint.loopStates R src _) acted values fact.binder
          fact.summary fact.ends fact.batch fact.sources
        obtain ⟨z, raw, saved, point, kept, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into found here acted hist fact.available start values
          (fact.cuts w acted.input acted.covered)
        have inc : p ∈ (SymCode.into (R.symbolic src) q).incoming := by rw [into]; exact List.mem_singleton.2 rfl
        have all := edge.trans kept h.point.measured.wf acted.wf
        refine ⟨_, z, h.visits rules bodies into found point after kept.nodes (.inl inc) step run raw saved ?_
          fun E wf old _ => Identities.keeps_down wf.wellFormed h.point.measured.wf.wellFormed old all.keeps⟩
        exact fun q' e acts' info' est into' enter within n hn =>
          edge.nodes n ((h.loops q' e acts' info' est into' enter (bodies.enters q' _ _ within (.inl inc))).nodes n hn)
      | headerNext e eacts info est into next entering =>
        obtain ⟨old, visited, prev, last, u, first, initial, since, before, start, keep⟩ :=
          h.loops _ _ _ _ _ into entering (bodies.again _ _ _ next)
        have fact := steps.repeats k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ _ _ into next entering ⟨le, here⟩
          visited prev last since
        obtain ⟨w, acted, _, carry, edge⟩ :=
          h.point.headerActs (info := info) rules (.inr ⟨next, _, _, here⟩) taken
        have values := carry h.values support
        have wf := entering_wf rules into entering
        obtain ⟨hist, start⟩ := before.next start wf acted (h.point.loopMember next) fact.unchanged fact.binder
          fact.next fact.took fact.summary (Identities.keeps_trans keep
            (Identities.keeps_down wf.wellFormed h.point.measured.wf.wellFormed old edge.keeps)) fact.batch fact.sources
        obtain ⟨z, raw, saved, point, kept, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into entering here acted hist fact.available start values
          (fact.cuts w acted.input acted.covered)
        refine ⟨_, z, h.visits rules bodies into entering point after kept.nodes (.inr ⟨_, next⟩) step run raw saved
          ?_ fun E wfE old deep => Identities.keeps_trans
            (Identities.keeps_down wfE.wellFormed h.point.measured.wf.wellFormed old edge.keeps)
            (Identities.keeps_down wfE.wellFormed wf.wellFormed deep kept.keeps)⟩
        exact fun q' e' acts' info' est' into' enter within =>
          h.nested q' e' acts' info' est' _ _ _ _ _ into' enter into entering within (bodies.again _ _ _ next)
    | returned ms p q a b prior after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨s, v, h⟩ := ih rfl
      obtain ⟨_, _, _, params, result, u, _, _, into, _, arg, done, _, _, _, _, point, edge, values⟩ :=
        h.point.returned rules back ended
      obtain ⟨support, rest⟩ := steps.returned k _ _ _ _ ⟨le, earlier⟩ h.point.lookup _ _ _ _ _ _ back ended
        _ _ _ into
      obtain ⟨cuts, later⟩ := rest u params result arg.input arg.covered done
      exact ⟨_, _, h.goes rules bodies point (values row h.values support cuts later) edge
        (fun _ _ _ eq => by rw [into] at eq; cases eq) (by rw [into]; exact List.mem_singleton.2 rfl)
        fun _ _ _ _ other since => .returned _ _ _ _ _ _ _ _ _ _ since back ended other⟩
    | later m ms p a prior earlier ih =>
      cases k with
      | zero => exact absurd (List.cons.inj eq).2.symm (traced_machine earlier)
      | succ j =>
        have shorter : j ≤ x.n := Nat.le_trans (Nat.le_succ j) le
        have tail : (x.cut j shorter).turns = ms := by
          simp only [MeasureHistory.turns, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.cons.injEq] at eq
          exact eq.2
        obtain ⟨s, v, h⟩ := past j (Nat.lt_succ_self j) shorter (tail ▸ earlier)
        refine ⟨s, v, h.point.later (x.cut (j + 1) le).run (x.cut (j + 1) le).noneTaken, h.values, ?_, h.nested⟩
        intro q e acts info est into enter at_
        obtain ⟨nodes, visited, prev, last, u, first, initial, since, rest⟩ := h.loops q e acts info est into enter at_
        rw [tail] at since
        refine ⟨nodes, visited, prev, last, u, first, initial, ?_, rest⟩
        rw [eq]
        exact .later _ _ _ _ _ since
    | settles m prior f a inputs earlier ready act settled valid took ih =>
      obtain ⟨s, v, h⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨point, values⟩ := MeasuredPoint.settles rules h.point ready act rfl settled valid took
      refine ⟨s, v, point, values row h.values, ?_, h.nested⟩
      intro q e acts info est into enter at_
      obtain ⟨nodes, visited, prev, last, u, first, initial, since, rest⟩ := h.loops q e acts info est into enter at_
      exact ⟨nodes, visited, prev, last, u, first, initial, .settles _ _ _ _ _ since ready act settled valid took, rest⟩

/-- Every point the activation's trace reaches, up to the newest machine, has
one valuation that covers the arrival and types what its plain facts
measure. Read `MeasuredPoint.covered` only where no later edge follows. -/
theorem MeasureSteps.measured (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) (bodies : LoopBodies (R.symbolic src) body)
    (trace : R.Traced src x.strand x.act x.turns p a prior) : ∃ s v, MeasuredRun x row body p a prior s v :=
  steps.at_turn rules sound bodies x.n (Nat.le_refl _) trace

end Kernel.StateProof
