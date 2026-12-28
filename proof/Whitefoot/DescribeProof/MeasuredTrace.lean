import Whitefoot.DescribeProof.ClauseReads.RootsCounter
import Whitefoot.DescribeProof.ClauseReads.RootsSites
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.MeasuredEdges
import Whitefoot.DescribeProof.MeasuredLoops

/-! # Coverage and measure typing along the trace of one activation

`MeasureSteps.measured` composes the entry and every symbolic edge up to
the newest machine of a `MeasureHistory`, which can be the one about to
launch the first overlapping member. Its premises are facts of single
edges. None of them is coverage of the destination, coverage of every run
or the typing of measures. -/

namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram}

section HeaderPoints
open DescribeProof.Formed

private theorem header_class {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {code : Source}
    {f : SourceFn} {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {y e : SPt} {acts : List (Act σ)} {info : HeaderInfo}
    (mem : (y, .header e acts info) ∈ (buildFn prm sp code f settled).table) :
    tagClass y.tag = 1 ∨ tagClass y.tag = 4 := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, _, mem⟩ | ⟨q, part, _, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · exact .inl (entryChain_class mem)
  · cases eq
  · rcases chainOf_kinds f (sp.localInvariant f) e _ mem with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq
  · rcases headerPart_point found mem with ⟨_, four, _⟩ | ⟨_, _, _, eq⟩
    · exact .inr four
    · cases eq
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

/-- No machine stands at a loop's header, so other sources never change an
arrival there. -/
private theorem machine_no_header (reads : R.Reads src) (pt : SourcePt) {e : SPt}
    {acts : List (Act (R.setting src))} {info : HeaderInfo}
    (into : SymCode.into (R.symbolic src) (SPt.of pt) = .header e acts info) : False := by
  have off : tagClass (SPt.of pt).tag = 0 ∨ tagClass (SPt.of pt).tag = 2 := by
    unfold SPt.of
    dsimp only
    split
    · exact .inr (by decide)
    · exact .inl (by decide)
  have mem := RootsLive.into_listed reads into (fun eq => by cases eq)
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, table, _, _⟩ := part_nexts R src f
  rw [table] at mem
  obtain ⟨_, entry, _⟩ := reads.entry f hf
  rcases header_class entry mem with c | c <;> rcases off with o | o <;> rw [o] at c <;> cases c

end HeaderPoints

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

/-- What a further iteration keeps of the arrival `prev` before it. The
valuations of `prev` are compared only through the entering state's nodes. -/
structure LoopRepeated {σ : StateSetting} (row : List RowEntry) (derive : State σ → Obligation → Bool)
    (enter s : State σ) (h : HeaderInfo) (nexts : List (State σ)) (prev : ArrivalAt σ) (last : SValuation → Prop)
    (a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  unchanged : UnwrittenKept σ enter h prev a
  binder : BinderHolds σ h enter a true
  next : NextBinder enter h prev a
  took : TookKept enter prev a
  step : ∀ u, out u → CoversUnder σ s a u → SummaryInputs σ enter s h u a ∧
    ∀ z, last z → CoversUnder σ (header σ derive enter h) prev z → KeepsInputs enter z u
  batch : ReadsHeld σ (nextBatchState s h) a
    ((nextBatchState s h).readsFor h.stated ++ (nextBatchState s h).valueReads h.endpoints)
  sources : ∀ u, out u → CoversUnder σ s a u →
    ReadSources σ (nextBatchState s h) u a (h.stated.flatMap Stated.readUses)
  available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter s h a out)
  cuts : ∀ u, out u → CoversUnder σ s a u → HeaderCuts row enter s h nexts a u

/-- The facts of single edges that `MeasureSteps.measured` composes, each at
an edge the trace took. `row` is the activation's effect row. A further
iteration names the visit of the header before it at an earlier turn. -/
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
      ∃ j prev last, j < k ∧ x.Reaches j q prev last ∧
        LoopRepeated row (R.derives src) (est.applyAll eacts) (s.applyAll acts) h
          (MeasuredPoint.loopStates R src q) prev last mid out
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

/-- The evidence the next edge takes. At a loop's header it includes the raw
header at this very valuation and the coverage kept from entering the loop. -/
structure MeasuredRun (x : MeasureHistory R src) (row : List RowEntry) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) (s : State (R.setting src)) (v : SValuation) : Prop where
  point : MeasuredPoint x p a prior s v
  values : AtFormals s v (ValueAt (R.setting src) row a.store)
  visit : ∀ e acts h est, SymCode.into (R.symbolic src) p = .header e acts h →
    stateAt (R.symbolic src) (R.derives src) e = some est →
    ∃ first initial, MeasuredHeader (R.derives src) (est.applyAll acts) h (MeasuredPoint.loopStates R src p) a prior v ∧
      HeaderStart row (est.applyAll acts) v first initial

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

/-- The state on entering a loop is formed before any coverage is used. -/
private theorem entering_wf (rules : MeasureRules R src) {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {est t : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (enter : stateAt (R.symbolic src) (R.derives src) e = some est)
    (here : stateAt (R.symbolic src) (R.derives src) q = some t) : WF (est.applyAll acts) := by
  have ok := FormalsApart.formed_nexts (acceptedCodeFormed R src rules.accepts rules.reads) here
  rw [into] at ok
  simp only [Into.formedIn, enter, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
  exact wellFormed_iff.mp (Identities.acts_ok rules.laws acts est
    (Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws e est enter) ok.1.1.1).2

variable {x : MeasureHistory R src} {row : List RowEntry} {p : SPt} {a : ArrivalAt (R.setting src)}
  {prior : SValuation → Prop}

private theorem MeasureSteps.at_turn (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) (k : Nat) (le : k ≤ x.n)
    (trace : R.Traced src x.strand x.act (x.cut k le).turns p a prior) :
    ∃ s v, MeasuredRun (x.cut k le) row p a prior s v := by
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (x.cut k le).turns = ms at trace
    induction trace with
    | entry ms p sig a into arr atMachine begins =>
      subst eq
      obtain ⟨_, point, values⟩ := MeasuredPoint.entry (x := x.cut k le) rules into arr atMachine begins
      exact ⟨_, _, point, values row, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
    | along ms p q a b prior after earlier step run ih =>
      subst eq
      obtain ⟨s, v, h⟩ := ih rfl
      have here := Reader.Traced.along _ _ _ _ _ _ _ earlier step run
      obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
      obtain rfl := Option.some.inj (h.point.lookup.symm.trans found)
      have support := steps.acts k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ goes ⟨le, here⟩
      cases goes with
      | step into =>
        obtain ⟨w, _, _, point, _, values⟩ := h.point.step rules into taken
        exact ⟨_, w, point, values row h.values support, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
      | join j fork inputs i into input =>
        obtain ⟨_, _, _, _, _, point, _, _, _, values⟩ := h.point.joinEdge rules into input taken
        exact ⟨_, _, point, values row h.values support, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
      | invariant inv site into =>
        obtain ⟨apart, available, held⟩ := steps.invariant k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ into
          ⟨le, here⟩
        obtain ⟨_, _, _, _, _, point, _, values⟩ := h.point.invariant rules sound into taken apart available held
          h.values support
        exact ⟨_, _, point, values, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
      | headerEnter info into =>
        have fact := steps.enters k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ into ⟨le, here⟩
        obtain ⟨w, acted, _, carry, _⟩ := h.point.headerActs (info := info) rules (.inl into) taken
        have values := carry h.values support
        obtain ⟨hist, start⟩ := LoopInput.first (nexts := MeasuredPoint.loopStates R src _) acted values fact.binder
          fact.summary fact.ends fact.batch fact.sources
        obtain ⟨z, raw, saved, point, _, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into found here acted hist fact.available start values
          (fact.cuts w acted.input acted.covered)
        refine ⟨_, z, point, after, fun e acts' h' est into' enter => ?_⟩
        rw [into] at into'
        cases into'
        obtain rfl := Option.some.inj (found.symm.trans enter)
        exact ⟨_, _, raw, saved⟩
      | headerNext e eacts info est into next entering =>
        obtain ⟨j, prev, last, lt, ⟨_, old⟩, fact⟩ := steps.repeats k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken
          _ _ _ _ _ into next entering ⟨le, here⟩
        obtain ⟨t, u, visited⟩ := past j lt (Nat.le_trans (Nat.le_of_lt lt) le) old
        obtain ⟨first, initial, before, start⟩ := visited.visit _ _ _ _ into entering
        obtain ⟨w, acted, _, carry, _⟩ := h.point.headerActs (info := info) rules (.inr ⟨next, _, _, here⟩) taken
        have values := carry h.values support
        obtain ⟨hist, start⟩ := before.next start (entering_wf rules into entering visited.point.lookup) acted
          (h.point.loopMember next) fact.unchanged fact.binder fact.next fact.took
          (fun u hu cu => (fact.step u hu cu).1)
          ((fact.step w acted.input acted.covered).2 u before.raw.input before.raw.covered) fact.batch fact.sources
        obtain ⟨z, raw, saved, point, _, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into entering here acted hist fact.available start values
          (fact.cuts w acted.input acted.covered)
        refine ⟨_, z, point, after, fun e' acts' h' est' into' enter => ?_⟩
        rw [into] at into'
        cases into'
        obtain rfl := Option.some.inj (entering.symm.trans enter)
        exact ⟨_, _, raw, saved⟩
    | returned ms p q a b prior after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨s, v, h⟩ := ih rfl
      obtain ⟨_, _, _, params, result, u, _, _, into, _, arg, done, _, _, _, _, point, _, values⟩ :=
        h.point.returned rules back ended
      obtain ⟨support, rest⟩ := steps.returned k _ _ _ _ ⟨le, earlier⟩ h.point.lookup _ _ _ _ _ _ back ended
        _ _ _ into
      obtain ⟨cuts, later⟩ := rest u params result arg.input arg.covered done
      exact ⟨_, _, point, values row h.values support cuts later, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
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
        exact ⟨s, v, h.point.later (x.cut (j + 1) le).run (x.cut (j + 1) le).noneTaken, h.values, h.visit⟩
    | settles m prior f a inputs earlier ready act settled valid took ih =>
      obtain ⟨s, v, h⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨point, values⟩ := MeasuredPoint.settles rules h.point ready act rfl settled valid took
      exact ⟨s, v, point, values row h.values, fun _ _ _ _ into _ => (machine_no_header rules.reads f.point into).elim⟩

/-- Every point the activation's trace reaches, up to the newest machine, has
one valuation that covers the arrival and types what its plain facts
measure. Read `MeasuredPoint.covered` only where no later edge follows. -/
theorem MeasureSteps.measured (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (trace : R.Traced src x.strand x.act x.turns p a prior) : ∃ s v, MeasuredRun x row p a prior s v :=
  steps.at_turn rules sound x.n (Nat.le_refl _) trace

end Kernel.StateProof
