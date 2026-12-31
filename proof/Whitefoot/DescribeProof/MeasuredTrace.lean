module

public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Headers.Carry
public import Whitefoot.DescribeProof.MeasuredEdges
public import Whitefoot.DescribeProof.MeasuredLoops
public import Whitefoot.DescribeProof.MeasuredWalk

/-! # Coverage and measure typing along the walk of one activation

`MeasureSteps.measured` composes the entry and every symbolic edge up to
the newest machine of a `MeasureHistory`, which can be the one about to
launch the first overlapping member. Each edge is on the way to a machine's
arrival (`Walked`), so its premises are what `InvariantReads`, `JoinsEnter`
and `IterationKeeps` say at each turn, with the write supports and cuts of
single edges. None of them is coverage of the destination, coverage of every
run or the typing of measures.

One valuation is carried. For each loop the activation is in, the evidence
at the last visit of its header is kept with the valuation `u` chosen there
and the stretch of the run since (`Reader.Since`), and the valuation carried
now agrees with `u` on the state on entering the loop (`Headers.Visits`). -/

@[expose] public section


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

/-- The machines before turn `k`, the newest first. -/
abbrev MeasureHistory.past (x : MeasureHistory R src) (k : Nat) : List (Machine SourcePt) :=
  (List.range k).reverse.map x.ms

/-- `P` of every arrival of the activation at a turn. -/
def MeasureHistory.AtArrivals (x : MeasureHistory R src)
    (P : Machine SourcePt → List (Machine SourcePt) → Frame SourcePt → Prop) : Prop :=
  ∀ k ≤ x.n, ∀ f, Ready (x.ms k) x.strand f → Reader.Arrives (x.ms k :: x.past k) x.strand f → f.readAct = x.act →
    P (x.ms k) (x.past k) f

/-- What `MeasureSteps.measured` takes, at each turn up to the newest. `row` is
the activation's effect row. The cuts follow the roots in `alive` and the
parameters written by the row. At clauses only mapped single selections
need evidence that their formal is among these roots.

- `reads` (#2029), `joins` (#2020), `iterates` (#2183): the conclusions of
  `InvariantsReadThere`, `JoinsAndEntries` and `LoopsGoOn` at that turn. Those
  statements take `StepStaysCovered`, so an induction that is to prove it
  needs them from the turns before instead.
- `acts`, `enterCuts`, `nextCuts` (#2240, #2199): what the writes of an edge on
  the way to an arrival, and the versions a header makes there, do to the
  contents of the parameters' versions.
- `returned` (#2240, #2199): the same of a call that ended. -/
structure MeasureSteps (x : MeasureHistory R src) (row : List RowEntry) (alive : String → Prop) : Prop where
  reads : ∀ k ≤ x.n, InvariantReads R src (x.ms k) (x.past k)
  joins : ∀ k ≤ x.n, JoinsEnter R src (x.ms k) (x.past k)
  iterates : ∀ k ≤ x.n, IterationKeeps R src (x.ms k) (x.past k)
  acts : x.AtArrivals fun m prior f => ∀ p a before s, R.stateAt src p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid before out →
    ∀ q b after, FormsProof.Arriving (R.symbolic src) (R.derives src) p acts s mid out q b after →
      R.OnTheWay src m prior x.strand f p a before q b after → ActsSupport row x.act s acts a before
  invariantTracks : x.AtArrivals fun m prior f => ∀ p a before s, R.stateAt src p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid before out →
    ∀ q inv site, SymCode.into (R.symbolic src) q = .invariant p acts inv site →
      R.OnTheWay src m prior x.strand f p a before q mid (FromInput (s.applyAll acts) mid out) →
      ClauseSelections (s.applyAll acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
        (TracksSelection row alive (s.applyAll acts))
  enterCuts : x.AtArrivals fun m prior f => ∀ p a before s, R.stateAt src p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid before out →
    ∀ q h, SymCode.into (R.symbolic src) q = .header p acts h →
      R.OnTheWay src m prior x.strand f p a before q mid (FromHeader (s.applyAll acts) (s.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (s.applyAll acts) mid u →
        HeaderCuts row alive (s.applyAll acts) (s.applyAll acts) h (MeasuredPoint.loopStates R src q) mid u ∧
        let t := headerValues (R.setting src) (R.derives src) (s.applyAll acts) h
        ClauseSelections t (HeaderInvariants.clauseNames h) (h.stated.flatMap Stated.readUses)
          (TracksSelection row alive t)
  nextCuts : x.AtArrivals fun m prior f => ∀ p a before s, R.stateAt src p = some s →
    ∀ acts mid out, ActsTaken (R.setting src) s acts a mid before out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → R.stateAt src e = some est →
      R.OnTheWay src m prior x.strand f p a before q mid (FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (s.applyAll acts) mid u →
        (∃ first initial, HeaderStart row alive (est.applyAll eacts) u first initial) →
        HeaderCuts row alive (est.applyAll eacts) (s.applyAll acts) h (MeasuredPoint.loopStates R src q) mid u ∧
        let t := headerValues (R.setting src) (R.derives src) (est.applyAll eacts) h
        ClauseSelections t (HeaderInvariants.clauseNames h) (h.stated.flatMap Stated.readUses)
          (TracksSelection row alive t)
  returned : ∀ k ≤ x.n, ∀ p a prior s, Walked R src x.strand x.act (x.ms k :: x.past k) p a prior →
    stateAt (R.symbolic src) (R.derives src) p = some s →
    ∀ a1 args a2 q b out, SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b out →
      R.CallEnded src x.strand x.act (x.ms k :: x.past k) p q a a1 args a2 →
    ∀ before info after, SymCode.into (R.symbolic src) q = .continuation p before info after →
      ActsSupport row x.act s before a prior ∧
      ∀ u params result, args u → CoversUnder (R.setting src) (s.applyAll before) a1 u →
        CallReturned (R.setting src) (s.applyAll before) info u a1 a2 params result →
        ReturnCuts row alive (s.applyAll before) info u a1 a2 ∧
        ActsSupport row x.act (callContinuation (R.setting src) (s.applyAll before) info) after a2
          (FromCall (s.applyAll before) info a1 a2 result.held args)

/-- What is kept of a visit of the loop's header `q` under the valuation `u`
chosen there: the raw header, and the coverage kept from entering the loop. -/
def HeaderSeen (R : Reader) (src : SourceProgram) (row : List RowEntry) (alive : String → Prop) (q : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) (u : SValuation) : Prop :=
  ∀ e acts h est, SymCode.into (R.symbolic src) q = .header e acts h →
    stateAt (R.symbolic src) (R.derives src) e = some est →
    ∃ first initial, MeasuredHeader (R.derives src) (est.applyAll acts) h (MeasuredPoint.loopStates R src q) a prior u ∧
      HeaderStart row alive (est.applyAll acts) u first initial

/-- The evidence the next edge takes, at one valuation: the point's, the
contents of the parameters' versions, that of this visit where the point is a
loop's header, and that of the last visit of each loop around it. -/
structure MeasuredRun (x : MeasureHistory R src) (row : List RowEntry) (alive : String → Prop) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) (s : State (R.setting src)) (v : SValuation) : Prop where
  point : MeasuredPoint x p a prior s v
  values : AtFormals s v (ValueAt (R.setting src) row alive a.store)
  seen : HeaderSeen R src row alive p a prior v
  visits : Headers.Visits R src x.strand x.act (HeaderSeen R src row alive) x.turns p a prior v

variable {x : MeasureHistory R src} {row : List RowEntry} {alive : String → Prop} {p : SPt} {a : ArrivalAt (R.setting src)}
  {prior : SValuation → Prop}

/-- No header is seen at a point of another kind. -/
private theorem seen_other {b : ArrivalAt (R.setting src)} {w : SValuation}
    (plain : ∀ e acts info, SymCode.into (R.symbolic src) p ≠ .header e acts info) : HeaderSeen R src row alive p b prior w :=
  fun e acts info _ into _ => (plain e acts info into).elim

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

theorem MeasureSteps.at_turn (steps : MeasureSteps x row alive) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (k : Nat) (le : k ≤ x.n) (trace : Walked R src x.strand x.act (x.cut k le).turns p a prior) :
    ∃ s v, MeasuredRun (x.cut k le) row alive p a prior s v := by
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (x.cut k le).turns = ms at trace
    induction trace with
    | entry ms p sig a into arr atMachine begins =>
      subst eq
      obtain ⟨_, point, values⟩ := MeasuredPoint.entry (x := x.cut k le) rules into arr atMachine begins
      exact ⟨_, _, point, values row alive, seen_other (fun _ _ _ eq => by rw [into] at eq; cases eq),
        Headers.visits_entry rules.reads into⟩
    | edge m prior f p q a b before after _ ready arrives same step way run ih =>
      obtain ⟨s, v, h⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have earlier : R.Traced src x.strand x.act (x.cut k le).turns p a before := h.point.trace
      have here : R.Traced src x.strand x.act (x.cut k le).turns q b after := .along _ _ _ _ _ _ _ earlier step run
      obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
      obtain rfl := Option.some.inj (h.point.lookup.symm.trans found)
      -- An edge that keeps the values of the state it leaves.
      have on : ∀ {w}, KeepsInputs s v w → Headers.StepKeeps R src p q v w :=
        fun keep => Headers.keeps_step h.point.lookup h.point.measured.wf.wellFormed keep
      have carry_on : ∀ {w}, Headers.StepKeeps R src p q v w →
          Headers.Visits R src x.strand x.act (HeaderSeen R src row alive) (x.cut k le).turns q b after w :=
        fun keep => Headers.visits_edge rules.accepts rules.reads rules.laws earlier h.visits
          (fun _ _ _ _ => h.seen) step run keep
      have support := steps.acts k le f ready arrives same _ _ _ _ found _ _ _ taken _ _ _ goes way
      cases goes with
      | step into =>
        obtain ⟨w, _, _, point, edge, values⟩ := h.point.step rules into taken
        exact ⟨_, w, point, values row alive h.values support,
          seen_other (fun _ _ _ eq => by rw [into] at eq; cases eq), carry_on (on edge)⟩
      | join j fork inputs i into input =>
        obtain ⟨_, _, _, _, _, point, edge, _, _, values⟩ := h.point.joinEdge rules into input taken
        exact ⟨_, _, point, values row alive h.values support,
          seen_other (fun _ _ _ eq => by rw [into] at eq; cases eq), carry_on (on edge)⟩
      | invariant inv site into =>
        have apart := (steps.joins k le).apart _ _ _ inv site _ into found
        obtain ⟨available, held⟩ := (steps.reads k le).invariants _ f ready arrives _ _ _ inv site _ _ _ _ _ into found
          taken way
        obtain ⟨_, _, _, _, _, point, edge, values⟩ := h.point.invariant rules sound into taken apart available held
          h.values support (steps.invariantTracks k le f ready arrives same _ _ _ _ found _ _ _ taken _ inv site into way)
        exact ⟨_, _, point, values, seen_other (fun _ _ _ eq => by rw [into] at eq; cases eq), carry_on (on edge)⟩
      | headerEnter info into =>
        obtain ⟨binder, summary, _⟩ := (steps.joins k le).enters _ f ready arrives _ _ _ info _ _ _ _ _ into found
          taken way
        obtain ⟨available, ends, batch, sources⟩ := (steps.reads k le).enters _ f ready arrives _ _ _ info _ _ _ _ _
          into found taken way
        obtain ⟨w, acted, _, carry, edge⟩ := h.point.headerActs (info := info) rules (.inl into) taken
        have values := carry h.values support
        have wf := wellFormed_iff.mp (Headers.body_wf rules.accepts rules.reads rules.laws into found)
        obtain ⟨hist, start⟩ := LoopInput.first (nexts := MeasuredPoint.loopStates R src _) acted values binder
          summary ends batch sources
        obtain ⟨cuts, tracked⟩ := steps.enterCuts k le f ready arrives same _ _ _ _ found _ _ _ taken _ info into way w acted.input acted.covered
        obtain ⟨z, raw, saved, point, kept, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into found here acted hist available start values cuts tracked
        refine ⟨_, z, point, after, fun e' acts' h' est' into' enter => ?_,
          carry_on (Headers.keeps_header h.point.lookup h.point.measured.wf.wellFormed into found wf.wellFormed edge kept)⟩
        rw [into] at into'
        cases into'
        obtain rfl := Option.some.inj (found.symm.trans enter)
        exact ⟨_, _, raw, saved⟩
      | headerNext e eacts info est into next entering =>
        obtain ⟨w, acted, _, carry, edge⟩ := h.point.headerActs (info := info) rules (.inr ⟨next, _, _, here⟩) taken
        obtain ⟨visited, prev, last, u, since, seen, keep⟩ :=
          Headers.visits_next rules.accepts rules.reads rules.laws h.visits into next entering (on edge)
        obtain ⟨first, initial, known, start⟩ := seen _ _ _ _ into entering
        have since : R.Since src x.strand f.readAct (· ≠ q) q visited prev last (x.ms k :: x.past k) p a before := by
          rw [same]
          exact since
        obtain ⟨unchanged, binder, counts, took, keeps⟩ := ((steps.iterates k le) _ f ready arrives _ _ _ _ _ info _ _ _ _
          _ _ into next entering found taken way).2 visited prev last since
        obtain ⟨available, batch, sources⟩ := (steps.reads k le).goesOn _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into
          next entering found taken way
        have values := carry h.values support
        have wf := wellFormed_iff.mp (Headers.body_wf rules.accepts rules.reads rules.laws into entering)
        obtain ⟨hist, start⟩ := known.next start wf acted (h.point.loopMember next) unchanged binder
          counts took
          (fun y admitted covers => (steps.joins k le).describes _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into next
            entering found taken way prev last (traced_run (since_visit since)) unchanged y admitted covers
            (keeps y admitted covers)) keep batch sources
        obtain ⟨cuts, tracked⟩ := steps.nextCuts k le f ready arrives same _ _ _ _ found _ _ _ taken _ _ _ info _ into next entering way w
            acted.input acted.covered ⟨_, _, start⟩
        obtain ⟨z, raw, saved, point, kept, after⟩ := MeasuredPoint.headerEdge (x := x.cut k le) rules sound
          rules.accepts.headers into entering here acted hist available start values cuts tracked
        refine ⟨_, z, point, after, fun e' acts' h' est' into' enter => ?_,
          carry_on (Headers.keeps_header h.point.lookup h.point.measured.wf.wellFormed into entering wf.wellFormed edge kept)⟩
        rw [into] at into'
        cases into'
        obtain rfl := Option.some.inj (entering.symm.trans enter)
        exact ⟨_, _, raw, saved⟩
    | returned ms p q a b prior after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨s, v, h⟩ := ih rfl
      obtain ⟨_, _, _, params, result, u, _, _, into, _, arg, done, _, _, _, _, point, edge, values⟩ :=
        h.point.returned rules back ended
      obtain ⟨support, rest⟩ := steps.returned k le _ _ _ _ earlier h.point.lookup _ _ _ _ _ _ back ended
        _ _ _ into
      obtain ⟨cuts, later⟩ := rest u params result arg.input arg.covered done
      exact ⟨_, _, point, values row alive h.values support cuts later,
        seen_other (fun _ _ _ eq => by rw [into] at eq; cases eq),
        Headers.visits_return rules.accepts rules.reads rules.laws earlier.traced h.visits (fun _ _ _ _ => h.seen) back ended
          (Headers.keeps_step h.point.lookup h.point.measured.wf.wellFormed edge)⟩
    | later m ms p a prior earlier ih =>
      cases k with
      | zero => exact absurd (List.cons.inj eq).2.symm (traced_machine earlier.traced)
      | succ j =>
        have shorter : j ≤ x.n := Nat.le_trans (Nat.le_succ j) le
        have tail : (x.cut j shorter).turns = ms := by
          simp only [MeasureHistory.turns, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.cons.injEq] at eq
          exact eq.2
        obtain ⟨s, v, h⟩ := past j (Nat.lt_succ_self j) shorter (tail ▸ earlier)
        refine ⟨s, v, h.point.later (x.cut (j + 1) le).run (x.cut (j + 1) le).noneTaken, h.values, h.seen, ?_⟩
        have visits := h.visits
        rw [tail] at visits
        rw [eq]
        exact Headers.visits_later visits _
    | settles m prior f a inputs earlier ready act settled valid took ih =>
      obtain ⟨s, v, h⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨point, values⟩ := MeasuredPoint.settles rules h.point ready act rfl settled valid took
      refine ⟨s, v, point, values row alive h.values, seen_other (fun e acts info into => ?_),
        Headers.visits_settles h.visits ready act settled valid took⟩
      exact machine_no_header rules.reads f.point into

/-- Every point the activation's walk reaches, up to the newest machine, has
one valuation that covers the arrival and types what its plain facts
measure. Read `MeasuredPoint.covered` only where no later edge follows. -/
theorem MeasureSteps.measured (steps : MeasureSteps x row alive) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (trace : Walked R src x.strand x.act x.turns p a prior) : ∃ s v, MeasuredRun x row alive p a prior s v :=
  steps.at_turn rules sound x.n (Nat.le_refl _) trace

/-- The evidence at a machine's arrival, from a walk that stands where the way
of the last step begins. `reads` and `joins` say that the way is a run. -/
theorem MeasureSteps.arrival (steps : MeasureSteps x row alive) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) {f : Frame SourcePt} (same : f.readAct = x.act)
    (reads : ReadsThere R src (x.ms x.n) (x.past x.n)) (joins : JoinsTake R src (x.ms x.n) (x.past x.n))
    (ready : Ready (x.ms x.n) x.strand f) (arrives : Reader.Arrives (x.ms x.n :: x.past x.n) x.strand f) {start : SPt}
    (from_ : R.StartsFrom src (x.past x.n) x.strand f start) {a0 last : ArrivalAt (R.setting src)}
    {from0 to_ : SValuation → Prop}
    (walked : Walked R src x.strand f.readAct (x.ms x.n :: x.past x.n) start a0 from0)
    (begins : R.Begins src (x.ms x.n) (x.past x.n) x.strand f start a0 from0)
    (before : a0.took = R.tookBefore src (x.past x.n) x.strand f.readAct) {t : MomentView} {ends : List Root}
    (moment : R.Moment src (x.ms x.n) (x.past x.n) x.strand f t ends)
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) start a0 from0 (SPt.of f.point) last to_)
    (settles : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last
      (R.reading src (x.ms x.n) (x.past x.n) x.strand f))
    (valid : R.ValidFrom src f.readAct (SPt.of f.point) last (R.reading src (x.ms x.n) (x.past x.n) x.strand f)) :
    ∃ s v, MeasuredRun x row alive (SPt.of f.point) (R.reading src (x.ms x.n) (x.past x.n) x.strand f) to_ s v := by
  have there := Walked.arrives reads joins ready arrives from_ walked begins before moment way settles valid
  rw [same] at there
  exact steps.measured rules sound there

end Kernel.StateProof
