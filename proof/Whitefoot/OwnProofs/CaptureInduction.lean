module

public import Whitefoot.OwnProofs.CaptureRebuild
public import Whitefoot.SafetyProof.SelectedLanding

/-! # One assignment for a whole execution prefix

The path length is fixed first. At each turn the inputs of the earlier turns
give the arrival, the inputs of this turn give its row, and only then is the
next choice made. -/

@[expose] public section


namespace Kernel.Realized

/-- The same reading of the program with another assignment. -/
abbrev withVal {C P T : Type} (Q : Realized C P T) (val : Machine P → Frame P → Valuation) : Realized C P T :=
  { Q with val := val }

namespace InputsOn

variable {C P T : Type} [Code C P] {Q : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n N i : Nat}
  [PointReading P] [DecidableEq T]

section Longer

variable (h : Q.InputsOn ms ss n) (path : SelectedPrefix Q.code Q.env ms ss N) (le : n ≤ N)
include h

theorem staticIn : (Q.selected ms ss N).Static := by
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩ := h.checks
  exact ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩

include path

theorem rowIn (now : Q.TurnInputs (ms i)) : (Q.selected ms ss N).RealizesAt (ms i) :=
  Selected.row path h.free now.rows now.walks now.host

theorem factsIn (hi : i ≤ N) (now : Q.TurnInputs (ms i)) : (Q.selected ms ss N).SourceFacts (ms i) :=
  Selected.facts path h.free hi now.machine now.answers

include le

theorem arrivedIn (hi : i ≤ n) : (Q.selected ms ss N).Arrived (ms i) := by
  have upto := Nat.le_trans hi le
  apply SeqRun.Arrived.of_past h.staticIn (Selected.atTurn path upto) h.constants
  · intro a prior
    obtain ⟨k, lt, rfl⟩ := Selected.strict path upto prior
    exact h.rowIn path (h.turns k (Nat.lt_of_lt_of_le lt hi))
  · intro a s b edge
    obtain ⟨k, lt, rfl, rfl, rfl⟩ := Selected.crossed path upto edge
    exact Selected.carries path h.free (h.kept k (Nat.lt_of_lt_of_le lt hi))

/-- The row at the last machine is ready from its own inputs. Nothing is
asked of the edge it is about to cross. -/
theorem reachedIn (hi : i ≤ n) (now : Q.TurnInputs (ms i)) : (Q.selected ms ss N).Reached (ms i) := by
  have upto := Nat.le_trans hi le
  refine (h.arrivedIn path le hi).source (h.rowIn path now) (h.factsIn path upto now) ?_
  intro a b s here edge rest
  obtain ⟨k, hk, rfl, _, _⟩ := Selected.crossed path upto (src := s) (v := b) ⟨here, edge, rest⟩
  exact h.factsIn path (Nat.le_trans (Nat.le_of_lt hk) upto) (h.turns k (Nat.lt_of_lt_of_le hk hi))

theorem evidenceIn (lt : i < n) (arrival : (Q.selected ms ss N).Arrival (ms i)) :
    CountSteps.SourceEvidence (Q.selected ms ss N) (ms i) := by
  have t := h.turns i lt
  refine ⟨h.reachedIn path le (Nat.le_of_lt lt) t, arrival.agreed, ?_, ?_, ?_, ?_⟩
  · intro s st f store evs ctl r ran
    have run := Selected.running path r
    have both := t.keeps s st f store evs ctl (h.free.ordered run) ran
    rw [h.free.own run] at both
    exact both
  · exact fun s st f fn k b node a store evs ctl rel r =>
      t.exits s st f fn k b node a store evs ctl rel (h.free.ordered (Selected.running path r))
  · exact fun s st f store evs ctl r =>
      t.bare s st f store evs ctl (h.free.ordered (Selected.running path r))
  · exact fun s st f store evs ctl r =>
      t.starts s st f store evs ctl (h.free.ordered (Selected.running path r))

theorem arrivalIn (hi : i ≤ n) : (Q.selected ms ss N).Arrival (ms i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      have here := Selected.atTurn path (Nat.zero_le N)
      rw [path.start] at here ⊢
      exact SeqRun.Arrival.initial h.staticIn.toEntryChecks h.checks.cells here
    | succ i =>
      have upto := Nat.le_trans hi le
      have past : CountSteps.EvidenceBefore (Q.selected ms ss N) (ms (i+1)) := by
        intro a b s here edge rest
        obtain ⟨k, hk, rfl, _, _⟩ := Selected.crossed path upto (src := s) (v := b) ⟨here, edge, rest⟩
        have lt := Nat.lt_of_lt_of_le hk hi
        exact h.evidenceIn path le lt (ih k hk (Nat.le_of_lt lt))
      exact (ih i (Nat.lt_succ_self _) (Nat.le_of_lt hi)).step (src := ss i) past (h.arrivedIn path le hi)
        (Selected.carries path h.free (h.kept i hi)) (h.entries i hi) ⟨i, upto, rfl, rfl, rfl⟩

end Longer

end InputsOn
end Kernel.Realized

namespace Kernel.CaptureArrival

open CapturePrefix ReadyArrivalsProof Realized

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {Q : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource}
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {reads : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}
  {b : Body Ty} {i k n N : Nat}

/-! The histories read the program and the machines, never the assignment
stored in the realization. -/

theorem Chosen.withVal (chosen : Chosen Q ms ss tracks reads i vs) (val : Machine P → Frame P → Valuation) :
    Chosen (Q.withVal val) ms ss tracks reads i vs :=
  ⟨fun j hj a => ⟨(chosen.accounts j hj a).operands, (chosen.accounts j hj a).paths⟩, chosen.edges⟩

theorem OriginStep.withVal {m n : Machine P} {src : StepSource} {act : ActId} {old next : Valuation}
    {prior origin : Holder Ty → Loc Ty → Prop} (h : OriginStep Q m n src act old next prior origin)
    (val : Machine P → Frame P → Valuation) : OriginStep (Q.withVal val) m n src act old next prior origin := by
  cases h with
  | kept value idle => exact .kept value idle
  | entry fresh found top same point decl => exact .entry fresh found top same point decl
  | edge d k G program source turn step same read goes point leaves renews =>
    exact .edge d k G program source turn step same read goes point leaves renews

theorem TurnOrigin.withVal {act : ActId} {old next : Valuation}
    {prior origin : Holder Ty → Loc Ty → Prop} (h : TurnOrigin Q ms ss i act old next prior origin)
    (val : Machine P → Frame P → Valuation) : TurnOrigin (Q.withVal val) ms ss i act old next prior origin := by
  cases h with
  | ordinary source => exact .ordinary (source.withVal val)
  | delayed program same value wait turn found run saved point renews =>
    exact .delayed program same value wait turn found run saved point renews

theorem TurnTaken.withVal {act : ActId} {old next : Valuation}
    {prior origin : Holder Ty → Loc Ty → Prop} (h : TurnTaken Q ms ss reads i act old next prior origin)
    (val : Machine P → Frame P → Valuation) : TurnTaken (Q.withVal val) ms ss reads i act old next prior origin :=
  ⟨h.origin.withVal val, h.draws⟩

/-- The choices up to a turn, with the turn that made each of them. -/
structure Cut (Q : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource) (b : Body Ty)
    (reads : Nat → ActId → List (Nat × Nat)) (i : Nat)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation) : Prop where
  chosen : Chosen Q ms ss tracks reads i vs
  history : ∀ j < i, ∀ a, TurnTaken Q ms ss reads j a (vs j a) (vs (j+1) a) (tracks j a) (tracks (j+1) a)
  entry : ∀ a, tracks 0 a = FromArgument b (ms 0).store a
  started : ∀ a, CaptureFresh.Draws (reads 0 a) (fun _ => 0) (vs 0 a)
  steady : Steady ms tracks vs i

theorem Cut.cut (h : Cut Q ms ss b reads n tracks vs) (le : i ≤ n) : Cut Q ms ss b reads i tracks vs :=
  ⟨h.chosen.cut le, fun j lt => h.history j (Nat.lt_of_lt_of_le lt le), h.entry, h.started,
    fun j lt => h.steady j (Nat.lt_of_lt_of_le lt le)⟩

theorem Cut.withVal (h : Cut Q ms ss b reads n tracks vs) (val : Machine P → Frame P → Valuation) :
    Cut (Q.withVal val) ms ss b reads n tracks vs :=
  ⟨h.chosen.withVal val, fun j lt a => (h.history j lt a).withVal val, h.entry, h.started, h.steady⟩

/-- Every value of a cut has what holds of zero and of each integer read. -/
theorem Cut.small (h : Cut Q ms ss b reads n tracks vs) {small : Nat → Prop} (zero : small 0)
    (read : ∀ j ≤ n, ∀ a, ∀ p ∈ reads j a, small p.2) : ∀ j ≤ n, ∀ a i, small (vs j a i) := by
  intro j
  induction j with
  | zero => exact fun _ a => (h.started a).holds (read 0 (Nat.zero_le n) a) fun _ => zero
  | succ j ih =>
    exact fun le a => (h.history j le a).draws.holds (read (j+1) le a) (ih (Nat.le_of_succ_le le) a)

/-- An assignment holds the choices of a cut. -/
def Assigns (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (vs : Nat → ActId → Valuation)
    (i : Nat) : Prop :=
  ∀ j ≤ i, val (ms j) = fun f => vs j f.readAct

/-- What a program and its rows supply along one prefix. The inputs of turn `i`
are asked only after the choices up to `i` are made, and for any assignment
that holds them. No capture evidence of an edge is asked. -/
structure Supply (Q : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource) (N : Nat) (b : Body Ty)
    (reads : Nat → ActId → List (Nat × Nat)) : Prop where
  path : SelectedPrefix Q.code Q.env ms ss N
  free : Q.MemberFree
  checks : Q.run.Static
  constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true
  entries : ∀ i < N, Q.run.EntryNodes (ms (i+1))
  body : Q.prog[0]? = some b
  shape : ∀ (fn : Nat) (b : Body Ty), Q.prog[fn]? = some b → CaptureFresh.sourceShape b = true
  ordinary : ∀ (fn : Nat) (b : Body Ty), Q.prog[fn]? = some b →
    CaptureFresh.ordinaryTargets Q.tc (Q.pr fn) b = true
  starts : ∀ entry fn b, Q.nodeOf entry = some (fn, 0) → Q.prog[fn]? = some b → 0 < b.nodes.length
  consistent : ∀ act i v w, (i, v) ∈ reads 0 act → (i, w) ∈ reads 0 act → v = w
  reading : ∀ i < N, (ms (i+1)).ended = none → NextReads Q.run (ms (i+1)) (reads (i+1))
  arguments : ∀ i ≤ N, PlainArguments (ms i).store
  turns : ∀ i < N, ∀ tracks vs, Cut Q ms ss b reads i tracks vs → ∀ val, Assigns val ms vs i →
    (Q.withVal val).InputsOn ms ss i → (Q.withVal val).TurnInputs (ms i)

omit [DecidableEq Ty] in
theorem free_withVal (free : Q.MemberFree) (val : Machine P → Frame P → Valuation) :
    (Q.withVal val).MemberFree :=
  ⟨free.acts, free.launches⟩

namespace Supply

variable (s : Supply Q ms ss N b reads)
include s

theorem live_before (live : (ms i).ended = none) (le : i ≤ N) : ∀ j ≤ i, (ms j).ended = none := by
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with lt | rfl
  · cases stop : (ms j).ended with
    | none => rfl
    | some v =>
      have none_ := ExecutionEnd.final (c := Q.code) (env := Q.env) (n := ms j) (by rw [stop]; rfl) (ss j)
      rw [s.path.taken j (Nat.lt_of_lt_of_le lt le)] at none_
      cases none_
  · exact live

/-- The inputs of a prefix whose edges are kept, built turn by turn. -/
theorem inputs (cut : Cut Q ms ss b reads i tracks vs) {val : Machine P → Frame P → Valuation}
    (held : Assigns val ms vs i) {top : Nat} (near : top ≤ i + 1) (within : top ≤ N)
    (kept : ∀ j < top, CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms j) (ms (j+1)) (ss j)) :
    ∀ k ≤ top, (Q.withVal val).InputsOn ms ss k := by
  have checks : (Q.withVal val).run.Static := by
    obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩ := s.checks
    exact ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s.path.cut (Nat.zero_le N), free_withVal s.free val, checks, s.constants,
      fun _ no => (Nat.not_lt_zero _ no).elim, fun _ no => (Nat.not_lt_zero _ no).elim,
      fun _ no => (Nat.not_lt_zero _ no).elim⟩
  | succ k ih =>
    intro le
    have prior := ih (Nat.le_of_succ_le le)
    have hk : k ≤ i := by omega
    refine ⟨s.path.cut (Nat.le_trans le within), prior.free, checks, s.constants, ?_,
      fun j lt => kept j (Nat.lt_of_lt_of_le lt le),
      fun j lt => s.entries j (Nat.lt_of_lt_of_le lt (Nat.le_trans le within))⟩
    intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with older | rfl
    · exact prior.turns j older
    · exact s.turns j (Nat.lt_of_lt_of_le le within) tracks vs (cut.cut hk) val
        (fun j hj => held j (Nat.le_trans hj hk)) prior

theorem initial : ∃ tracks vs, Cut Q ms ss b reads 0 tracks vs := by
  have plain : (StartState.frame Q.code : Frame P).readAct = (StartState.frame Q.code : Frame P).act :=
    s.free.acts (Machine.start Q.code) (.refl _) { id := [], frames := [StartState.frame Q.code] }
      (List.mem_singleton.mpr rfl) (StartState.frame Q.code) (List.mem_singleton.mpr rfl)
  have arguments := s.arguments 0 (Nat.zero_le N)
  rw [s.path.start] at arguments
  have first := initial_accounts (R := Q.run) s.checks.toEntryChecks s.body plain arguments (reads 0) s.consistent
  refine ⟨fun _ act => FromArgument b (ms 0).store act, fun _ act => (first act).choose,
    ⟨?_, fun _ no => (Nat.not_lt_zero _ no).elim⟩, fun _ no => (Nat.not_lt_zero _ no).elim,
    fun _ => rfl, fun act => (first act).choose_spec.2, fun _ no => (Nat.not_lt_zero _ no).elim⟩
  intro j hj act
  obtain rfl := Nat.eq_zero_of_le_zero hj
  rw [s.path.start]
  exact (first act).choose_spec.1

/-- What a turn already chosen gives before its own step is judged. -/
theorem turnsAt (cut : Cut Q ms ss b reads i tracks vs) (lt : i < N) (live : (ms i).ended = none)
    {val : Machine P → Frame P → Valuation} (held : Assigns val ms vs i)
    (inputs : (Q.withVal val).InputsOn ms ss i) :
    Turns ((Q.withVal val).selected ms ss N) ms ss i where
  start := s.path.start
  before j hj := (s.path.cut (Nat.le_trans hj (Nat.le_of_lt lt))).reaches
  step j hj := s.path.taken j (Nat.lt_of_le_of_lt hj lt)
  goes j hj := ⟨j, Nat.lt_of_le_of_lt hj lt, rfl, rfl, rfl⟩
  live := s.live_before live (Nat.le_of_lt lt)
  reach j hj := by
    refine inputs.reachedIn (Q := Q.withVal val) s.path (Nat.le_of_lt lt) hj ?_
    exact s.turns j (Nat.lt_of_le_of_lt hj lt) tracks vs (cut.cut hj) val
      (fun k hk => held k (Nat.le_trans hk hj)) (inputs.cut hj)
  arrival j hj := inputs.arrivalIn (Q := Q.withVal val) s.path (Nat.le_of_lt lt) hj
  active _ := rfl
  calm _ _ := fun _ _ _ _ _ => rfl

/-- One turn. A step that leaves a live machine extends the choices, and a
step that ends the execution still gets its capture judgment. -/
theorem turn (cut : Cut Q ms ss b reads i tracks vs) (lt : i < N) (live : (ms i).ended = none) :
    ∃ val : Machine P → Frame P → Valuation, Assigns val ms vs i ∧
      (∀ j ≤ i, CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms j) (ms (j+1)) (ss j)) ∧
      ((ms (i+1)).ended = none → ∃ origins ws, Cut Q ms ss b reads (i+1) origins ws ∧
        ∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) := by
  have run := (s.path.cut (Nat.le_of_lt lt)).run
  let val0 := valuation ms i (fun j f => vs j f.readAct) Q.val
  have held : Assigns val0 ms vs i := fun j hj => valuation_at run hj _ _
  have inputs := s.inputs cut held (Nat.le_succ i) (Nat.le_of_lt lt)
    (cut.chosen.captures s.ordinary run Q.val) i (Nat.le_refl i)
  have turns := s.turnsAt cut lt live held inputs
  have free := free_withVal s.free val0
  have chosen : Chosen ((Q.withVal val0).selected ms ss N).toRealized ms ss tracks reads i vs :=
    cut.chosen.withVal val0
  obtain ⟨val, earlier, kept, outcome⟩ := chosen.advance_or_finish (R := (Q.withVal val0).selected ms ss N)
    run (fun j hj a => (cut.history j hj a).withVal val0) free live (s.path.taken i lt) s.shape s.ordinary
    (fun next => ⟨turns.reach i (Nat.le_refl i), turns.arrival i (Nat.le_refl i), turns.goes i (Nat.le_refl i),
      s.starts, have r := s.reading i lt next; ⟨r.same, r.silent, r.present, r.reading⟩,
      s.arguments (i+1) lt,
      turns.continuing free held cut.steady next⟩) Q.val
  refine ⟨val, earlier, kept, ?_⟩
  intro next
  rcases outcome with ⟨ended, _⟩ | ⟨_, origins, ws, result, _, same, fixed, history⟩
  · exact (ended next).elim
  refine ⟨origins, ws, ⟨result.withVal Q.val, fun j hj a => (history j hj a).withVal Q.val, ?_, ?_, ?_⟩, same⟩
  · intro a
    rw [(same 0 (Nat.zero_le i)).1]
    exact cut.entry a
  · intro a
    rw [(same 0 (Nat.zero_le i)).2]
    exact cut.started a
  · intro j hj t y look halted g mem
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with older | rfl
    · rw [(same j (Nat.le_of_lt older)).1, (same j (Nat.le_of_lt older)).2, (same (j+1) older).1,
        (same (j+1) older).2]
      exact cut.steady j older t y look halted g mem
    · rw [(same j (Nat.le_refl j)).1, (same j (Nat.le_refl j)).2]
      exact fixed g.act (turns.outstanding free held cut.steady next look halted g mem)

/-- Every live cut of the prefix has its choices. -/
theorem cuts : ∀ i ≤ N, (ms i).ended = none → ∃ tracks vs, Cut Q ms ss b reads i tracks vs := by
  intro i
  induction i with
  | zero => exact fun _ _ => s.initial
  | succ i ih =>
    intro le live
    have before := s.live_before live le i (Nat.le_succ i)
    obtain ⟨tracks, vs, cut⟩ := ih (Nat.le_of_succ_le le) before
    obtain ⟨_, _, _, next⟩ := s.turn cut le before
    obtain ⟨origins, ws, result, _⟩ := next live
    exact ⟨origins, ws, result⟩

end Supply

/-- A turn through which the activation waits: as a caller or for the host on
both sides, or in a stack that stands at a join or a guard after it. -/
def Rests (ms : Nat → Machine P) (a : ActId) (j : Nat) : Prop :=
  (a ∈ waitingActs (ms j) ∧ a ∈ waitingActs (ms (j+1))) ∨
    ∃ s y, (ms (j+1)).strand? s = some y ∧ Halted y ∧ ∃ g ∈ y.frames, g.act = a

/-- One assignment for the whole prefix. `k` is the last machine that still
runs: the end of the prefix, or the source of the step that ended it. -/
structure Covered (Q : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource) (N : Nat) (b : Body Ty)
    (reads : Nat → ActId → List (Nat × Nat)) (val : Machine P → Frame P → Valuation)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation) (k : Nat) : Prop where
  last : k ≤ N ∧ N ≤ k + 1
  live : (ms k).ended = none
  whole : (ms N).ended = none → k = N
  cut : Cut Q ms ss b reads k tracks vs
  held : Assigns val ms vs k
  inputs : (Q.withVal val).InputsOn ms ss N

theorem Supply.covered (s : Supply Q ms ss N b reads) :
    ∃ val tracks vs k, Covered Q ms ss N b reads val tracks vs k := by
  by_cases live : (ms N).ended = none
  · obtain ⟨tracks, vs, cut⟩ := s.cuts N (Nat.le_refl N) live
    have run := s.path.run
    refine ⟨valuation ms N (fun j f => vs j f.readAct) Q.val, tracks, vs, N,
      ⟨Nat.le_refl N, Nat.le_succ N⟩, live, fun _ => rfl, cut, fun j hj => valuation_at run hj _ _, ?_⟩
    exact s.inputs cut (fun j hj => valuation_at run hj _ _) (Nat.le_succ N) (Nat.le_refl N)
      (cut.chosen.captures s.ordinary run Q.val) N (Nat.le_refl N)
  · cases N with
    | zero =>
      rw [s.path.start] at live
      exact (live rfl).elim
    | succ k =>
      have before : (ms k).ended = none := by
        cases stop : (ms k).ended with
        | none => rfl
        | some v =>
          have none_ := ExecutionEnd.final (c := Q.code) (env := Q.env) (n := ms k) (by rw [stop]; rfl) (ss k)
          rw [s.path.taken k (Nat.lt_succ_self k)] at none_
          cases none_
      obtain ⟨tracks, vs, cut⟩ := s.cuts k (Nat.le_succ k) before
      obtain ⟨val, held, kept, _⟩ := s.turn cut (Nat.lt_succ_self k) before
      exact ⟨val, tracks, vs, k, ⟨Nat.le_succ k, Nat.le_refl _⟩, before, fun h => (live h).elim, cut, held,
        s.inputs cut held (Nat.le_refl _) (Nat.le_refl _) (fun j hj => kept j (Nat.le_of_lt_succ hj)) _
          (Nat.le_refl _)⟩

namespace Covered

variable {val : Machine P → Frame P → Valuation} (h : Covered Q ms ss N b reads val tracks vs k)
include h

/-- Each recorded operand has the value read at its turn. -/
theorem operands : ∀ j ≤ k, ∀ f : Frame P, ∀ x z, (x, z) ∈ reads j f.readAct → val (ms j) f (.at x) = z := by
  intro j hj f x z hit
  rw [h.held j hj]
  exact (h.cut.chosen.accounts j hj f.readAct).operands x z hit

/-- The assignment built for a shorter cut is this one on that cut. -/
theorem shorter {j : Nat} (le : j ≤ k) (outside : Machine P → Frame P → Valuation) :
    ∀ l ≤ j, valuation ms j (fun x f => vs x f.readAct) outside (ms l) = val (ms l) := by
  intro l hl
  rw [h.held l (Nat.le_trans hl le)]
  exact valuation_at (h.inputs.path.cut (Nat.le_trans le h.last.1)).run hl _ _

/-- An activation that waits through a stretch of turns has at its end the
choice it had at its start. -/
theorem rests {a : ActId} {i : Nat} : ∀ j, i ≤ j → j ≤ k → (∀ l, i ≤ l → l < j → Rests ms a l) →
    vs j a = vs i a := by
  intro j
  induction j with
  | zero =>
    intro lo _ _
    rw [Nat.eq_zero_of_le_zero lo]
  | succ j ih =>
    intro lo hk all
    rcases Nat.lt_or_eq_of_le lo with lt | same
    · have before := Nat.le_of_lt_succ lt
      refine Eq.trans ?_ (ih before (Nat.le_of_succ_le hk) fun l from_ to => all l from_ (Nat.lt_succ_of_lt to))
      rcases all j before (Nat.lt_succ_self j) with ⟨here, there⟩ | ⟨s, y, look, halted, g, mem, act⟩
      · obtain ⟨_, renew, next, _⟩ := h.cut.chosen.edges j hk
        rw [next]
        exact nextValues_wait here there
      · have fixed := (h.cut.steady j hk s y look halted g mem).1
        rw [act] at fixed
        exact fixed
    · rw [same]

/-- So a waiting frame reads one function until its activation resumes, at the
symbols no reference names too. -/
theorem waits {i j : Nat} {f g : Frame P} (le : i ≤ j) (hk : j ≤ k) (same : g.readAct = f.readAct)
    (still : ∀ l, i ≤ l → l < j → Rests ms f.readAct l) : val (ms j) g = val (ms i) f := by
  rw [h.held j hk, h.held i (Nat.le_trans le hk)]
  change vs j g.readAct = vs i f.readAct
  rw [same]
  exact h.rests j le hk still

/-- Both views read the prefix with this one function. The correspondence of
nodes and linked points, `supplied` and `marked` included, is the program
reading's and is asked for. -/
theorem views {T : Type} (calls : Realization T P) (vm : ViewMap)
    (ownToCall : ∀ pt fn j, Q.nodeOf pt = some (fn, j) → calls.site pt = some (vm.name fn, vm.node fn j))
    (callToOwn : ∀ pt name i, calls.site pt = some (name, i) → ∃ fn j, Q.nodeOf pt = some (fn, j))
    (supplied : ∀ pt a, Q.nodeOf.supplied pt = some a →
      Q.nodeOf pt = none ∧ calls.supplied pt = some (vm.name a.fn) ∧
        (a.entry = true ↔ calls.entry (vm.name a.fn) = some pt))
    (marked : ∀ pt name, calls.supplied pt = some name → ∃ a, Q.nodeOf.supplied pt = some a) :
    RunsAgree vm Q.nodeOf { calls with val } val ∧
      (∀ i < N, CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms i) (ms (i+1)) (ss i)) ∧
      ∀ i ≤ k, ∀ f : Frame P, ∀ x z, (x, z) ∈ reads i f.readAct → val (ms i) f (.at x) = z :=
  ⟨⟨ownToCall, callToOwn, fun _ _ => rfl, supplied, marked⟩, h.inputs.kept, h.operands⟩

end Covered

/-- The turn that gave an activation the histories it has: it starts from its
arguments, or a row of its own delivered them, at that row's turn or at the
turn that ended its wait. -/
inductive DeliveredAt (Q : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource) (b : Body Ty)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation) (a : ActId) :
    Nat → Prop where
  | start (origin : tracks 0 a = FromArgument b (ms 0).store a) : DeliveredAt Q ms ss b tracks vs a 0
  | entry {j : Nat} {s : StrandId} {st : Strand P} {f : Frame P} {fn : Nat} {body : Body Ty}
      (found : (ms (j+1)).strand? s = some st) (top : st.frames.head? = some f) (same : f.act = a)
      (point : Q.nodeOf f.point = some (fn, 0)) (decl : Q.prog[fn]? = some body)
      (origin : tracks (j+1) a = FromArgument body (ms (j+1)).store a) :
      DeliveredAt Q ms ss b tracks vs a (j+1)
  | row {j l : Nat} {d : RowDone C P Ty} {G : TargetMap}
      (program : d.R.toRealized = Q.withVal d.R.val) (source : d.m = ms j)
      (turn : ss j = .strand d.strand) (same : d.f.act = a) (read : d.R.val d.m d.f = vs j a)
      (goes : l ∈ d.node.succ ∨ d.node.back = some l)
      (origin : tracks (j+1) a = Arrived d l G (tracks j a) (vs (j+1) a)) :
      DeliveredAt Q ms ss b tracks vs a (j+1)
  | waited {j l start : Nat} {d : RowDone C P Ty} {p : P} {y : Strand P} {G : TargetMap}
      (program : d.R.toRealized = Q.withVal d.R.val) (wait : WaitingOn d p ms ss start j y)
      (turn : ss j = .strand d.strand) (same : d.f.act = a) (read : d.R.val d.m d.f = vs j a)
      (point : d.R.nodeOf p = some (d.fn, l))
      (origin : tracks (j+1) a = Arrived d l G (tracks j a) (vs (j+1) a)) :
      DeliveredAt Q ms ss b tracks vs a (j+1)

/-- Every history in use has one delivering turn, and no later turn changed it. -/
theorem Cut.delivered (h : Cut Q ms ss b reads n tracks vs) (a : ActId) :
    ∀ i ≤ n, ∃ j ≤ i, tracks i a = tracks j a ∧ DeliveredAt Q ms ss b tracks vs a j := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨0, Nat.le_refl 0, rfl, .start (h.entry a)⟩
  | succ i ih =>
    intro le
    have turn := (h.history i le a).origin
    generalize now : tracks (i+1) a = origin at turn
    cases turn with
    | ordinary source =>
      cases source with
      | kept _ _ =>
        obtain ⟨j, hj, same, delivered⟩ := ih (Nat.le_of_succ_le le)
        exact ⟨j, Nat.le_succ_of_le hj, same, delivered⟩
      | entry fresh found top same point decl =>
        exact ⟨i+1, Nat.le_refl _, now.symm, .entry found top same point decl now⟩
      | edge d l G program source turn step same read goes _ _ _ =>
        exact ⟨i+1, Nat.le_refl _, now.symm, .row program source turn same read goes now⟩
    | delayed program same value wait turn found run saved point _ =>
      exact ⟨i+1, Nat.le_refl _, now.symm, .waited program wait turn same value point now⟩

/-- A holder in use at a live machine has one path. Where it has that path from
a row, the row's own path and the header's equation come with it. -/
theorem Cut.path (h : Cut Q ms ss b reads n tracks vs) {i : Nat} (hi : i ≤ n) {s : StrandId} {st : Strand P}
    {g : Frame P} (found : (ms i).strand? s = some st) (mem : g ∈ speakers st.frames)
    {fn j : Nat} {c : Body Ty} {q : AState Ty} (point : Q.nodeOf.stateNode g.point = some (fn, j))
    (decl : Q.prog[fn]? = some c)
    (state : (analyzeBody Q.tc (Q.pr fn) c).pass.ins[j]? = some (some q)) :
    ∃ G, Paths (tracks i g.readAct) Q.tc (vs i g.readAct) (ms i).store
      (stackRootTy Q.prog Q.nodeOf (readFrames Q.nodeOf st.frames) (ms i).store) g.readAct G c q ∧
      ∃ t ≤ i, tracks i g.readAct = tracks t g.readAct ∧ DeliveredAt Q ms ss b tracks vs g.readAct t := by
  obtain ⟨G, paths⟩ := (h.chosen.accounts i hi g.readAct).paths s st g found mem rfl fn j c q point decl state
  exact ⟨G, paths, h.delivered g.readAct i hi⟩

end Kernel.CaptureArrival
