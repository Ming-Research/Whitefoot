module

public import Whitefoot.OwnProofs.CaptureCalls

/-! # Choosing captures along one execution, with all its earlier cuts -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]

/-- A change to a continuing activation is made from the incoming
positions and the ordinary readings at its new point. -/
def Update (b : Body Ty) (j : Nat) (old next : Valuation) : Prop :=
  next = old ∨ ∃ picked : String → Option (Loc Ty), ∃ reads,
    CaptureFresh.sourceShape b = true ∧ CaptureFresh.compatible b j reads = true ∧
    next = CaptureFresh.renew j picked reads old

theorem FrameValues.update {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
    {j : Nat} {a : AState Ty} {s : Store} {rt : Root → Option Ty} {act : ActId}
    {old next : Valuation} (frame : FrameValues tc pr b j a s rt act old next) :
    Update b j old next := by
  cases frame with
  | kept same _ => exact .inl same
  | installed shape comp eq _ => exact .inr ⟨_, _, shape, comp, eq⟩
  | renewed shape comp _ _ _ eq => exact .inr ⟨_, _, shape, comp, eq⟩

/-- Evidence for one activation. The provenance predicate is indexed
by turn and activation by the caller of the induction. Operand records
may include repetitions and retain the actual value of each read. -/
structure Account (own : Realized C P Ty) (m : Machine P) (act : ActId)
    (tracks : Holder Ty → Loc Ty → Prop) (reads : List (Nat × Nat)) (v : Valuation) : Prop where
  operands : ∀ i z, (i, z) ∈ reads → v (.at i) = z
  paths : ∀ t st g, m.strand? t = some st → g ∈ speakers st.frames → g.readAct = act →
    ∀ fn j b a, own.nodeOf.stateNode g.point = some (fn, j) → own.prog[fn]? = some b →
    (analyzeBody own.tc (own.pr fn) b).pass.ins[j]? = some (some a) →
    ∃ G, Paths tracks own.tc v m.store
      (stackRootTy own.prog own.nodeOf (readFrames own.nodeOf st.frames) m.store) act G b a

/-- Newly created activations owe no update from a prior frame. -/
def Advances (own : Realized C P Ty) (m n : Machine P) (act : ActId) (old next : Valuation) : Prop :=
  ∀ t st g, m.strand? t = some st → g ∈ speakers st.frames → g.readAct = act →
    ∀ t' st' g', n.strand? t' = some st' → g' ∈ speakers st'.frames → g'.readAct = act →
    ∀ fn j b, own.nodeOf.stateNode g'.point = some (fn, j) → own.prog[fn]? = some b →
      Update b j old next

/-- An activation that no row of its own moved has its earlier assignment, or
the one with the ordinary operands of the node it stands at installed. -/
def Resumes (own : Realized C P Ty) (n : Machine P) (act : ActId) (old next : Valuation) : Prop :=
  next = old ∨ ∃ s st g fn k c reads, n.strand? s = some st ∧ g ∈ st.frames ∧ g.act = act ∧
    own.nodeOf g.point = some (fn, k) ∧ own.prog[fn]? = some c ∧ CaptureFresh.sourceShape c = true ∧
    CaptureFresh.compatible c k reads = true ∧
    next = CaptureFresh.renew k (fun _ => (none : Option (Loc Ty))) reads old

/-- A strand at a join or at the guard of an atomic statement. A strand that
waits for the host already stands at its continuation and has no such record. -/
inductive Halted (y : Strand P) : Prop where
  | join {ids : List StrandId} {cells : List Cell} {p : P} (mode : y.mode = .joining ids cells p)
  | guard {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {p : P} (mode : y.mode = .atomic o hd seen p)

/-- The control of a row that stops its own strand. -/
def Halts (c : Control P) : Prop :=
  ∃ p, c = .join p ∨ (∃ q, c = .joinOne q p) ∨ ∃ o hd, c = .atomicBegin o hd p

omit [PointReading P] in
theorem not_halts {c : Control P} (all : ∀ p, c ≠ .join p) (one : ∀ q p, c ≠ .joinOne q p)
    (guard : ∀ o hd p, c ≠ .atomicBegin o hd p) : ¬ Halts c := by
  rintro ⟨p, eq | ⟨q, eq⟩ | ⟨o, hd, eq⟩⟩
  · exact all p eq
  · exact one q p eq
  · exact guard o hd p eq

/-- A row whose control lets its own strand go on at `p`. -/
def GoesOn (c : Control P) (p : P) : Prop :=
  p ∈ c.continuations ∧ ¬ Halts c

/-- The turn moved no frame of the activation to another node: where the turn was
the activation's own, its stack stands halted after it. -/
def Idle (m n : Machine P) (src : StepSource) (act : ActId) : Prop :=
  ∀ s st f rest, src = .strand s → m.strand? s = some st → st.frames = f :: rest → f.act = act →
    st.mode = .run ∨ Halted st → st.pending = [] →
    ∀ y, n.strand? s = some y → (∃ g ∈ speakers y.frames, g.readAct = act) → Halted y

/-- A row that did not halt gave the next node its values: positions renewed at
that node from the ones before, and the integers read there. -/
def Renews (b : Body Ty) (k : Nat) (old next : Valuation) : Prop :=
  ∃ rs, CaptureFresh.Renews b k rs old next

omit [DecidableEq Ty] in
theorem Renews.update {b : Body Ty} {k : Nat} {old next : Valuation} (h : Renews b k old next) :
    Update b k old next := by
  obtain ⟨rs, shape, comp, picked, eq⟩ := h
  exact .inr ⟨picked, rs, shape, comp, eq⟩

variable {own : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource}
    {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
    {reads : Nat → ActId → List (Nat × Nat)}

private theorem landings_of_accounts {i : Nat} {old renew : ActId → Valuation}
    (accounts : ∀ act, Account own (ms (i+1)) act (tracks (i+1) act) (reads (i+1) act)
      (nextValues (ms i) (ms (i+1)) old renew act))
    (changes : ∀ act, Advances own (ms i) (ms (i+1)) act (old act)
      (nextValues (ms i) (ms (i+1)) old renew act)) :
    FrameLandings own.code own.env own.tc own.pr own.prog own.nodeOf (ms i) (ms (i+1)) (ss i) old renew := by
  intro t t' st st' g g' _ _ _ _ before mem after same pos fn j b a point body settled
  have dest : g' ∈ speakers st'.frames := by
    rcases pos with ⟨rest, top⟩ | ⟨rest, head, tail, _, stack, older⟩
    · rw [top]
      exact List.mem_cons_self
    · rw [stack]
      exact List.mem_cons_of_mem _ older
  obtain ⟨G, paths⟩ := (accounts g'.readAct).paths t' st' g' after dest rfl fn j b a point body settled
  have update := changes g'.readAct t st g before mem same.symm t' st' g' after dest rfl fn j b point body
  rw [← same]
  rcases update with eq | ⟨picked, rs, shape, comp, eq⟩
  · rw [eq] at paths ⊢
    exact ⟨paths.unchanged, paths.outside fun _ => rfl⟩
  · exact ⟨.installed shape comp eq (fun h hx valid _ => paths.located h hx valid), paths.outside fun _ => rfl⟩

/-- Evidence at a cut mentions only the origins and operands so far
and the edges already crossed. In particular it can supply earlier
ownership judgments to the next row without requiring its own edge. -/
structure Chosen (own : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (reads : Nat → ActId → List (Nat × Nat))
    (k : Nat) (vs : Nat → ActId → Valuation) : Prop where
  accounts : ∀ i ≤ k, ∀ act, Account own (ms i) act (tracks i act) (reads i act) (vs i act)
  edges : ∀ i < k, stepAt own.code own.env (ms i) (ss i) = some (ms (i+1)) ∧
    ∃ renew, vs (i+1) = nextValues (ms i) (ms (i+1)) (vs i) renew ∧
    ∀ act, Advances own (ms i) (ms (i+1)) act (vs i act) (vs (i+1) act)

theorem Chosen.captures {k : Nat} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss tracks reads k vs)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (run : RunTo own.code own.env ms k)
    (outside : Machine P → Frame P → Valuation) :
    ∀ i < k, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf
      (valuation ms k (fun j f => vs j f.readAct) outside) (ms i) (ms (i+1)) (ss i) := by
  intro i hi
  obtain ⟨_, renew, eq, changes⟩ := chosen.edges i hi
  have accounts := chosen.accounts (i+1) hi
  have start := valuation_at run (Nat.le_of_lt hi) (fun j f => vs j f.readAct) outside
  have finish := valuation_at run (i := i+1) hi (fun j f => vs j f.readAct) outside
  rw [eq] at changes accounts finish
  exact captures_kept_on (congrFun start) (congrFun finish) ordinary
    (landings_of_accounts (ss := ss) accounts changes)

theorem Chosen.cut {k n : Nat} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss tracks reads n vs) (le : k ≤ n) :
    Chosen own ms ss tracks reads k vs :=
  ⟨fun i hi => chosen.accounts i (Nat.le_trans hi le),
    fun i hi => chosen.edges i (Nat.lt_of_lt_of_le hi le)⟩


theorem Chosen.install {new : ActId → Valuation} {k : Nat} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss tracks reads k vs)
    (step : stepAt own.code own.env (ms k) (ss k) = some (ms (k+1)))
    (localValues : ∀ act, let v := new act;
      Account own (ms (k+1)) act (tracks (k+1) act) (reads (k+1) act) v ∧
      Advances own (ms k) (ms (k+1)) act (vs k act) v ∧
      (act ∈ waitingActs (ms k) → act ∈ waitingActs (ms (k+1)) → v = vs k act)) :
    ∃ ws, Chosen own ms ss tracks reads (k+1) ws ∧ ws (k+1) = new ∧ ∀ i ≤ k, ws i = vs i := by
  let ws := fun j => if j ≤ k then vs j else new
  have earlier (j) (le : j ≤ k) : ws j = vs j := ite_eq_left le
  have last : ws (k+1) = new := ite_eq_right (Nat.not_succ_le_self _)
  refine ⟨ws, ⟨?_, ?_⟩, last, earlier⟩
  · intro j le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [last]
      exact fun act => (localValues act).1
    · rw [earlier j (Nat.le_of_lt_succ lt)]
      exact chosen.accounts j (Nat.le_of_lt_succ lt)
  · intro j lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | before
    · subst j
      rw [last, earlier _ (Nat.le_refl _)]
      refine ⟨step, new, ?_, fun act => (localValues act).2.1⟩
      funext act
      by_cases h : act ∈ waitingActs (ms k) ∧ act ∈ waitingActs (ms (k+1))
      · rw [nextValues_wait h.1 h.2]
        exact (localValues act).2.2 h.1 h.2
      · by_cases first : act ∈ waitingActs (ms k)
        · rw [nextValues_renew (.inr (fun second => h ⟨first, second⟩))]
        · rw [nextValues_renew (.inl first)]
    · rw [earlier (j+1) before, earlier j (Nat.le_of_lt before)]
      exact chosen.edges j before

/-- Choose one result per activation. Every holder of the activation
uses it, and continuous waiting keeps the entire previous assignment. -/
theorem Chosen.extend {k : Nat} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss tracks reads k vs)
    (step : stepAt own.code own.env (ms k) (ss k) = some (ms (k+1)))
    (localValues : ∀ act, ∃ v,
      Account own (ms (k+1)) act (tracks (k+1) act) (reads (k+1) act) v ∧
      Advances own (ms k) (ms (k+1)) act (vs k act) v ∧
      (act ∈ waitingActs (ms k) → act ∈ waitingActs (ms (k+1)) → v = vs k act)) :
    ∃ ws, Chosen own ms ss tracks reads (k+1) ws ∧ ∀ i ≤ k, ws i = vs i := by
  obtain ⟨ws, result, _, earlier⟩ := chosen.install (new := fun act => (localValues act).choose)
    step (fun act => (localValues act).choose_spec)
  exact ⟨ws, result, earlier⟩

/-- At turn i the row provider may use all earlier capture judgments
under the valuation restricted to i. The induction produces a single
history working for every cut, including the empty one. -/
theorem choose_prefix {n : Nat} (start : ms 0 = Machine.start own.code)
    (steps : ∀ i < n, stepAt own.code own.env (ms i) (ss i) = some (ms (i+1)))
    (outside : Machine P → Frame P → Valuation)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (initial : ∀ act, ∃ v, Account own (ms 0) act (tracks 0 act) (reads 0 act) v)
    (advance : ∀ i < n, ∀ vs, Chosen own ms ss tracks reads i vs →
      (∀ j < i, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf
        (valuation ms i (fun k f => vs k f.readAct) outside) (ms j) (ms (j+1)) (ss j)) →
      ∀ act, ∃ v, Account own (ms (i+1)) act (tracks (i+1) act) (reads (i+1) act) v ∧
        Advances own (ms i) (ms (i+1)) act (vs i act) v ∧
        (act ∈ waitingActs (ms i) → act ∈ waitingActs (ms (i+1)) → v = vs i act)) :
    ∃ vs, Chosen own ms ss tracks reads n vs ∧
      ∀ k ≤ n,
        let val := valuation ms k (fun i f => vs i f.readAct) outside
        (∀ j < k, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val
          (ms j) (ms (j+1)) (ss j)) ∧
        ∀ i ≤ k, valuation ms n (fun j f => vs j f.readAct) outside (ms i) = val (ms i) := by
  have run (k) (le : k ≤ n) : RunTo own.code own.env ms k :=
    ⟨start, fun j hj => ⟨ss j, steps j (Nat.lt_of_lt_of_le hj le)⟩⟩
  have grow (k) (le : k ≤ n) : ∃ vs, Chosen own ms ss tracks reads k vs := by
    induction k with
    | zero =>
      refine ⟨fun _ act => (initial act).choose, ⟨?_, ?_⟩⟩
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero hi
        exact fun act => (initial act).choose_spec
      · intro i hi
        exact False.elim (Nat.not_lt_zero _ hi)
    | succ k ih =>
      have prev := Nat.le_of_succ_le le
      obtain ⟨vs, prior⟩ := ih prev
      obtain ⟨ws, chosen, _⟩ := prior.extend (steps k le)
        (advance k le vs prior (prior.captures ordinary (run k prev) outside))
      exact ⟨ws, chosen⟩
  obtain ⟨vs, chosen⟩ := grow n (Nat.le_refl _)
  refine ⟨vs, chosen, ?_⟩
  intro k le
  exact ⟨(chosen.cut le).captures ordinary (run k le) outside,
    fun _ hi => valuation_restrict (run n (Nat.le_refl _)) le hi _ outside⟩

open StartState in
/-- At turn zero the only speaker is the entry frame. Supply every
ordinary reading of that turn and use the two copies of each formal
argument to select its path, even at a loop head. -/
theorem initial_accounts {R : SeqRun C P Ty} {b : Body Ty}
    (real : R.EntryChecks) (body : R.prog[0]? = some b)
    (plain : (frame R.code : Frame P).readAct = (frame R.code : Frame P).act)
    (arguments : PlainArguments (Machine.start R.code : Machine P).store)
    (rs : ActId → List (Nat × Nat))
    (consistent : ∀ act i v w, (i, v) ∈ rs act → (i, w) ∈ rs act → v = w) :
    ∀ act, ∃ v, Account R.toRealized (Machine.start R.code) act
      (FromArgument b (Machine.start R.code : Machine P).store act) (rs act) v ∧
        CaptureFresh.Draws (rs act) (fun _ => 0) v := by
  intro act
  let v := CaptureFresh.renew 0 (fun _ => (none : Option (Loc Ty))) (rs act) (fun _ => 0)
  have comp : CaptureFresh.compatible b 0 (rs act) = true :=
    CaptureFresh.compatible_of_reads (fun _ _ _ => rfl) (consistent act)
  refine ⟨v, ⟨fun _ _ hit => CaptureFresh.formed comp (fun _ => none) (fun _ => 0) hit, ?_⟩,
    CaptureFresh.renew_draws 0 _ _ _⟩
  intro t st g found member same fn j c a point prog settled
  have one : st ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp one
  have entry : g = (frame R.code : Frame P) := List.mem_singleton.mp
    (show g ∈ [frame R.code] from member)
  subst g
  rw [plain] at same
  subst act
  have atStart : R.nodeOf.stateNode (frame R.code : Frame P).point = some (0, 0) := by
    change R.nodeOf.stateNode (Code.entry R.code) = _
    unfold NodeMap.stateNode
    rw [real.point]
    rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans atStart))
  have sameBody := Option.some.inj (prog.symm.trans body)
  subst c
  obtain ⟨base, first, hb, state, paths⟩ := initial_paths real arguments v
  have eq := Option.some.inj (hb.symm.trans body)
  subst base
  have eq := Option.some.inj (state.symm.trans (Realized.stateAt_of (R := R) body settled))
  subst first
  exact ⟨_, paths⟩

/-- On every cut the shared assignment supplies the two views, the
operand equations and all crossed edge judgments. -/
theorem Chosen.views {n k : Nat} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss tracks reads n vs) (start : ms 0 = Machine.start own.code)
    (le : k ≤ n) (calls : Realization Ty P) (vm : ViewMap)
    (ownToCall : ∀ pt fn j, own.nodeOf pt = some (fn, j) → calls.site pt = some (vm.name fn, vm.node fn j))
    (callToOwn : ∀ pt name i, calls.site pt = some (name, i) → ∃ fn j, own.nodeOf pt = some (fn, j))
    (supplied : ∀ pt a, own.nodeOf.supplied pt = some a →
      own.nodeOf pt = none ∧ calls.supplied pt = some (vm.name a.fn) ∧
        (a.entry = true ↔ calls.entry (vm.name a.fn) = some pt))
    (marked : ∀ pt name, calls.supplied pt = some name → ∃ a, own.nodeOf.supplied pt = some a)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (outside : Machine P → Frame P → Valuation) :
    let val := valuation ms k (fun i f => vs i f.readAct) outside
    RunsAgree vm own.nodeOf { calls with val } val ∧
      (∀ i < k, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val
        (ms i) (ms (i+1)) (ss i)) ∧
      ∀ i ≤ k, ∀ f : Frame P, ∀ x z, (x, z) ∈ reads i f.readAct → val (ms i) f (.at x) = z := by
  have cut := chosen.cut le
  have run : RunTo own.code own.env ms k := ⟨start, fun i hi => ⟨ss i, (cut.edges i hi).1⟩⟩
  refine ⟨views_agree own calls vm ownToCall callToOwn supplied marked ms k (fun i f => vs i f.readAct) outside,
    cut.captures ordinary run outside, ?_⟩
  intro i hi f x z hit
  have eq := valuation_at run hi (fun j g => vs j g.readAct) outside
  exact (congrFun (congrFun eq f) (.at x)).trans ((cut.accounts i hi f.readAct).operands x z hit)

end Kernel.CaptureArrival
