module

public import Whitefoot.OwnProofs.CaptureFrames

/-! # Keep the chosen path histories with the values at each turn -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {own : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource}
  {reads : Nat → ActId → List (Nat × Nat)} {b : Body Ty}
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop} {vs : Nat → ActId → Valuation}

/-- How the history at the destination was obtained. A suspended
activation or a resume keeps its provenance even if fresh ordinary
operands are read. Only a new activation starts from arguments. -/
inductive OriginStep (own : Realized C P Ty) (m n : Machine P) (src : StepSource)
    (act : ActId) (old next : Valuation) (prior : Holder Ty → Loc Ty → Prop) :
    (Holder Ty → Loc Ty → Prop) → Prop where
  | kept (value : Resumes own n act old next) (idle : Idle m n src act) : OriginStep own m n src act old next prior prior
  | entry {s : StrandId} {st : Strand P} {f : Frame P} {fn : Nat} {body : Body Ty}
      (fresh : ∀ y ∈ m.strands, ∀ g ∈ y.frames, g.act ≠ act)
      (found : n.strand? s = some st) (top : st.frames.head? = some f) (same : f.act = act)
      (point : own.nodeOf f.point = some (fn, 0)) (decl : own.prog[fn]? = some body) :
      OriginStep own m n src act old next prior (FromArgument body n.store act)
  | edge (d : RowDone C P Ty) (k : Nat) (G : TargetMap)
      (program : d.R.toRealized = { own with val := d.R.val })
      (source : d.m = m) (turn : src = .strand d.strand) (step : d.R.Goes d.m (.strand d.strand) n)
      (same : d.f.act = act) (read : d.R.val d.m d.f = old)
      (goes : k ∈ d.node.succ ∨ d.node.back = some k)
      {p : P} (point : d.R.nodeOf p = some (d.fn, k)) (leaves : GoesOn d.ctl p) (renews : Renews d.b k old next) :
      OriginStep own m n src act old next prior (Arrived d k G prior next)

/-- The account and the incoming history use the very same assignment. -/
structure Landing (own : Realized C P Ty) (m n : Machine P) (src : StepSource)
    (act : ActId) (old : Valuation) (prior : Holder Ty → Loc Ty → Prop)
    (rs : List (Nat × Nat)) (next : Valuation) (origin : Holder Ty → Loc Ty → Prop) : Prop where
  account : Account own n act origin rs next
  update : Advances own m n act old next
  waiting : act ∈ waitingActs m → act ∈ waitingActs n → next = old
  history : OriginStep own m n src act old next prior origin
  draws : CaptureFresh.Draws rs old next

/-- Extract the source of a row renewal from the same completed
row used for the caller's account. -/
theorem Landing.continued (d : RowDone C P Ty) {n : Machine P} {rest : List (Frame P)}
    {dest : Strand P} {p : P} {previous rs : List (Nat × Nat)} {prior : Holder Ty → Loc Ty → Prop}
    (account : Account d.R.toRealized d.m d.f.act prior previous (d.R.val d.m d.f))
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some dest)
    (move : Continued d n dest p rest) (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p) (leaves : GoesOn d.ctl p)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ rs → CaptureFresh.freshAt d.b k i = true)
    (same : ∀ i z w, (i, z) ∈ rs → (i, w) ∈ rs → z = w) :
    ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) d.f.act (d.R.val d.m d.f)
      prior rs v origin := by
  obtain ⟨k, G, next, point, landed, update, waiting, renews⟩ :=
    Account.continue_row d account free before after step stack found move goes shape fresh same
  obtain ⟨j, pos, edge⟩ := goes
  have equal := (Prod.mk.inj (Option.some.inj (point.symm.trans pos))).2
  subst j
  exact ⟨next, Arrived d k G prior next, landed, update, waiting,
    .edge d k G rfl rfl rfl step rfl rfl (RowControl.edge_cases edge) pos leaves ⟨rs, renews⟩, renews.draws⟩

section Frames

variable {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
  {origins : ActId → Holder Ty → Loc Ty → Prop}

/-- A row that advances its frame or pushes a callee accounts for
the entire destination stack. Only the new frame starts a history. -/
theorem Continued.land {d : RowDone C P Ty} {n : Machine P} {dest : Strand P}
    {p : P} {rest : List (Frame P)} (move : Continued d n dest p rest)
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some dest)
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p) (leaves : GoesOn d.ctl p)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ future d.f.act →
      CaptureFresh.freshAt d.b k i = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = []) (arguments : PlainArguments n.store)
    (calls : ∀ entry args ds callee, d.ctl = .call entry args ds p →
      dest.frames.head? = some callee → callee.point = entry ∧
      dest.mode = .run ∧ ∀ i c, d.R.nodeOf entry = some (i, 0) → d.R.prog[i]? = some c → 0 < c.nodes.length) :
    ∀ g ∈ dest.frames, ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
      (old g.act) (origins g.act) (future g.act) v origin := by
  have plain := free.stack after found
  have previous (g) (mem : g ∈ d.st.frames) :
      Account d.R.toRealized d.m g.act (origins g.act) (past g.act) (d.R.val d.m g) := by
    rw [values g mem]
    exact accounts _
  have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  have current := Landing.continued d (previous d.f top) free before after step stack found move
    goes leaves shape fresh (same d.f.act)
  rw [values d.f top] at current
  have older (g) (mem : g ∈ rest) :=
    Account.suspended d (previous g (by rw [stack]; exact List.mem_cons_of_mem _ mem))
      free before after step stack found move goes mem
  have saved (g) (mem : g ∈ rest) (wait : g.act ∈ waitingActs n) :
      ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
        (old g.act) (origins g.act) (future g.act) v origin := by
    have both := older g mem
    rw [values g (by rw [stack]; exact List.mem_cons_of_mem _ mem)] at both
    rw [silent _ wait]
    exact ⟨_, _, both.1, both.2, fun _ _ => rfl,
      .kept (.inl rfl) (.below (R := d.R) before d.running.2.2.1 stack mem), .same _ _⟩
  intro g mem
  have id := plain g mem
  cases move with
  | moved frames _ =>
    rw [frames, List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact current
    · apply saved g tail
      rw [← id]
      exact waiting_below (f := { d.f with point := p }) found (by rw [speakers_plain plain, frames]) tail
  | @called callee entry args ds call frames act store =>
    rw [frames, List.mem_cons, List.mem_cons] at mem
    rcases mem with head | rfl | tail
    · subst g
      obtain ⟨start, mode, starts⟩ := calls _ _ _ callee call (by rw [frames]; rfl)
      obtain ⟨i, c, next, point, body, account, update, wait, draws⟩ :=
        callee_account d free before after call stack step found frames act start mode store starts
          (same callee.act) arguments (old callee.act)
      rw [← start] at point
      refine ⟨next, _, account, update, wait, .entry ?_ found ?_ rfl point body, draws⟩
      · intro y hy h hh
        rw [act]
        exact Hold.act_ne_called d.reached hy hh _
      · rw [frames]; rfl
    · exact current
    · apply saved g tail
      rw [← id]
      exact waiting_below (f := callee) (rest := { d.f with point := p } :: rest) found
        (by rw [speakers_plain plain, frames]) (List.mem_cons_of_mem _ tail)

/-- The returning activation leaves the stack. Read the site of each
remaining caller from its earlier frame agreement. -/
theorem return_landings {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {m1 : Machine P} {g : Frame P} {rest : List (Frame P)}
    {store : Store} {evs : List RowEvent} {r : List Owned} {e : List Effect}
    {dest : Strand P}
    (accounts : ∀ act, Account R.toRealized m act (origins act) (past act) (old act))
    (values : ∀ h ∈ st.frames, R.val m h = old h.act) (live : m.ended = none)
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (prior : R.AgreedRun m)
    (run : R.Running m s st f) (stack : st.frames = f :: g :: rest)
    (res : R.result m st f = .ok store evs (.ret r))
    (step : applyControl R.env (m.afterRow s store evs)
      { st with steps := st.steps + 1, frames := f :: g :: rest } f (g :: rest) (.ret r)
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m1 e)
    (after : Reaches R.code R.env (Machine.start R.code) (commit m1 e))
    (found : (commit m1 e).strand? s = some dest) (remaining : dest.frames = g :: rest)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (fresh : ∀ h ∈ dest.frames, ∀ fn j b, R.nodeOf h.point = some (fn, j) →
      R.prog[fn]? = some b → ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs (commit m1 e), future act = []) :
    ∀ h ∈ dest.frames, ∃ next, Landing R.toRealized m (commit m1 e) (.strand s) h.act
      (old h.act) (origins h.act) (future h.act) next (origins h.act) := by
  intro h mem
  have tail : h ∈ g :: rest := remaining ▸ mem
  have was : h ∈ st.frames := by rw [stack]; exact List.mem_cons_of_mem _ tail
  obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := prior.share live s st run.2.2.1 h was
  have account := accounts h.act
  rw [← values h was] at account ⊢
  obtain ⟨next, kept, update, wait, value, draws⟩ := Account.after_return (R := R) account free before
    reach prior run stack res step after found remaining tail point body state (shape fn b body)
    (fresh h mem fn j b point body) (same h.act) (silent h.act)
  exact ⟨next, kept, update, wait,
    .kept value (.below (R := R) before run.2.2.1 stack tail), draws⟩

end Frames

/-- Host termination records the status without changing any frame
or its store. The entire assignment and the provenance survive. -/
theorem Landing.terminate {m n : Machine P} {act : ActId} {v : Valuation}
    {prior : Holder Ty → Loc Ty → Prop} {rs : List (Nat × Nat)}
    (account : Account own m act prior rs v)
    (step : stepAt own.code own.env m .terminate = some n) :
    Landing own m n .terminate act v prior [] v prior := by
  have kept : n.strands = m.strands ∧ n.store = m.store := by
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first | contradiction | (cases step; exact ⟨rfl, rfl⟩)
  refine ⟨⟨by simp, ?_⟩, ?_, fun _ _ => rfl, .kept (.inl rfl) (fun _ _ _ _ turn => nomatch turn), .same _ _⟩
  · intro s st f found member same fn j c a point body state
    unfold Machine.strand? at found
    rw [kept.1] at found
    rw [kept.2]
    exact account.paths s st f found member same fn j c a point body state
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inl rfl

/-- An activation absent from the destination has no frame requesting
a path or an update. -/
theorem Landing.absent {m n : Machine P} {act : ActId} {v : Valuation}
    {prior : Holder Ty → Loc Ty → Prop} {src : StepSource}
    (absent : ∀ st ∈ n.strands, ∀ f ∈ speakers st.frames, f.readAct ≠ act) :
    Landing own m n src act v prior [] v prior := by
  refine ⟨⟨by simp, ?_⟩, ?_, fun _ _ => rfl, .kept (.inl rfl) ?_, .same _ _⟩
  · intro _ st f found mem eq
    exact (absent st (List.mem_of_find?_eq_some found) f mem eq).elim
  · intro _ _ _ _ _ _ _ st f found mem eq
    exact (absent st (List.mem_of_find?_eq_some found) f mem eq).elim
  · intro _ _ _ _ _ _ _ _ _ _ y found ⟨g, mem, eq⟩
    exact (absent y (List.mem_of_find?_eq_some found) g mem eq).elim

structure TrackedPrefix (own : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (b : Body Ty) (reads : Nat → ActId → List (Nat × Nat)) (k : Nat)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation) : Prop where
  chosen : Chosen own ms ss tracks reads k vs
  entry : ∀ act, tracks 0 act = FromArgument b (ms 0).store act
  history : ∀ i < k, ∀ act, OriginStep own (ms i) (ms (i+1)) (ss i) act (vs i act) (vs (i+1) act)
    (tracks i act) (tracks (i+1) act)

theorem TrackedPrefix.cut {k n : Nat} (prefixRun : TrackedPrefix own ms ss b reads n tracks vs)
    (le : k ≤ n) : TrackedPrefix own ms ss b reads k tracks vs :=
  ⟨prefixRun.chosen.cut le, prefixRun.entry, fun i lt => prefixRun.history i (Nat.lt_of_lt_of_le lt le)⟩

theorem TrackedPrefix.extend {k : Nat} (prior : TrackedPrefix own ms ss b reads k tracks vs)
    (step : stepAt own.code own.env (ms k) (ss k) = some (ms (k+1)))
    (land : ∀ act, ∃ v origin, Landing own (ms k) (ms (k+1)) (ss k) act (vs k act)
      (tracks k act) (reads (k+1) act) v origin) :
    ∃ origins ws, TrackedPrefix own ms ss b reads (k+1) origins ws ∧
      ∀ i ≤ k, origins i = tracks i ∧ ws i = vs i := by
  let new := fun act => (land act).choose
  let picked := fun act => (land act).choose_spec.choose
  have both (act) : Landing own (ms k) (ms (k+1)) (ss k) act (vs k act)
      (tracks k act) (reads (k+1) act) (new act) (picked act) := (land act).choose_spec.choose_spec
  let origins := fun i => if i ≤ k then tracks i else picked
  have old (i) (le : i ≤ k) : origins i = tracks i := ite_eq_left le
  have last : origins (k+1) = picked := ite_eq_right (Nat.not_succ_le_self _)
  have saved : Chosen own ms ss origins reads k vs := by
    refine ⟨?_, prior.chosen.edges⟩
    intro i le
    rw [old i le]
    exact prior.chosen.accounts i le
  obtain ⟨ws, chosen, now, earlier⟩ := saved.install (new := new) step (by
    rw [last]
    exact fun act => ⟨(both act).account, (both act).update, (both act).waiting⟩)
  refine ⟨origins, ws, ⟨chosen, ?_, ?_⟩, fun i le => ⟨old i le, earlier i le⟩⟩
  · rw [old 0 (Nat.zero_le _)]
    exact prior.entry
  · intro i lt
    have le := Nat.le_of_lt_succ lt
    rw [old i le, earlier i le]
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · rw [last, now]
      exact fun act => (both act).history
    · rw [old (i+1) h, earlier (i+1) h]
      exact prior.history i h

/-- The provider sees only the chosen past. It may use those earlier
edge judgments under the restricted valuation. The incoming histories
are chosen during the induction, without predicting future renewals. -/
theorem tracked_prefix {R : SeqRun C P Ty} {n : Nat}
    (real : R.EntryChecks) (body : R.prog[0]? = some b)
    (plain : (StartState.frame R.code : Frame P).readAct = (StartState.frame R.code : Frame P).act)
    (start : ms 0 = Machine.start R.code)
    (arguments : PlainArguments (Machine.start R.code : Machine P).store)
    (consistent : ∀ act i v w, (i, v) ∈ reads 0 act → (i, w) ∈ reads 0 act → v = w)
    (steps : ∀ i < n, stepAt R.code R.env (ms i) (ss i) = some (ms (i+1)))
    (outside : Machine P → Frame P → Valuation)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets R.tc (R.pr fn) b = true)
    (advance : ∀ i < n, ∀ origins values, TrackedPrefix R.toRealized ms ss b reads i origins values →
      (∀ j < i, CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf
        (valuation ms i (fun k f => values k f.readAct) outside) (ms j) (ms (j+1)) (ss j)) →
      ∀ act, ∃ v origin, Landing R.toRealized (ms i) (ms (i+1)) (ss i) act (values i act)
        (origins i act) (reads (i+1) act) v origin) :
    ∃ origins values, TrackedPrefix R.toRealized ms ss b reads n origins values := by
  have grow (k) (le : k ≤ n) : ∃ origins values, TrackedPrefix R.toRealized ms ss b reads k origins values := by
    induction k with
    | zero =>
      have first := initial_accounts real body plain arguments (reads 0) consistent
      refine ⟨fun _ act => FromArgument b (ms 0).store act, fun _ act => (first act).choose,
        ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
      · intro i hi act
        obtain rfl := Nat.eq_zero_of_le_zero hi
        rw [start]
        exact (first act).choose_spec.1
      · intro i hi
        exact (Nat.not_lt_zero i hi).elim
      · intro i hi
        exact (Nat.not_lt_zero i hi).elim
    | succ k ih =>
      have prev := Nat.le_of_succ_le le
      obtain ⟨origins, values, prior⟩ := ih prev
      have run : RunTo R.code R.env ms k := ⟨start, fun i hi =>
        ⟨ss i, steps i (Nat.lt_of_lt_of_le hi prev)⟩⟩
      obtain ⟨os, ws, next, _⟩ := prior.extend (steps k le)
        (advance k le origins values prior (prior.chosen.captures ordinary run outside))
      exact ⟨os, ws, next⟩
  exact grow n (Nat.le_refl _)

end Kernel.CaptureArrival
