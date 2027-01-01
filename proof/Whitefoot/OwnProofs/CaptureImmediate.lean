module

public import Whitefoot.OwnProofs.CaptureLocal
public import Whitefoot.OwnProofs.CaptureStart
public import Whitefoot.OwnProofs.CaptureTail

/-! # Continuing rows that replace just the executing strand -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix SharesKept HostSites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {n : Machine P} {rest : List (Frame P)} {p : P}

/-- The controls that advance the current point without pushing or
replacing a frame. Deferred releases are handled on their own turns. -/
inductive Immediate (d : RowDone C P Ty) (p : P) : Prop where
  | jump (eq : d.ctl = .goto p)
  | leave {es rs} (eq : d.ctl = .scopeExit es rs p)
  | endBlock (eq : d.ctl = .atomicEnd p)
  | input {dest} (eq : d.ctl = .input dest p)
  | create {kind walk value dest} (eq : d.ctl = .create kind walk value dest p)
  | share {o dest} (eq : d.ctl = .share o dest p)
  | close {handle dest} (eq : d.ctl = .close handle dest p)
  | host {name args waits dest writes} (eq : d.ctl = .host name args waits dest writes p)

theorem Immediate.leaves (kind : Immediate d p) : GoesOn d.ctl p := by
  cases kind with
  | jump eq | leave eq | endBlock eq | input eq | create eq | share eq | close eq | host eq =>
    rw [eq]
    exact ⟨List.mem_singleton_self _, not_halts nofun nofun nofun⟩

theorem Immediate.out (kind : Immediate d p) (stack : d.st.frames = d.f :: rest)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    Strands.EdgeTo d.R.nodeOf d.fn d.node p ∧
    (∀ o hd k, d.ctl ≠ .atomicBegin o hd k) ∧
    (∃ y, n.strands = Strands.setL d.m.strands y ∧ y.id = d.strand ∧
      y.frames = { d.f with point := p } :: rest) ∧
    (LocalEdit d n.store ∨
      (HostEdits d.R (rowFrames d rest) d.store n.store ∧ rangesWellFormed n.store = true)) := by
  have edge := RowControl.control_edge d
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  have id := ExitOthers.strand_id (st := d.st) d.running.2.2.1
  have plain (store : u.store = (d.m.afterRow d.strand d.store d.events).store) :
      LocalEdit d n.store := by
    have eq : n.store = d.store := by rw [done]; exact store.trans (Machine.afterRow_store _ _ _ _)
    rw [eq]
    exact ⟨ranges_after d, rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ saved => saved⟩
  have sets : n.strands = u.strands := by rw [done]; rfl
  cases kind with
  | jump eq =>
    rw [eq] at edge control
    have set := Strands.goto_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (plain (ControlSame.goto_store control))⟩
  | leave eq =>
    rw [eq] at edge control
    obtain ⟨_, set⟩ := Strands.scopeExit_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (plain (ControlSame.scopeExit_store control))⟩
  | endBlock eq =>
    rw [eq] at edge control
    obtain ⟨_, set⟩ := Strands.ctlAtomicEnd_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.1, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (plain (ControlSame.atomicEnd_store control))⟩
  | input eq =>
    rw [eq] at edge control
    have set := Strands.ctlInput_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (input_edit stack eq step)⟩
  | create eq =>
    rw [eq] at edge control
    have set := Strands.ctlCreate_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (create_edit stack eq step)⟩
  | share eq =>
    rw [eq] at edge control
    have set := Strands.ctlShare_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (share_edit stack eq step)⟩
  | close eq =>
    rw [eq] at edge control
    obtain ⟨_, _, _, _, set⟩ := Strands.ctlClose_strands control
    rw [Machine.afterRow_strands] at set
    exact ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ⟨_, sets.trans set, id, rfl⟩,
      .inl (close_edit stack eq step)⟩
  | @host name args waits dest writes eq =>
    rw [eq] at edge control
    refine ⟨edge.2, (fun _ _ _ h => by rw [eq] at h; cases h), ?_⟩
    cases waits with
    | false =>
      obtain ⟨set, edits⟩ := host_now stack below eq step
      exact ⟨⟨_, set, id, rfl⟩, .inr edits⟩
    | true =>
      obtain ⟨_, set, _⟩ := Strands.ctlHost_strands control
      rw [Machine.afterRow_strands] at set
      refine ⟨⟨_, sets.trans set, id, rfl⟩, .inl (plain ?_)⟩
      simp only [applyControl, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        exact Machine.emit_store _ _ _


omit [Code C P] [DecidableEq Ty] in
/-- The unchanged-stack outcome of a return ends the execution.
A live child may leave a pending release even with no frames. -/
private theorem live_return {env : Env} {m u : Machine P} {st : Strand P} {f : Frame P}
    {results : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f rest (.ret results) accs eff = .next u e)
    (live : u.ended = none) :
    ∃ y, u.strands = Strands.setL m.strands y ∧ y.id = st.id ∧ y.frames = rest := by
  cases rest with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [emit_ended] at live; cases live)
      | (rename_i hw; have same := lifecycleWrite_strands hw; cases h
         rw [Strands.setStrand_strands, same]; exact ⟨_, rfl, rfl, rfl⟩)
      | (cases h; rw [Strands.setStrand_strands, Machine.lastReturn_strands]
         exact ⟨_, rfl, rfl, rfl⟩)
  | cons g tail =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [emit_ended] at live; cases live)
      | (cases h
         have hs := writePairs_strands ‹writePairs _ _ _ _ = .ok _›
         simp only [Strands.setStrand_strands, hs, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands]
         exact ⟨_, rfl, rfl, rfl⟩)

inductive Direct (d : RowDone C P Ty) : Prop where
  | returned {results} (ctl : d.ctl = .ret results)
  | advance {q} (kind : Immediate d q)
  | call {entry args dests q} (ctl : d.ctl = .call entry args dests q)
  | tail {entry args rel} (ctl : d.ctl = .tail entry args rel)
  | start {entry args dest q walk} (ctl : d.ctl = .start entry args dest q walk)

theorem Direct.landings [PointReading P]
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (kind : Direct d)
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (arrival : d.R.Arrival d.m)
    (stack : d.st.frames = d.f :: rest)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) (goes : d.R.Goes d.m (.strand d.strand) n)
    (live : n.ended = none)
    (starts : ∀ entry i c, d.R.nodeOf entry = some (i, 0) → d.R.prog[i]? = some c → 0 < c.nodes.length)
    (shape : ∀ (fn : Nat) (b : Body Ty), d.R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = [])
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ tail, t.frames = h :: tail) ∧ t.mode = .run ∧
      ∀ fn j b, d.R.nodeOf h.point = some (fn, j) → d.R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true)
    (arguments : PlainArguments n.store) :
    ∀ act, ∃ next origin, Landing d.R.toRealized d.m n (.strand d.strand) act (old act)
      (origins act) (future act) next origin := by
  have after := before.tail (s := .strand d.strand) step
  have one (y : Strand P) (set : n.strands = Strands.setL d.m.strands y) (id : y.id = d.strand)
      (moving : n.strand? d.strand = some y → ∀ g ∈ y.frames, ∃ v tr,
        Landing d.R.toRealized d.m n (.strand d.strand) g.act (old g.act) (origins g.act)
          (future g.act) v tr) :
      ∀ act, ∃ v tr, Landing d.R.toRealized d.m n (.strand d.strand) act (old act)
        (origins act) (future act) v tr := by
    refine turn_landings (src := .strand d.strand) accounts free before d.reached arrival d.running.2.1
      step goes shape same present reading ?_ ?_
    · intro t found
      have equal : t = y := (strand_after set id found).elim And.right (fun bad => (bad.1 rfl).elim)
      subst t
      exact moving found
    · intro t ht missing
      have found := strand?_of_nodup (strandIds_nodup after) ht
      rcases strand_after set id found with ⟨eq, _⟩ | ⟨_, prior⟩
      · rw [eq, d.running.2.2.1] at missing
        contradiction
      · rw [prior] at missing
        contradiction
  cases kind with
  | @returned results ctl =>
    obtain ⟨u, e, control, rfl⟩ := actual_control d stack step
    have ran := d.ran
    rw [ctl] at ran control
    obtain ⟨y, set, id, frames⟩ := live_return control live
    rw [Machine.afterRow_strands] at set
    apply one y set (id.trans (ExitOthers.strand_id (st := d.st) d.running.2.2.1))
    intro found g mem
    cases rest with
    | nil => rw [frames] at mem; contradiction
    | cons h tail =>
      have fresh : ∀ f ∈ y.frames, ∀ fn j b, d.R.nodeOf f.point = some (fn, j) →
          d.R.prog[fn]? = some b → ∀ i z, (i, z) ∈ future f.act → CaptureFresh.freshAt b j i = true := by
        intro f hf fn j b pos body i z read
        exact (reading y (List.mem_of_find?_eq_some found) f hf
          (List.ne_nil_of_mem read)).2.2 fn j b pos body i z read
      obtain ⟨v, land⟩ := return_landings accounts values d.running.2.1 free before d.reached
        d.history d.running stack ran control after found frames shape fresh same silent g mem
      exact ⟨v, _, land⟩
  | start ctl =>
    exact start_landings accounts values free before arrival stack ctl step goes (starts _)
      shape same silent present reading
  | tail ctl =>
    obtain ⟨_, y, set, id, _⟩ := tail_control stack ctl step
    exact one y set id fun found => tail_frames accounts values free before stack ctl step found same silent arguments
  | @advance q kind =>
    obtain ⟨edge, other, ⟨y, set, id, frames⟩, edits⟩ := kind.out stack below step
    apply one y set id
    intro found
    have fresh : ∀ k, d.R.nodeOf q = some (d.fn, k) → ∀ i z, (i, z) ∈ future d.f.act →
        CaptureFresh.freshAt d.b k i = true := by
      intro k point i z mem
      have top : { d.f with point := q } ∈ y.frames := by rw [frames]; exact List.mem_cons_self
      exact (reading y (List.mem_of_find?_eq_some found) _ top
        (List.ne_nil_of_mem mem)).2.2 _ _ _ point d.body i z mem
    rcases edits with edit | ⟨host, wf⟩
    · exact LocalEdit.frames accounts values free before after goes stack found frames edge kind.leaves edit other
        (shape _ _ d.body) fresh same silent
    · exact host_frames accounts values free before after goes stack found frames edge kind.leaves host wf
        (shape _ _ d.body) fresh same silent
  | @call entry args dests q ctl =>
    obtain ⟨u, e, control, done⟩ := actual_control d stack step
    have edge := RowControl.control_edge d
    rw [ctl] at control edge
    have set := Strands.call_strands control
    have stored := call_store control
    rw [Machine.afterRow_strands, Machine.afterRow_counts] at set
    rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
    let callee : Frame P :=
      { point := entry, act := (d.f.origin, (d.m.counts d.f.origin).acts),
        dests := dests, origin := d.f.origin }
    let y := { d.st with steps := d.st.steps + 1, frames := callee :: { d.f with point := q } :: rest }
    have strands : n.strands = Strands.setL d.m.strands y := by rw [done]; exact set
    apply one y strands (ExitOthers.strand_id (st := d.st) d.running.2.2.1)
    intro found
    have move : Continued d n y q rest :=
      .called (callee := callee) ctl rfl rfl (by rw [done]; exact stored)
    have plain := free.stack after found
    have mem : { d.f with point := q } ∈ y.frames := List.mem_cons_of_mem _ List.mem_cons_self
    have waits : d.f.act ∈ waitingActs n := by
      change ({ d.f with point := q } : Frame P).act ∈ waitingActs n
      rw [← plain _ mem]
      exact waiting_below (f := callee) (rest := { d.f with point := q } :: rest) found
        (speakers_plain plain) List.mem_cons_self
    refine move.land accounts values free before after goes stack found edge.2.2
      (by rw [ctl]; exact ⟨List.mem_singleton_self _, not_halts nofun nofun nofun⟩)
      (shape _ _ d.body) ?_ same silent arguments ?_
    · rw [silent _ waits]
      simp
    · intro entry' args' ds g h top
      rw [ctl] at h
      cases h
      have eq : callee = g := Option.some.inj top
      subst g
      exact ⟨rfl, d.running.2.2.2.2.1, starts entry⟩

end Kernel.CaptureArrival
