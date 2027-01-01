module

public import Whitefoot.OwnProofs.CaptureHistory
public import Whitefoot.OwnProofs.Arrivals
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.StartStep

/-! # Selections on strands other than the one taking the turn -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource} {y : Strand P} {g : Frame P}
  {prior : Holder Ty → Loc Ty → Prop} {rs : List (Nat × Nat)} {v : Valuation}

omit [PointReading P] in
/-- Obtain liveness after this turn from the count at the source.
In particular, ending a pending object on another strand cannot
remove an object this strand still holds. -/
private theorem other_roots (reach : R.Reached m) (start : R.Arrival m)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (member : y ∈ m.strands) (busy : y.frames ≠ []) (other : y.id ≠ src.concerns)
    (r : Root) (read : StrandLocal.Readable R.order.home y.id y.holding r) :
    n.store.root? r = m.store.root? r := by
  have here := reach.2.2.1
  have next := here.tail goes
  by_cases constant : ∃ c, r = .constant c
  · obtain ⟨c, rfl⟩ := constant
    exact (next.constants c).trans (here.constants c).symm
  have plain : ∀ c, r ≠ .constant c := fun c eq => constant ⟨c, eq⟩
  cases src with
  | strand s =>
    have live : n.statementsLive := HeldLive.All.step start.live here.owes start.counted step
    obtain ⟨u, effects, taken, eq⟩ := ConsumeKeeps.stepBy_commit (c := R.code) (env := R.env)
      (m := m) (s := s) step
    rw [eq] at next live ⊢
    have kept := OtherRoots.step_root (m₂ := u) reach start.agreed taken live
      (fun _ hx => next.home hx) member other busy read plain
    exact kept
  | host s => exact OtherRoots.production_root reach step member other read plain
  | terminate =>
    obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
    rw [store]

omit [PointReading P] in
theorem other_binding {s : StrandId} (reach : R.Reached m) (start : R.Arrival m)
    (live : m.ended = none) (step : stepAt R.code R.env m src = some n)
    (goes : R.Goes m src n) (look : m.strand? s = some y) (mem : g ∈ y.frames)
    (away : src.concerns ≠ s) (name : String) :
    n.store.root? (.binding g.act name) = m.store.root? (.binding g.act name) := by
  have member : y ∈ m.strands := List.mem_of_find?_eq_some look
  have busy : y.frames ≠ [] := by intro empty; rw [empty] at mem; cases mem
  exact other_roots reach start step goes member busy
    (fun eq => away (eq.symm.trans (ExitOthers.strand_id look))) _
    (ExitHistory.frame_ids reach live member g mem)

omit [PointReading P] in
theorem other_selection {s : StrandId} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {G : TargetMap} {w : RowSelection Ty} {h : Holder Ty}
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (look : m.strand? s = some y) (mem : g ∈ y.frames) (away : src.concerns ≠ s)
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (state : R.stateAt fn j = some a) (good : Joins.Holders (fun _ => True) a.holders)
    (member : h ∈ a.holders) (valid : h.invalid = none)
    (wit : w.Witness R.tc v g.act G m.store (R.rootTy y.frames m.store) b h) :
    w.Witness R.tc v g.act G n.store (R.rootTy y.frames n.store) b h := by
  have strand : y ∈ m.strands := List.mem_of_find?_eq_some look
  have busy : y.frames ≠ [] := by intro empty; rw [empty] at mem; cases mem
  have bindings := fun f (hf : f ∈ y.frames) => other_binding reach start live step goes look hf away
  have types : R.rootTy y.frames n.store = R.rootTy y.frames m.store := rootTy_same bindings
  refine Paths.keep_selection (a := a) good (fun _ => rfl) (ranges_at live start.agreed.agree look mem)
    (.of_same (bindings g mem)) ?_ (fun _ _ _ r _ _ => congrFun types r) member valid wit
  intro z hz ok r nf hit
  obtain ⟨value, ts, root, targets, sel⟩ := hit
  have named : Named R m.store g r :=
    ⟨z.name, value, ts, root, targets, sel, fn, j, b, a, point, body, state, z, hz, ok, rfl⟩
  obtain ⟨accessible, owned⟩ := named_at reach live look mem named
  exact other_roots reach start step goes strand busy
    (fun eq => away (eq.symm.trans (ExitOthers.strand_id look))) r
    (StrandLocal.readable_of_accessible (ExitHistory.frame_ids reach live strand g mem) r nf accessible owned)

/-- Transfer the chosen witnesses, including the selectors of every
valid holder. The source agreement gives the frame's actual site.
No sharing or capture judgment at the destination is needed. -/
theorem Landing.other (account : Account R.toRealized m g.act prior rs v)
    (free : R.toRealized.MemberFree)
    (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (member : y ∈ m.strands) (mem : g ∈ y.frames) (other : y.id ≠ src.concerns) :
    Landing R.toRealized m n src g.act v prior rs v prior := by
  have look := OtherRoots.strand_of reach member
  have found : n.strand? y.id = some y := by
    refine Classical.byContradiction fun changed => ?_
    have missing := ((frameRecords C P R.code R.env m n src before step).1 y.id other
      (by rw [look]; exact changed)).1
    rw [look] at missing
    contradiction
  have busy : y.frames ≠ [] := by intro empty; rw [empty] at mem; cases mem
  have same := other_roots reach start step goes member busy other
  have names := ExitHistory.frame_ids reach live member
  have bindings : ∀ f ∈ y.frames, ∀ x, n.store.root? (.binding f.act x) = m.store.root? (.binding f.act x) :=
    fun f hf _ => same _ (names f hf)
  have types : R.rootTy y.frames n.store = R.rootTy y.frames m.store := rootTy_same bindings
  obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := start.agreed.share live y.id y look g mem
  obtain ⟨G, paths⟩ := account.at_frame (R := R) free before look mem point body state
  have held : Paths prior R.tc v n.store (R.rootTy y.frames n.store) g.act G b a := by
    refine paths.kept (fun _ => rfl) (ranges_at live start.agreed.agree look mem)
      (.of_same (bindings g mem)) ?_ (fun _ _ _ r _ _ => congrFun types r)
    intro h hx valid r nf hit
    obtain ⟨value, ts, root, targets, sel⟩ := hit
    have named : Named R m.store g r :=
      ⟨h.name, value, ts, root, targets, sel, fn, j, b, a, point, body, state, h, hx, valid, rfl⟩
    obtain ⟨accessible, owned⟩ := named_at reach live look mem named
    exact same r (StrandLocal.readable_of_accessible (names g mem) r nf accessible owned)
  have both := Paths.account (R := R) (m := m) (old := v) held free (before.tail step)
    found mem point body state account.operands (.inl rfl)
  exact ⟨both.1, both.2, fun _ _ => rfl,
    .kept (.inl rfl) (.other before look mem fun s turn eq => other (by rw [turn]; exact eq.symm)), .same _ _⟩

/-- When a previously idle frame can run its row, install the
ordinary operands of that row. All identities inherited from its
earlier arrival keep their readings, including at a loop head. -/
theorem Landing.resume {rest : List (Frame P)} {nextReads : List (Nat × Nat)}
    {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (kept : Landing R.toRealized m n src g.act v prior rs v prior) (idle : Idle m n src g.act)
    (free : R.toRealized.MemberFree) (after : Reaches R.code R.env (Machine.start R.code) n)
    (found : n.strand? y.id = some y) (frames : y.frames = g :: rest) (running : y.mode = .run)
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    (shape : CaptureFresh.sourceShape b = true)
    (fresh : ∀ i z, (i, z) ∈ nextReads → CaptureFresh.freshAt b j i = true)
    (same : ∀ i z w, (i, z) ∈ nextReads → (i, w) ∈ nextReads → z = w) :
    ∃ next, Landing R.toRealized m n src g.act v prior nextReads next prior := by
  have member : g ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨_, paths⟩ := kept.account.at_frame (R := R) free after found member point body state
  obtain ⟨frame, operands, updated⟩ := paths.resume (Realized.ins_of_stateAt body state) shape fresh same
  have both := Paths.account (R := R) (m := m) updated free after found member point body state operands frame.update
  have active := running_active (R := R) free after found running frames
  exact ⟨_, both.1, both.2, fun _ wait => (active wait).elim,
    .kept (.inr ⟨y.id, y, g, fn, j, b, nextReads, found, member, rfl, point, body, shape,
      CaptureFresh.compatible_of_reads fresh same, rfl⟩) idle, CaptureFresh.renew_draws _ _ _ _⟩

open CapturePrefix

/-- The new strand has only owned parameters. Its argument bindings
cannot introduce a malformed saved range or inherit a parent path. -/
theorem Landing.started (d : RowDone C P Ty) {entry p : P} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (ctl : d.ctl = .start entry args dest p walk)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (found : n.strand? (RowControl.child d) = some y)
    (stack : y.frames = [RowControl.started d entry]) (mode : y.mode = .run)
    (store : n.store = bindArgs d.store (RowControl.child d, 0) args)
    (starts : ∀ i c, d.R.nodeOf entry = some (i, 0) → d.R.prog[i]? = some c → 0 < c.nodes.length)
    (same : ∀ i z w, (i, z) ∈ rs → (i, w) ∈ rs → z = w)
    (old : Valuation) (history : Holder Ty → Loc Ty → Prop) :
    ∃ next origin, Landing d.R.toRealized d.m n (.strand d.strand) (RowControl.child d, 0)
      old history rs next origin := by
  obtain ⟨fn, b, given⟩ := RowControl.start_args d ctl
  have wf : rangesWellFormed n.store = true := by
    rw [store]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases bindArgs_roots d.store _ args z hz with hit | ⟨x, held, hx, rfl⟩
    · exact List.all_eq_true.mp (ranges_after d) z hit
    · obtain ⟨w, hw⟩ := given.owned _ hx
      have eq : held = .owned w := hw
      subst held
      rfl
  let next := CaptureFresh.renew 0 (fun _ => (none : Option (Loc Ty))) rs old
  obtain ⟨a, state, paths⟩ := entry_paths (rt := d.R.rootTy y.frames n.store)
    (act := (RowControl.child d, 0)) (SeqRun.bodyChecks_of_realizes d.reached.1)
    given.body (starts fn b given.point given.body) wf next (fun _ _ hp => given.no_ref hp)
    (fun _ _ hp => given.no_ref hp)
  have comp : CaptureFresh.compatible b 0 rs = true :=
    CaptureFresh.compatible_of_reads (fun _ _ _ => rfl) same
  have operands : ∀ i z, (i, z) ∈ rs → next (.at i) = z :=
    fun _ _ hit => CaptureFresh.formed comp (fun _ => none) old hit
  have mem : RowControl.started d entry ∈ y.frames := by rw [stack]; exact List.mem_cons_self
  have account := (Paths.account (R := d.R) (m := d.m) (old := next) (f := RowControl.started d entry)
    paths free after found mem given.point given.body state operands (.inl rfl)).1
  have absent : ∀ t ∈ d.m.strands, ∀ h ∈ t.frames, h.act ≠ (RowControl.child d, 0) :=
    fun _ ht _ hh => Hold.act_ne_started d.reached ht hh _
  refine ⟨next, _, account, ?_, ?_, .entry (f := RowControl.started d entry) absent found ?_
    rfl given.point given.body, CaptureFresh.renew_draws 0 _ _ _⟩
  · intro s t h look member eq
    have plain := free.stack before look
    rw [speakers_plain plain] at member
    exact (absent t (List.mem_of_find?_eq_some look) h member ((plain h member).symm.trans eq)).elim
  · intro _ wait
    exact (running_active (R := d.R) free after found mode stack wait).elim
  · rw [stack]; rfl

/-- Reduce a turn to its own stack and any newly started strand.
An existing strand may become the next reader even when it did not
take this step. A missing activation needs no operand assignment. -/
theorem turn_cases {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account R.toRealized m act (origins act) (past act) (old act))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ rest, t.frames = h :: rest) ∧ t.mode = .run ∧
      ∀ fn j b, R.nodeOf h.point = some (fn, j) → R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true)
    (result : ActId → Prop)
    (ordinary : ∀ act next origin, Landing R.toRealized m n src act (old act) (origins act)
      (future act) next origin → result act)
    (moving : ∀ t, n.strand? src.concerns = some t → ∀ h ∈ t.frames, result h.act)
    (created : ∀ t ∈ n.strands, m.strand? t.id = none → ∀ e ∈ stepEvents m n, e.kind = .start t.id →
      ∀ h ∈ t.frames, result h.act) : ∀ act, result act := by
  intro act
  have after := before.tail step
  by_cases has : ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act
  · obtain ⟨t, ht, h, hh, rfl⟩ := has
    have found := strand?_of_nodup (strandIds_nodup after) ht
    by_cases active : t.id = src.concerns
    · rw [active] at found
      exact moving t found h hh
    by_cases changed : n.strand? t.id ≠ m.strand? t.id
    · obtain ⟨missing, e, he, kind⟩ := (frameRecords C P R.code R.env m n src before step).1 t.id active changed
      exact created t ht missing e he kind h hh
    have eq : n.strand? t.id = m.strand? t.id := Classical.byContradiction changed
    have look := eq.symm.trans found
    have kept := Landing.other (R := R) (accounts h.act) free before reach start live step goes
      (List.mem_of_find?_eq_some look) hh active
    by_cases empty : future h.act = []
    · apply ordinary h.act (old h.act) (origins h.act)
      rw [empty]
      exact ⟨⟨by simp, kept.account.paths⟩, kept.update, kept.waiting, kept.history, .same _ _⟩
    obtain ⟨⟨rest, frames⟩, run, fresh⟩ := reading t ht h hh empty
    obtain ⟨fn, j, b, a, _, point, body, state, _⟩ := start.agreed.share live t.id t look h hh
    obtain ⟨next, land⟩ := Landing.resume (R := R) kept
      (.other before look hh fun s turn eq => active (by rw [turn]; exact eq.symm)) free after found frames run point body state
      (shape fn b body) (fresh fn j b point body) (same h.act)
    exact ordinary _ next _ land
  · apply ordinary act (old act) (origins act)
    rw [show future act = [] from Classical.byContradiction fun ne => has (present act ne)]
    refine Landing.absent ?_
    intro t ht h hh eq
    have plain := free.stack after (strand?_of_nodup (strandIds_nodup after) ht)
    rw [speakers_plain plain] at hh
    exact has ⟨t, ht, h, hh, (plain h hh).symm.trans eq⟩

theorem turn_landings {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account R.toRealized m act (origins act) (past act) (old act))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (start : R.Arrival m) (live : m.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ rest, t.frames = h :: rest) ∧ t.mode = .run ∧
      ∀ fn j b, R.nodeOf h.point = some (fn, j) → R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true)
    (moving : ∀ t, n.strand? src.concerns = some t → ∀ h ∈ t.frames,
      ∃ next origin, Landing R.toRealized m n src h.act (old h.act) (origins h.act) (future h.act) next origin)
    (created : ∀ t ∈ n.strands, m.strand? t.id = none → ∀ e ∈ stepEvents m n, e.kind = .start t.id →
      ∀ h ∈ t.frames, ∃ next origin, Landing R.toRealized m n src h.act (old h.act)
        (origins h.act) (future h.act) next origin) :
    ∀ act, ∃ next origin, Landing R.toRealized m n src act (old act) (origins act) (future act) next origin := by
  exact turn_cases accounts free before reach start live step goes shape same present reading
    (fun act => ∃ next origin, Landing R.toRealized m n src act (old act) (origins act)
      (future act) next origin) (fun _ _ _ land => ⟨_, _, land⟩) moving created

end Kernel.CaptureArrival
