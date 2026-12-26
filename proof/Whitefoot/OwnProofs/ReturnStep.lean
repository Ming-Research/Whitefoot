import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.RowControl
import Whitefoot.OwnProofs.SavedKeys
import Whitefoot.OwnProofs.StepSharesReturns
import Whitefoot.OwnProofs.UpdateReturn

/-!
# A return keeps the invariant (#1797)

`returnAgrees` proves `ReturnAgrees` of every program. A return ends the
running activation, writes the result, if a place receives one, where the
caller's call saved it, and goes on with the caller on top.

The pop is taken in two parts. First only the declared types change, from
those of the whole stack to those of the callers: every root a caller names has
the same type in both (`UpdateReturn.callers_type`), so each frame still agrees
with the store and the trace the row left (`below_retyped`). Then the
activation is dropped, which changes nothing the callers name (`popped`,
through `BelowView`). A return that writes no result ends here.

A result goes to a binding of the caller, live where the caller resumes, or to
the place an update of the caller resolved. In both the place has a source in
the caller (`UpdateReturn.Source`), and `UpdateReturn.After` gives every
caller's agreement after the write (`result_agrees`).

The frames of the other strands keep their agreement by `otherStrandsAgree`.
-/

namespace Kernel
namespace ReturnStep

open RowKept WaitingWrites WaitingKept UpdateReturn

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The callers' types after the row -/

section Pop
variable {d : RowDone C P Ty} {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty}
  {a : AState Ty} {L : List Place}

/-- The node of a return begins no atomic statement. -/
theorem return_quiet (d : RowDone C P Ty) {results : List Owned} (ctl : d.ctl = .ret results) :
    d.node.beginsAtomic = false := by
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  rw [ctl] at control
  obtain ⟨⟨z, q, last⟩, _⟩ := StepShares.ret_last (c := d.context) control
  refine Bool.eq_false_iff.mpr fun begins => ?_
  unfold Node.beginsAtomic at begins
  obtain ⟨e, he, is⟩ := List.any_eq_true.mp begins
  cases e with
  | atomicBegin x p guard =>
    rw [d.toRowRun.atomic_only he] at last
    simp at last
  | _ => simp at is

/-- The callers give a root they name the type the whole stack gave it. -/
private theorem same_type (h : Here d callers above g rest fn r b a) {x : Root} (foot : Foot d.R (g :: rest) x) :
    d.R.rootTy callers d.store x = startTy d.toRowContext x := by
  rw [row_types h.stack fun _ hx => hx]
  exact callers_type h.stack (h.outside foot)

/-- The limits of no edit. -/
private def unedited : StoreEdits.Limits where
  kept _ := True
  apart _ := True
  under := []

/-- A caller that agrees with the store the row left under the types of the
whole stack agrees with it under those of the callers. -/
private theorem frame_retyped (h : Here d callers above g rest fn r b a) (quiet : d.node.beginsAtomic = false)
    (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true)
    (nd : (d.store.roots.map (·.1)).Nodup) {tr : History}
    (old : frameAgrees d.R.tc (d.R.val d.m g) d.store tr (d.R.rootTy d.st.frames d.store) b g.act L [] a = true) :
    frameAgrees d.R.tc (d.R.val d.m g) d.store tr (d.R.rootTy callers d.store) b g.act L [] a = true := by
  rw [RowShares.boundary_types d.toRowContext quiet d.finalBoundary] at old
  have carries : WaitingKept.Carries unedited d.R.tc (d.R.val d.m g) (startTy d.toRowContext) (d.R.rootTy callers d.store) d.store d.store
      tr tr b g.act a L L :=
    { law := RowEdits.lawful d.toRowWhole
      chain := .refl
      nd
      ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
      unprepared := unprepared_same h.machine nd h.waits.unprepared
      own := fun _ live => h.live_own live
      machine := fun _ special => h.machine_dead special
      declared := fun _ _ decl => h.own_type decl
      still := fun _ _ => .inl trivial
      live := fun _ _ => trivial
      entries := fun _ _ _ _ _ _ => trivial
      entryTypes := by
        intro i x u _ v root z hz
        obtain ⟨ts, ht, mem⟩ := targets_mem hz
        exact same_type h (entry_foot d.reached d.running h.suf
          ((h.machine _ (Creation.entry_machine x)).symm.trans root) ht mem)
      resolved := h.resolved
      named := by
        intro x q ks held
        rcases CallScope.row_reference d.reached d.running d.ran held rfl with prior | ⟨⟨n, eq⟩, _⟩
        · exact reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [q]) prior rfl
        · exact ((h.outside (Foot.own x)).own n eq).elim
      known := by
        intro z mem valid
        obtain ⟨w, before, after⟩ := h.known_after share mem valid
        exact ⟨w, after, fun q hq => ⟨trivial, same_type h (holder_foot d.reached d.running h.suf h.waits.point
          h.waits.body h.waits.state mem valid before.1 before.2.1 (.inl (.inl ⟨q, hq, rfl⟩)))⟩, fun _ _ => trivial⟩
      keys := fun _ _ _ _ _ _ _ => trivial
      valid := fun _ _ _ ref => ref
      fit := fun _ _ _ _ fits => fits
      word := fun _ _ _ _ fits => fits
      temps := fun _ _ _ fits => fits
      quiet := fun _ mem _ root _ value => hole_owned old mem root value }
  exact carries.agrees old

/-- So for every frame that waits below the running one. -/
private theorem below_retyped (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (quiet : d.node.beginsAtomic = false)
    (nd : (d.store.roots.map (·.1)).Nodup) {N : Machine P} (store : N.store = d.store) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (d.R.valuedAt d.m).SuspendedAgree N d.st.frames holes above rest →
      (d.R.valuedAt d.m).SuspendedAgree N callers holes above rest
  | [], _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes, above, suffix, old => by
    obtain ⟨fn, r, b, a, h, share, _⟩ := callers_here stack before suffix
    simp only [SeqRun.SuspendedAgree] at old ⊢
    obtain ⟨⟨fn', r', b', a', point, body, state, held⟩, waiting, pending, older⟩ := old
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point body state
    refine ⟨⟨fn', r', b', a', point, body, state, ?_⟩, waiting, pending,
      below_retyped stack before quiet nd store rest _ g ((List.suffix_cons above _).trans suffix) older⟩
    rw [store] at held ⊢
    exact frame_retyped h quiet share nd held

end Pop

/-! ## The end of the activation -/

section Trace
variable {m : Machine P} {act : ActId}

omit [Code C P] [DecidableEq Ty] in
/-- The end of an activation binds no reference. -/
private theorem end_last (record : m.record = true) (s : StrandId) (r : Root) :
    lastBind (m.emit s (activationEnd m act)).trace r = lastBind m.trace r := by
  unfold activationEnd
  simp only [Machine.emit, record, ↓reduceIte]
  generalize (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = ends
  cases ends with
  | nil => simp
  | cons x roots =>
    have one (t : History) (e : Event) : t ++ [e].toArray = t.push e := by
      rw [history_cons]
      simp
    rw [List.map_cons, List.map_nil, one]
    simp [Creation.last_push]

end Trace

/-- The machine once the running activation has ended, before a result is
written. -/
abbrev ended (d : RowDone C P Ty) : Machine P :=
  (RowControl.rowMachine d).emit d.strand (activationEnd (RowControl.rowMachine d) d.f.act)

abbrev dropped (d : RowDone C P Ty) : Machine P :=
  { ended d with store := d.store.dropActivation d.f.act }

variable {d : RowDone C P Ty} {g : Frame P} {fs : List (Frame P)} {m' : Machine P} {results : List Owned}

private theorem row_record (d : RowDone C P Ty) : (RowControl.rowMachine d).record = true :=
  afterRow_record (ExitHistory.recording d.reached) _ _ _

/-- The trace after the activation ends records what each binding left
selects. -/
private theorem dropped_logged (d : RowDone C P Ty) : ∀ r w ts, (dropped d).store.root? r = some w →
    w.targets = some ts → ∃ i, lastBind (dropped d).trace r = some (i, ts, w.support) := by
  intro r w ts held targets
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran r w ts
    (Store.root?_of_dropActivation held) targets
  exact ⟨i, (end_last (row_record d) d.strand r).trans last⟩

/-- The callers agree once the activation has ended, but at the place its
result goes to. -/
theorem popped (stack : d.st.frames = d.f :: g :: fs) (ctl : d.ctl = .ret results)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) (nd : (d.store.roots.map (·.1)).Nodup) :
    (d.R.valuedAt d.m).FrameAgreesAt (dropped d) (g :: fs) g d.f.dests [] ∧
      (d.R.valuedAt d.m).PendingHeld (dropped d) g fs d.f.dests d.f ∧
      (d.R.valuedAt d.m).SuspendedAgree (dropped d) (g :: fs) d.f.dests g fs := by
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  have waits := RowControl.waits_after_row d stack before
  rw [ctl] at waits
  have old := below_retyped stack before (return_quiet d ctl) nd store (g :: fs) [] d.f
    (by rw [stack]; exact List.suffix_refl _) waits
  have lower := callers_lower stack
  have closed : EarlierRefs d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact earlierAfterRow d.reached d.running d.ran _
  have keys : KeysBelow d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact keysAfterRow d.reached d.running d.ran _
  have valid : KeepsHeldValid d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store
    (RowControl.rowMachine d).trace
      (dropped d).trace := by
    refine closed.endValid (act := d.f.act) keys (row_record d) (fun r w ts held targets => ?_) d.strand
    rw [store] at held
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran r w ts held targets
    exact ⟨i, last⟩
  have view : BelowView d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store (dropped d).store := by
    rw [store]
    exact BelowView.drop (rank := d.R.order.rank) d.store d.f.act
  have types : ∀ q, RootBelow d.R.order.rank (d.R.order.rank d.f.act) q → d.R.rootTy (g :: fs) (dropped d).store q =
      d.R.rootTy (g :: fs) (RowControl.rowMachine d).store q := by
    intro q _
    rw [store]
    exact congrFun (drop_types stack fun _ hx => hx) q
  have ranges : rangesWellFormed (dropped d).store = true :=
    RootKept.dropActivation_ranges d.f.act (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
  simp only [SeqRun.SuspendedAgree, List.nil_append] at old
  obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, _, pending, older⟩ := old
  have middle := lower g List.mem_cons_self
  refine ⟨⟨fn, j, b, a, point, body, state,
      view.frame middle closed types keys (BelowView.noChange _) valid ranges agree⟩,
    view.pendingHeld (R := d.R.valuedAt d.m) lower pending, ?_⟩
  exact view.suspended (R := d.R) (above := g) (next := g) closed keys types valid ranges (BelowView.noChange _)
    (view.writes middle) (fun z hz => lower z (List.mem_cons_of_mem _ hz)) rfl rfl rfl older

/-! ## The result -/

/-- After a result is written to a place that has a source in the caller, the
caller and every frame below it agree. -/
private theorem result_agrees (stack : d.st.frames = d.f :: g :: fs) (ctl : d.ctl = .ret results)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) (nd : (d.store.roots.map (·.1)).Nodup)
    (dropNd : ((dropped d).store.roots.map (·.1)).Nodup) (nd' : (m'.store.roots.map (·.1)).Nodup) {q : Place}
    {t : Ty} {v : Owned} (saved : d.f.dests = [q]) (result : d.b.result = some t) (fit : fitsTy d.R.tc t v = true)
    (fixed : ∀ c, q.root ≠ .constant c) (put : (dropped d).store.put q (some (.owned v)) = some m'.store)
    (trace : ∃ x a, m'.trace = (dropped d).trace.push ⟨x, Creation.written q, a, false⟩)
    (source : ∀ fi next b a, d.R.nodeOf g.point = some (fi, next) → d.R.prog[fi]? = some b →
      d.R.stateAt fi next = some a →
      (∀ x u, (x, u, BindMode.ref) ∈ b.params → b.inRow x = true →
        ∃ w ts, d.m.store.root? (.binding g.act (entryName x)) = some w ∧ w.targets = some ts) →
      UpdateReturn.Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q) :
    (d.R.valuedAt d.m).FrameAgreesAt m' (g :: fs) g [] [] ∧
      (d.R.valuedAt d.m).SuspendedAgree m' (g :: fs) [] g fs := by
  obtain ⟨head, pending, older⟩ := popped stack ctl before nd
  rw [saved] at head pending older
  obtain ⟨fi, next, b, a, here, share, L, agree⟩ :=
    callers_here (above := d.f) (g := g) (rest := fs) stack before (by rw [stack]; exact List.suffix_refl _)
  have parts : rowsApartHeld d.m.store b g.act = true ∧ heldWellFormed d.m.store g.act = true := by
    unfold frameAgrees at agree
    simp only [Bool.and_eq_true] at agree
    exact ⟨agree.1.2.1.1, agree.1.2.2⟩
  have src := source fi next b a here.waits.point here.waits.body here.waits.state
    fun _ _ param row => entry_reference agree param row
  obtain ⟨⟨fi₁, next₁, b₁, a₁, point₁, body₁, state₁, clear⟩, ready⟩ := pending
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point₁ body₁ state₁
  obtain ⟨fa, ja, ba, t', pointA, bodyA, result', position⟩ := ready q (by rw [saved]; exact List.mem_cons_self)
  have pointA : d.R.nodeOf d.f.point = some (fa, ja) := pointA
  rw [d.point] at pointA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pointA)
  have bodyA : d.R.prog[d.fn]? = some ba := bodyA
  rw [d.body] at bodyA
  obtain rfl := Option.some.inj bodyA
  obtain rfl := Option.some.inj (result.symm.trans result')
  have position : pendingPosition d.R.tc (dropped d).store (d.R.rootTy (g :: fs) (dropped d).store) t q = true :=
    position
  obtain ⟨fi₂, next₂, b₂, a₂, point₂, body₂, state₂, agreeY⟩ := head
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point₂ body₂ state₂
  have lower := callers_lower stack
  have k : After d (g :: fs) (dropped d) m' q t v :=
    { stack, before, store := rfl, nd := dropNd
      keys := by
        intro x hx fn r c s point body state z mem valid w root o ho
        have ne : x.act ≠ d.f.act := fun same => by
          have lt := lower x hx
          rw [same] at lt
          exact Nat.lt_irrefl _ lt
        obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector ho
        exact SavedKeys.callers_clear d.reached d.history d.running.2.1 d.running.2.2.1 stack x hx o
          ⟨fn, r, c, s, z, w, point, body, state, mem, valid,
            SavedKeys.RefsFrom.row d.reached d.running d.ran ne _ w ts (Store.root?_of_dropActivation root) targets,
            ho⟩ q (by rw [saved]; exact List.mem_cons_self)
      write :=
        { law := RowEdits.lawful d.toRowWhole
          put, fixed, position, fit
          ranges := RootKept.dropActivation_ranges d.f.act
            (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
          nd := nd'
          recorded := dropped_logged d
          trace } }
  have dead : ∀ x, x ∉ a₂.live → q.root ≠ .binding g.act x := fun _ out => k.source_dead here src parts.2 out
  have same : SameMachine (dropped d).store m'.store g.act := fun x special =>
    k.write.root_kept (dead x (here.machine_dead special))
  refine ⟨⟨_, _, _, _, here.waits.point, here.waits.body, here.waits.state, ?_⟩, ?_⟩
  · change frameAgrees d.R.tc (d.R.val d.m g) m'.store m'.trace (d.R.rootTy (g :: fs) m'.store) b₂ g.act [] [] a₂ =
      true
    rw [k.wrote_types fun _ hx => hx]
    exact k.write.frame (k.facts here share) (k.site here dead
      (fun _ row _ root _ hz => After.source_entries here src parts.1 parts.2 row root hz)
      fun z mem valid w root => by simpa using clear z mem valid w root) (fun _ hp => hp) (fun _ hp => by cases hp)
      (fun _ hp => by cases hp) agreeY
  · exact k.below fs [] g (by rw [stack]; exact List.suffix_cons _ _) (After.source_apart here src) same
      (fun _ mem => by cases mem) older

/-! ## The step -/

section Step
variable {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st X : Strand P} {f g : Frame P}
  {fs : List (Frame P)} {store : Store} {evs : List RowEvent}

omit [DecidableEq Ty] [Code C P] in
/-- A lifecycle write of an owned result changes the store by a single put. It
emits the write access and no reference binding. -/
private theorem result_write {n u : Machine P} {d : Place} {v : Owned} {holding : List ObjId}
    (hr : n.record = true) (hw : lifecycleWrite n s holding d (.owned v) = .ok u) :
    n.store.put d (some (.owned v)) = some u.store ∧
      u.trace = (n.emit s [.access { kind := .write, place := d }]).trace := by
  have he : EvKind.ofWrite { kind := .write, place := d } d (.owned v) =
      [.access { kind := .write, place := d }] := by
    cases hd : d.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, hd, Held.targets, RowEvent.toEvKind]
  simp only [lifecycleWrite, he] at hw
  split at hw
  · cases hw
    refine ⟨?_, ?_⟩
    · simp only [Machine.emit, hr, ↓reduceIte]
      assumption
    · exact emit_trace_store _ _ _ _
  · cases hw

omit [DecidableEq Ty] [Code C P] in
/-- Dropping an activation keeps the record and the strands an emitted event
reads, so it leaves the trace an emission makes. -/
private theorem emit_trace_drop (m : Machine P) (act : ActId) (s : StrandId) (ks : List EvKind) :
    ((m.dropActivation act).emit s ks).trace = (m.emit s ks).trace := by
  unfold Machine.emit
  by_cases hr : m.record = true
  · have hd : (m.dropActivation act).record = true := hr
    simp only [hd, hr, ↓reduceIte] <;> rfl
  · have hd : ¬(m.dropActivation act).record = true := hr
    simp only [hd, hr] <;> rfl

omit [DecidableEq Ty] [Code C P] in
/-- Writing one result is one lifecycle write. -/
private theorem writePairs_one (n : Machine P) (s : StrandId) (holding : List ObjId) (d : Place) (v : Held) :
    writePairs n s holding [(d, v)] = lifecycleWrite n s holding d v := by
  cases hw : lifecycleWrite n s holding d v <;> simp [writePairs, hw]

/-- A return to an older frame drops the returning activation, writes its one
result to the place its frame saved, if any, and leaves the callers in the
strand's record. It starts no strand. -/
private theorem returned {results : List Owned} (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret results)) :
    let row := m.afterRow st.id store evs
    let ended := row.emit st.id (activationEnd row f.act)
    (m'.strand? s = some { st with steps := st.steps + 1, frames := g :: fs } ∧
      ∀ t x, m.strand? t = none → m'.strand? t = some x → False) ∧
    ((f.dests = [] ∧ m'.store = store.dropActivation f.act ∧ m'.trace = ended.trace) ∨
      ∃ q v, f.dests = [q] ∧ results = [v] ∧ (∀ c, q.root ≠ .constant c) ∧
        (store.dropActivation f.act).put q (some (.owned v)) = some m'.store ∧
        m'.trace = ended.trace.push ⟨st.id, Creation.written q, ended.originOf st.id, false⟩) := by
  let row := m.afterRow st.id store evs
  let ended := row.emit st.id (activationEnd row f.act)
  let before := ended.dropActivation f.act
  have record : row.record = true := afterRow_record h.2.1.1 st.id store evs
  have recorded : ended.record = true := by simp [ended, Machine.emit, record]
  have stored : before.store = store.dropActivation f.act := by
    show ((row.emit st.id (activationEnd row f.act)).dropActivation f.act).store = _
    rw [Machine.dropActivation_store, Machine.emit_store, Machine.afterRow_store]
  have strands : before.strands = m.strands := by
    show ((row.emit st.id (activationEnd row f.act)).dropActivation f.act).strands = _
    rw [Machine.dropActivation_strands, Machine.emit_strands, Machine.afterRow_strands]
  have reached := (h.returnSite hs).1
  have shape := savedDests h hs
  obtain ⟨n, eff, hc, left⟩ := h.control hp hm hs hr
  obtain ⟨x, hw, rfl, rfl, _⟩ := applyControl_ret_cons hc
  have goes : x.strands = m.strands → m'.strand? s = some { st with steps := st.steps + 1, frames := g :: fs } ∧
      ∀ t x, m.strand? t = none → m'.strand? t = some x → False := fun same =>
    ⟨RowControl.acting_found h left same rfl, fun t y old new => RowControl.none_started h left same rfl t y old new⟩
  rcases shape with none | ⟨q, saved⟩
  · rw [none] at hw
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at hw
    cases hw
    refine ⟨goes strands, .inl ⟨none, ?_, ?_⟩⟩
    · rw [left]
      exact stored
    · rw [left]
      rfl
  · obtain ⟨fn, j, cb, a, hn, hb, _⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨t, v, _, rfl, _, _⟩ := h.received hp hm hs hr hn hb saved
    rw [saved] at hw
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, writePairs_one,
      show ({ st with steps := st.steps + 1 } : Strand P).reached q = q from reached q] at hw
    obtain ⟨put, wrote⟩ := result_write (show before.record = true from recorded) hw
    refine ⟨goes ((lifecycleWrite_strands hw).trans strands),
      .inr ⟨q, v, saved, rfl, StepShares.written_fixed hw, ?_, ?_⟩⟩
    · rw [left, ← stored]
      exact put
    · refine resultTrace (ended := ended) recorded ?_
      rw [left]
      exact wrote.trans (emit_trace_drop ended f.act st.id _)

/-- A step that leaves the callers in its strand keeps the invariant where they
agree under the valuations they had: the caller goes on at a node it kept its
symbols for, and the older frames go on waiting. -/
private theorem resumed (h : R.StepFrom m s st m') (hs : st.frames = f :: g :: fs)
    (found : m'.strand? s = some X) (frames : X.frames = g :: fs) (pending : X.pending = [])
    (mode : X.mode = .run) (none : ∀ t x, m.strand? t = none → m'.strand? t = some x → False)
    (head : (R.valuedAt m).FrameAgreesAt m' (g :: fs) g [] [])
    (older : (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs) : R.AllAgree m' := by
  refine RowControl.allAgree_of_others otherStrandsAgree h found (fun _ => ?_)
    fun _ t x old new => (none t x old new).elim
  rw [Strand.awaited_run mode, pending, frames]
  change R.FrameAgreesAt m' (g :: fs) g [] [] ∧ R.SuspendedAgree m' (g :: fs) [] g fs
  constructor
  · obtain ⟨fn, j, b, a, hn, hb, hu, agree⟩ := head
    have mem : g ∈ st.frames := by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact ⟨fn, j, b, a, hn, hb, hu, frameAgrees_of_capturesKept (R := R) h.1.1 h.1.2.2.1 h.2.2.2.2.2.2.2 h.2.2.1 mem found
      frames rfl hn hb hu agree⟩
  · refine (SeqRun.suspendedAgree_valuedAt (R := R) (x := m') (y := m') rfl rfl [] g fs fun x hx => ?_).mp older
    have mem : x ∈ g :: fs := List.mem_cons_of_mem _ hx
    exact (capturesKept_step h.1.1 m m' s s s st X x x h.1.2.2.1 h.2.2.2.2.2.2.2 h.2.2.1
      (by rw [hs]; exact List.mem_cons_of_mem _ mem) found rfl).2.2 f (g :: fs) g fs hs mem frames hx

/-- The last return of a strand leaves it no frame. -/
private theorem last_agrees {results : List Owned} (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = [f]) (hr : R.result m st f = .ok store evs (.ret results)) :
    R.AllAgree m' := by
  refine ⟨ExitHistory.recording h.next_reached, fun live => ?_⟩
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom h hp hm hs hr
  obtain ⟨X, strands, id, stack, _⟩ := StepShares.last_return step live
  rw [Machine.afterRow_strands] at strands
  have strands : (commit m1 e).strands = Strands.setL m.strands X := strands
  have id : X.id = s := (show X.id = st.id from id).trans (ExitOthers.strand_id h.2.2.1)
  refine (RowControl.allAgree_of_others otherStrandsAgree h (SharesKept.own_strand h strands id) (fun _ => ?_)
    fun _ t x old new => ?_).2 live
  · rw [stack]
    exact trivial
  · rcases SharesKept.strand_after strands id new with ⟨same, _⟩ | ⟨_, before⟩
    · rw [same, h.2.2.1] at old
      cases old
    · rw [before] at old
      cases old

end Step
end ReturnStep

open ReturnStep UpdateReturn in
/-- Block F, part 3 (#1797): a return keeps the invariant in every program. The
last frame of a strand leaves none behind, a caller that saved no place
resumes, and a caller that saved one resumes with the result in its binding or
at the place its update resolved. -/
theorem returnAgrees : ReturnAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs results h hp hm hs hr
  cases callers with
  | nil => exact last_agrees h hp hm hs hr
  | cons g fs =>
    obtain rfl := h.strandId
    have reach := h.1
    have run := h.running hp hm hs
    obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, before⟩ := h.beforeRow hp hm hs
    obtain ⟨node, input, output, atNode, ordinary, state', out⟩ :=
      ExitOthers.row_node reach run hr (fun _ e => by cases e) point body
    rw [state] at state'
    obtain rfl := Option.some.inj state'
    let d : RowDone C P Ty := StepRowContext.done
      { R, m, strand := st.id, st, f, fn, j, b, node, input := a, output, store, events := evs, ctl := .ret results
        reached := reach, running := run, point, body, atNode, ordinary, state, out, result := hr, agrees
        shared := SeqRun.shares_of_running h.2.2.2.2.1 run point body state, history := h.2.2.2.2.2.1 }
    have wf := reach.2.2.1.wellFormed
    have clean : Reachability.Clean store := by
      have exec := hr
      unfold Realized.result at exec
      exact Reachability.Clean.row _ ⟨wf.2.1, reach.2.2.1.activationIds_nodup⟩ exec
    obtain ⟨⟨found, none⟩, control⟩ := returned h hp hm hs hr
    rcases control with ⟨saved, stored, trace⟩ | ⟨q, v, saved, rfl, fixed, put, trace⟩
    · obtain ⟨head, _, older⟩ := popped (d := d) hs rfl before clean.1
      have saved' : d.f.dests = [] := saved
      rw [saved'] at head older
      refine resumed h hs found rfl hp hm none ?_ ?_
      · obtain ⟨fn, j, b, a, hn, hb, hu, agree⟩ := head
        refine ⟨fn, j, b, a, hn, hb, hu, ?_⟩
        rw [stored, trace]
        exact agree
      · exact (SeqRun.suspendedAgree_valuedAt (R := R.valuedAt m) (m := m) (x := dropped d) (y := m')
          stored trace [] g fs fun _ _ => rfl).mp older
    · obtain ⟨t, v', result, eq, fit, fi, k, next, bg, nodeg, prev, sid, caller, site, post, events, entry, args,
        pointg, edge, bodyg, atNodeg, called, runs, pointSite, act, res, kept, kind⟩ := h.received hp hm hs hr point body saved
      obtain rfl := (List.cons.inj eq).1
      have wf' := (reach.2.2.1.tail h.2.2.2.2.2.2.2).wellFormed
      obtain ⟨head, older⟩ := result_agrees (d := d) (m' := m') hs rfl before clean.1 (clean.drop f.act).1 wf'.2.1
        saved result fit fixed put ⟨_, _, trace⟩ (by
          intro fi' next' b' a' point' body' state' entries
          have point' : R.nodeOf g.point = some (fi', next') := point'
          rw [pointg] at point'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
          have body' : R.prog[fi]? = some b' := body'
          rw [bodyg] at body'
          obtain rfl := Option.some.inj body'
          rcases kind with ⟨as, ws, name, last, _, rfl⟩ | ⟨p, as, ws, last, _⟩
          · exact .inr (.inl ⟨name, rfl, fun _ => reach.result_live bodyg atNodeg edge last state'⟩)
          · exact site_source called runs pointSite bodyg atNodeg edge act res kept last state' entries)
      exact resumed h hs found rfl hp hm none head older

end Kernel
