module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.FrozenFrames
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.StateHeld

/-!
# Part L4, block F, part 4: the frames that wait on a creation (#1145)

`CreateKeepsSuspended` of every program. EXEC-2 has a creation write the new
object's root and then the handle's binding, and the two writes are
judged one at a time, through the machine between them (`stateWritten`).

No waiting frame reads the new root: the states a frame reads are of
objects its strand holds [SHARE-2], which exist, and the new object's
identity is none of theirs; a frozen value a frame names is of an object a
stored handle names, which exists before the creation; and no frame reads a
word at its root. So the first write leaves alone every root the strand reads, and the lemmas on unread roots carry each waiting frame across
it. The handle's binding is the running frame's own, which no older frame can
refer into, so the second write is the one a return makes to a local binding
of its caller (`localWriteBelow`), and it discharges the pending handle.
-/

@[expose] public section


namespace Kernel
namespace WaitingCreate

open StrandLocal

/-- The machine `x` with a new object `o` made and its state written, before
its handle is. No run stops here. -/
def stateWritten {P : Type} (x : Machine P) (s a : StrandId) (k : ObjKind) (o : ObjId) (v : Owned) : Machine P :=
  { x with
    store := x.store.setRoot (k.root o) (some (.owned v))
    trace := Creation.appendEvents x.trace s a [.create o, Creation.written ⟨k.root o, []⟩] }

theorem stateWritten_store {P : Type} (x : Machine P) (s a : StrandId) (k : ObjKind) (o : ObjId) (v : Owned) :
    (stateWritten x s a k o v).store = x.store.setRoot (k.root o) (some (.owned v)) := rfl

theorem append_one (t : History) (s a : StrandId) (k : EvKind) :
    Creation.appendEvents t s a [k] = t.push ⟨s, k, a, false⟩ := by
  rw [Creation.append_cons, Creation.append_nil]

theorem lifecycleWrite_ended {P : Type} {m m' : Machine P} {s : StrandId} {holding : List ObjId}
    {d : Place} {v : Held} (h : lifecycleWrite m s holding d v = .ok m') : m'.ended = m.ended := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    rw [emit_ended]
  · cases h

theorem create_ended {P : Type} {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {d : Place}
    (h : create m s holding o kind walk value d = .ok m') : m'.ended = m.ended := by
  simp only [create] at h
  rw [lifecycleWrite_ended h, emit_ended]

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}

/-- The next object a strand creates is not recorded. -/
theorem unmade_next (reach : R.Reached m) (o : StrandId) : m.obj? (o, (m.counts o).creations) = none := by
  cases found : m.obj? (o, (m.counts o).creations) with
  | none => rfl
  | some ob =>
    exact absurd (reach.2.2.1.safe.bound _ _ (Machine.mem_of_obj? found)) (Nat.lt_irrefl _)

/-- What a creation's step leaves, in the terms of its two writes. -/
structure Step (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (v : Owned) (d : Place)
    (k : ObjKind) (o : ObjId) (n : P) : Prop where
  reached : R.Arrived m'
  live : m'.ended = none
  strand : m'.strand? s =
    some { st with steps := st.steps + 1, frames := { f with point := n } :: callers }
  stored : (store.setRoot (k.root o) (some (.owned v))).put d (some (.owned (.handle o))) = some m'.store
  trace : m'.trace = Creation.createdTrace (m.afterRow s store evs).trace s
    ((m.afterRow s store evs).originOf s) k o d

theorem step_of (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create k w v d n)) :
    Step R m m' s st f callers store evs v d k (f.origin, (m.counts f.origin).creations) n := by
  have sid : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  have reach := hfrom.1
  obtain ⟨mc, e, hmc, he⟩ := create_machine hfrom run.2.2.2.1 run.2.2.2.2.1 hfr hres
  have straight : st.redirect = [] := (exitStackOrigins C P Ty R m s st reach run.2.1 hfrom.2.2.1).1
  rw [Strand.reached_nil straight, Machine.afterRow_counts, sid] at hmc
  have stored := create_ok_store hmc
  rw [Machine.afterRow_store] at stored
  have recOn : (m.afterRow s store evs).record = true :=
    (Machine.afterRow_record m s store evs).trans hfrom.2.1.1
  have found : mc.strand? s = some st := by
    unfold Machine.strand?
    rw [create_strands hmc]
    exact (ExitOthers.afterRow_strand? m s store evs s).trans hfrom.2.2.1
  refine ⟨hfrom.next_reached, ?_, ?_, ?_, ?_⟩
  · rw [he]
    change mc.ended = none
    rw [create_ended hmc]
    unfold Machine.afterRow
    rw [noteClaims_ended, emit_ended]
    exact run.2.1
  · rw [he, ExitOthers.commit_strand?]
    exact FrameStep.strand?_setStrand_self _ sid (y := st) found
  · rw [he]
    exact stored
  · have written := Creation.creation_trace recOn hmc
    rw [he]
    exact written

/-- The handle goes to a declared own-mode binding of the running frame. -/
theorem destination (reach : R.Reached m) (run : R.Running m s st f)
    (hres : R.result m st f = .ok store evs (.create k w v d n)) :
    ∃ name fn j b, d = Place.binding f.act name ∧ machineName name = false ∧
      R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.isOwn name = true := by
  have real := reach.1
  obtain ⟨fn, j, point, rz⟩ := realizes_at real run
  unfold Realized.result at hres
  rw [hres] at rz
  obtain ⟨c, input, node, hnode, acts, _⟩ := stepRealizes_ok rz
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some hnode
  have form := Creation.formed_at real.2.1 hb hi hn
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨name, src, ty, last, hd⟩, _⟩ := Creation.next_of_create hn acts.2
  have own : b.isOwn name = true :=
    Guards.own_of_formed form _ (Ev.mem_of_getLast? last) name List.mem_cons_self
  refine ⟨name, fn, j, b, hd, ?_, point, hb, own⟩
  cases eq : b.decl? name with
  | none => simp [Body.isOwn, eq] at own
  | some pair =>
    obtain ⟨t, mode⟩ := pair
    simp [Body.isOwn, eq] at own
    subst mode
    exact Creation.declared_name real.2.2.2.2.2.2.2.2.1 hb eq

/-- The handle goes to a binding of the running frame, in a library body too. -/
theorem destination_own (reach : R.Reached m) (run : R.Running m s st f)
    (hres : R.result m st f = .ok store evs (.create k w v d n)) : ∃ name, d = Place.binding f.act name := by
  rcases running_cases reach.1 run with _ | library
  · obtain ⟨name, _, _, _, eq, _⟩ := destination reach run hres
    exact ⟨name, eq⟩
  · exact library.dests hres d (by simp [Control.pendingDest])

/-- The state write leaves every root the strand reads as it was. -/
theorem state_same {home : StrandId → StrandId} {x : Store} {k : ObjKind} {o : ObjId} {holding : List ObjId} (fresh : o ∉ holding) (id : StrandId) :
    SameOn (Readable home id holding) x (x.setRoot (k.root o) (some (.owned v))) where
  root := by
    intro r hr
    apply Store.root?_setRoot_other
    intro eq
    subst eq
    cases k with
    | shared => exact fresh hr
    | _ => exact hr
  act := fun _ _ _ => Iff.rfl

theorem new_unread {home : StrandId → StrandId} {k : ObjKind} {o : ObjId} {holding : List ObjId} (fresh : o ∉ holding) (id : StrandId) :
    ¬ Readable home id holding (k.root o) := by
  cases k with
  | shared => exact fresh
  | _ => exact fun h => h

/-- The creation and the state write name no root but the new object's. -/
theorem state_apart {Z : Root → Prop} {k : ObjKind} {o : ObjId} (away : ¬ Z (k.root o)) (s a : StrandId) :
    ∀ e ∈ [(⟨s, .create o, a, false⟩ : Event), ⟨s, Creation.written ⟨k.root o, []⟩, a, false⟩],
      EvApart Z e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · refine ⟨?_, ?_, ?_, fun _ eq => (by cases eq), fun _ eq => (by cases eq)⟩
    · intro _ _ _ eq
      cases eq
    · intro _ eq
      cases eq
    · intro _ eq
      cases eq
  · obtain rfl := List.mem_singleton.mp he
    refine ⟨?_, ?_, ?_, fun _ eq => (by cases eq), fun _ eq => (by cases eq)⟩
    · intro _ _ _ eq
      cases eq
    · intro _ eq _
      cases eq
      exact away
    · intro _ eq
      cases eq

/-- What the state write leaves of what a strand's frames read, and of the
shape of the store. -/
structure StateWrite (home : StrandId → StrandId) (x : Store) (k : ObjKind) (o : ObjId) (v : Owned) (s : StrandId) (holding : List ObjId) : Prop where
  same : SameOn (Readable home s holding) x (x.setRoot (k.root o) (some (.owned v)))
  unique : (x.roots.map (·.1)).Nodup
  uniqueAfter : ((x.setRoot (k.root o) (some (.owned v))).roots.map (·.1)).Nodup
  ranges : rangesWellFormed x = true
  rangesAfter : rangesWellFormed (x.setRoot (k.root o) (some (.owned v))) = true
  walk : WalkFacts (Readable home s holding) x

theorem state_write {o : ObjId} {ctl : Control P} (reach : R.Reached m)
    (run : R.Running m s st f) (hres : R.result m st f = .ok store evs ctl)
    (fresh : o ∉ st.holding) (ranges : rangesWellFormed store = true) :
    StateWrite R.order.home store k o v s st.holding := by
  have clean : Reachability.Clean store := by
    have wf := reach.2.2.1.wellFormed
    have exec := hres
    unfold Realized.result at exec
    exact Reachability.Clean.row _ ⟨wf.2.1, reach.2.2.1.activationIds_nodup⟩ exec
  refine ⟨state_same fresh s, clean.1, HandleCount.unique_set clean.1 _ _, ranges, ?_,
    walkFacts_of_refs ?_ s st.holding ranges⟩
  · apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact List.all_eq_true.mp ranges z (List.mem_filter.mp hz).1
  · intro r x ts hr ht
    exact StackOrder.refsAfterRow reach run hres (ov_root?_mem hr) ht

theorem below_of_accessible {ord : ActOrder} {a : ActId} {k : Nat} {r : Root} (h : ExitFacts.accessible ord a r)
    (lt : ord.rank a < k) : RootBelow ord.rank k r := by
  cases r with
  | binding => exact Nat.lt_of_le_of_lt h.le lt
  | _ => exact True.intro

/-- The state write leaves the frozen values of the objects there are, so a
frame keeps what it names of frozen values. -/
theorem state_kept {o : ObjId} {ctl : Control P} (reach : R.Reached m) (history : R.AgreedRun m)
    (run : R.Running m s st f) (res : R.result m st f = .ok store evs ctl)
    (unmade : m.obj? o = none) {g : Frame P} (mem : g ∈ st.frames) :
    FrozenBindings.FrozenKept store (store.setRoot (k.root o) (some (.owned v))) g.act := by
  have other : ∀ x, FrozenSteps.Lives m x →
      (store.setRoot (k.root o) (some (.owned v))).root? (.frozen x) = store.root? (.frozen x) := by
    rintro x ⟨ob, found, _⟩
    apply Store.root?_setRoot_other
    intro eq
    cases k with
    | frozen =>
      cases eq
      rw [unmade] at found
      cases found
    | _ => cases eq
  refine ⟨fun p x held => other x (FrozenSteps.row_lives reach run res held), fun name e root q hq inside => ?_⟩
  obtain ⟨x, eq, lives⟩ := FrozenFrames.row_argument reach history run res mem root hq inside
  rw [eq]
  exact other x lives

/-- No handle the row's store holds names the new object. -/
theorem new_unhandled {o : ObjId} {ctl : Control P} (reach : R.Reached m)
    (run : R.Running m s st f) (res : R.result m st f = .ok store evs ctl)
    (unmade : m.obj? o = none) : ¬ Handled store (k.root o) := by
  rintro ⟨x, p, eq, held⟩
  obtain ⟨ob, found, _⟩ := FrozenSteps.row_lives reach run res held
  cases k with
  | frozen =>
    cases eq
    rw [unmade] at found
    cases found
  | _ => cases eq

/-- What the first write leaves of the frames that wait: each agrees as it did
after the row, the handle's place still exempt. -/
theorem after_state {o : ObjId} (hfrom : R.StepFrom m s st m')
    (run : R.Running m s st f) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs (.create k w v d n))
    (step : Step R m m' s st f callers store evs v d k o n)
    (root : ∃ name, d = Place.binding f.act name) (fresh : o ∉ st.holding) (unmade : m.obj? o = none)
    (ranges : rangesWellFormed store = true) (a : StrandId)
    (old : (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) st.frames [d] f callers) :
    (R.valuedAt m).SuspendedAgree (stateWritten (m.afterRow s store evs) s a k o v) st.frames [d] f callers := by
  have reach := hfrom.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hfrom.2.2.1
  have sid : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  have ids : ∀ g ∈ st.frames, R.order.home g.act.1 = s :=
    fun g hg => (ExitHistory.frame_ids reach run.2.1 mem g hg).trans sid
  have sub : ∀ g ∈ callers, g ∈ st.frames := by
    intro g hg
    rw [hfr]
    exact List.mem_cons_of_mem _ hg
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  have older : ∀ g ∈ callers, R.order.rank g.act < R.order.rank f.act := fun g hg =>
    ((List.pairwise_cons.mp order).1 g hg).2
  have rowStore : (m.afterRow s store evs).store = store := Machine.afterRow_store m s store evs
  have write := state_write (k := k) (v := v) reach run hres fresh ranges
  rw [← rowStore] at write
  have same : SameOn (Readable R.order.home s st.holding) (m.afterRow s store evs).store
      (stateWritten (m.afterRow s store evs) s a k o v).store := write.same
  have nd : ((m.afterRow s store evs).store.roots.map (·.1)).Nodup := write.unique
  have nd' : ((stateWritten (m.afterRow s store evs) s a k o v).store.roots.map (·.1)).Nodup :=
    write.uniqueAfter
  have rangesRow : rangesWellFormed (m.afterRow s store evs).store = true := write.ranges
  have rangesNew : rangesWellFormed (stateWritten (m.afterRow s store evs) s a k o v).store = true :=
    write.rangesAfter
  have walk : WalkFacts (Readable R.order.home s st.holding) (m.afterRow s store evs).store := write.walk
  -- a waiting frame's bindings hold after the step what they held after the row
  have kept : ∀ g ∈ callers, ∀ x, m'.store.root? (.binding g.act x) = store.root? (.binding g.act x) := by
    intro g hg x
    obtain ⟨name, eq⟩ := root
    have put := step.stored
    rw [eq, Place.binding, Store.put_root] at put
    have other : Root.binding g.act x ≠ .binding f.act name := by
      intro h
      have lt := older g hg
      rw [(Root.binding.inj h).1] at lt
      exact Nat.lt_irrefl _ lt
    rw [← Option.some.inj put, Store.root?_setRoot_other _ _ other,
      Store.root?_setRoot_other _ _ (by cases k <;> (intro h; cases h))]
  have states := stateRootsHeld C P Ty R m' s _ step.reached step.live step.strand
  have dests : ∀ above ∈ st.frames, ∀ q ∈ above.dests, q.root.isFrozen = false → Readable R.order.home s st.holding q.root := by
    have reads := ExitOthers.dests_readable stateRootsHeld step.reached step.live step.strand
    intro above habove q hq
    rw [hfr] at habove
    rcases List.mem_cons.mp habove with eq | habove
    · rw [eq] at hq
      exact reads { f with point := n } List.mem_cons_self q hq
    · exact reads above (List.mem_cons_of_mem _ habove) q hq
  have holds : ∀ g ∈ callers, ExitFacts.atFrame R g (ExitFacts.frameStatesHeld store st.holding g.act) := by
    intro g hg fn j b u hn hb hu
    have before := (states g (List.mem_cons_of_mem _ hg)).2 fn j b u hn hb hu
    have back : ∀ x, ExitFacts.selectionHeld m'.store st.holding g.act x →
        ExitFacts.selectionHeld store st.holding g.act x := by
      intro x h held ts hr ht
      rw [← kept g hg] at hr
      exact h held ts hr ht
    exact ⟨fun z hz hv => back _ (before.1 z hz hv), fun x t hi row => back _ (before.2 x t hi row)⟩
  have appended : (stateWritten (m.afterRow s store evs) s a k o v).trace = (m.afterRow s store evs).trace ++
      [(⟨s, .create o, a, false⟩ : Event), ⟨s, Creation.written ⟨k.root o, []⟩, a, false⟩].toArray := by
    simp [stateWritten, Creation.appendEvents]
  have still : FrozenStill R (R.val m) (m.afterRow s store evs)
      (stateWritten (m.afterRow s store evs) s a k o v) callers := by
    refine ⟨?_, fun g hg => ?_, fun g hg => ?_, _, appended, state_apart ?_ s a⟩
    · rw [rowStore]
      exact (row_lentKept reach hfrom.2.2.2.2.2.1 run hfr hres).lentIn
    · rw [stateWritten_store, rowStore]
      exact state_kept reach hfrom.2.2.2.2.2.1 run hres unmade (sub g hg)
    · obtain ⟨fn, j, b, node, u, out, at'⟩ := SharesKept.at_of reach run hres
      have after := SharesKept.after_row reach hfrom.2.2.2.2.2.1 run hfr hres at'
        (at'.unbegun fun _ _ _ eq => by cases eq)
      rw [rowStore] at same
      rw [stateWritten_store] at same ⊢
      rw [rowStore] at same ⊢
      have bindings : ∀ g ∈ st.frames, ∀ x, (store.setRoot (k.root o) (some (.owned v))).root? (.binding g.act x) =
          store.root? (.binding g.act x) := fun g hg x => same.root _ (ids g hg)
      refine SharesKept.Keeps.lands (frames := st.frames) (frames' := st.frames) reach ranges
        (.of_same (bindings g (sub g hg))) (state_kept reach hfrom.2.2.2.2.2.1 run hres unmade (sub g hg)) ?_
        (fun r _ _ => congrFun (SharesKept.rootTy_same bindings) r) (after.keeps g hg)
      rintro r nf ⟨x, held, ts, root, targets, sel, fn, j, b, u, point, body, state, z, hz, valid, rfl⟩
      exact same.root r (readable_of_accessible (ids g (sub g hg)) r nf
        (SharesKept.of_points (StackOrder.targetsAfterRow reach run hres root targets) sel)
        (SharesKept.of_points ((holds g hg fn j b u point body state).1 z hz valid held ts root targets) sel))
    · rw [rowStore]
      exact new_unhandled reach run hres unmade
  refine suspendedAgree_local (R := R.valuedAt m) (frames := st.frames) (older := callers) sub ?_ ?_ ?_
    callers [d] f (by rw [hfr]; exact List.mem_cons_self) (fun _ hg => hg) old
  · intro g hg holes rel agree
    refine frameAgreesAt_local (R := R.valuedAt m) (holding := st.holding) same
      ⟨still.lent, still.kept, still.lands, still.apart⟩ hg nd nd' walk
      (fun g' hg' _ => ids g' hg') (sub g hg) (readable_of_accessible (ids g (sub g hg)))
      (rangesNew.trans rangesRow.symm) ?_ ?_ ?_ (fun _ _ _ _ _ _ _ => .inl rfl) agree
    · intro _ _ b _ _ _ _
      refine ⟨?_, ?_⟩
      · intro x t hi held ts hr ht
        rw [rowStore, ← kept g hg] at hr
        exact StackOrder.parameterRoots step.reached g.act b x t hi held ts hr ht
      · intro z _ _
        refine ⟨ExitFacts.accessible.self, fun held ts hr ht => ?_⟩
        rw [rowStore] at hr
        exact ⟨ExitHistory.recordedAfter reach run hres _ _ _ hr ht,
          StackOrder.targetsAfterRow reach run hres hr ht⟩
    · rw [rowStore]
      exact holds g hg
    · refine ⟨_, [], ?_, state_apart (k := k) (new_unread fresh s) s a, by simp⟩
      rw [appended]
      simp
  · intro g hg above habove
    exact waitsHeldAt_local (R := R.valuedAt m) same (fun _ => ids g (sub g hg)) (fun _ => ids above habove)
  · exact fun g hg above ha rest holes hm => ExitOthers.pendingHeld_roots (R := R.valuedAt m) same
      (fun k hk _ => ids k hk) dests
      g (sub g hg) above ha rest holes fun x hx => sub x (hm x hx)

/-- The first write leaves the running frame's agreement as it was too, read at
the state after its node: the frame uses only states its strand holds, and the
new object is none of them. -/
theorem running_state {o : ObjId} {fn j : Nat} {b : Body Ty} {node : Node Ty} {input out : AState Ty}
    {holes : List Place} {name : String} {src : Src Ty} {ty : Ty}
    (reach : R.Reached m) (history : R.AgreedRun m) (run : R.Running m s st f)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.create k w v d n))
    (fresh : o ∉ st.holding) (unmade : m.obj? o = none)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node)
    (last : node.evs.getLast? = some (.share name src ty))
    (state : R.stateAt fn j = some input) (after : R.outAt fn j = some out) (a : StrandId)
    (old : frameAgrees R.lent R.tc (R.val m f) store (m.afterRow s store evs).trace
      (R.rootTy st.frames store) b f.act holes [] out = true) :
    frameAgrees R.lent R.tc (R.val m f) (store.setRoot (k.root o) (some (.owned v)))
      (stateWritten (m.afterRow s store evs) s a k o v).trace
      (R.rootTy st.frames (store.setRoot (k.root o) (some (.owned v)))) b f.act holes [] out = true := by
  let r : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input, output := out, store, events := evs
      ctl := .create k w v d n, runs := reach.bare, running := run, point, body, atNode
      state, out := after, result := hres }
  have states : ExitFacts.frameStatesHeld store st.holding f.act b out := by
    refine output_states_held r hfr ?_ ?_
    · intro y p gs mem
      have only := StateLanding.alone r mem rfl
      change node.evs = _ at only
      rw [only] at last
      simp at last
    · intro y mem
      have only := StateLanding.alone r mem rfl
      change node.evs = _ at only
      rw [only] at last
      simp at last
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have ids : ∀ g ∈ st.frames, R.order.home g.act.1 = s :=
    fun g hg => (ExitHistory.frame_ids reach run.2.1 mem g hg).trans (ExitOthers.strand_id run.2.2.1)
  have id : R.order.home f.act.1 = s := ids f (by rw [hfr]; exact List.mem_cons_self)
  have within := readable_of_accessible (holding := st.holding) id
  have write := state_write (k := k) (v := v) reach run hres fresh (ExitOthers.rangesWellFormed_of_frameAgrees old)
  have roots : ∀ y held ts, store.root? (.binding f.act y) = some held → held.targets = some ts →
      ExitFacts.rootsOf ts held.support (ExitFacts.accessible R.order f.act) :=
    fun _ _ _ hr ht => StackOrder.targetsAfterRow reach run hres hr ht
  have named : ∀ y, ExitFacts.selectionHeld store st.holding f.act y →
      NamedIn (fun r => r.isFrozen = false → Readable R.order.home s st.holding r) store f.act y := fun y h =>
    namedIn_of within (roots y) h
  have bindings : ∀ g ∈ st.frames, ∀ x, (store.setRoot (k.root o) (some (.owned v))).root? (.binding g.act x) =
      store.root? (.binding g.act x) := fun g hg x => write.same.root _ (ids g hg)
  have types : R.rootTy st.frames (store.setRoot (k.root o) (some (.owned v))) = R.rootTy st.frames store :=
    SharesKept.rootTy_same bindings
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have kept := state_kept (k := k) (v := v) reach history run hres unmade top
  have appended : (stateWritten (m.afterRow s store evs) s a k o v).trace = (m.afterRow s store evs).trace ++
      [(⟨s, .create o, a, false⟩ : Event), ⟨s, Creation.written ⟨k.root o, []⟩, a, false⟩].toArray := by
    simp [stateWritten, Creation.appendEvents]
  -- the row's own checks give where the references into frozen values lead
  obtain ⟨fn', j', b', node', a', out', at'⟩ := SharesKept.at_of reach run hres
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans point))
  obtain rfl := Option.some.inj (at'.body.symm.trans body)
  obtain rfl := Option.some.inj (at'.atNode.symm.trans atNode)
  obtain rfl := Option.some.inj (at'.left.symm.trans after)
  have ends : ∀ o hd p, Control.create k w v d n ≠ .atomicBegin o hd p := fun _ _ _ eq => by cases eq
  obtain ⟨G, shared⟩ := (SharesKept.after_row reach history run hfr hres at' (at'.unbegun ends)).frame
    (at'.no_begin ends)
  have paths := SharesKept.output_paths (SharesKept.contextOf reach history run hfr hres at') at'.output
  rw [types]
  refine frameAgrees_named (row_lentKept reach history run hfr hres).lentIn write.same kept ?_ ⟨_, appended, state_apart (new_unhandled reach run hres unmade) s a⟩
    write.unique write.uniqueAfter write.walk (fun _ => id) (write.rangesAfter.trans write.ranges.symm) ?_ ?_
    ⟨_, [], by rw [appended]; simp, state_apart (k := k) (new_unread fresh s) s a, by simp⟩ (.inl rfl) old
  · intro g hg valid held root inside
    have reads := (SharesKept.holder_of_frame shared hg valid).kept (rt' := R.rootTy st.frames store) (fun _ => rfl)
      (paths g hg) write.ranges (.of_same (bindings f top)) kept (fun r nf points => ?_) fun _ _ _ => rfl
    · exact reads.lands (fun _ => rfl) ((bindings f top _).trans root) inside
    · obtain ⟨held, ts, root, targets, sel⟩ := points
      exact write.same.root r (within r nf (SharesKept.of_points (roots _ _ _ root targets) sel)
        (SharesKept.of_points (states.1 g hg valid held ts root targets) sel))
  · intro x t mem row
    exact named _ (states.2 x t mem row)
  · intro g hg valid
    exact ⟨named _ (states.1 g hg valid),
      fun held ts hr ht => ExitHistory.recordedAfter reach run hres _ _ _ hr ht⟩

/-- An owned result lands in an own-mode binding, and an atomic statement binds
a reference, so the write keeps the declared types of the stack's roots. -/
theorem landed_types {u u' : Store} {h : Held} {name : String} {fn j : Nat} {b : Body Ty}
    (reach : R.Reached m) (mem : st ∈ m.strands) (hfr : st.frames = f :: callers)
    (hd : d = Place.binding f.act name) (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (own : b.isOwn name = true) (put : u.put d (some h) = some u') :
    R.rootTy st.frames u' = R.rootTy st.frames u := by
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  refine RowShares.stackRootTy_put put ?_
  intro _ g hg c hc x hx same
  rw [hd] at same
  obtain ⟨act, eq⟩ := Root.binding.inj same
  subst eq
  have running : g = f := by
    rw [hfr] at hg
    rcases List.mem_cons.mp hg with h | h
    · exact h
    · have lt := ((List.pairwise_cons.mp order).1 g h).2
      exact absurd lt (by rw [← act]; exact Nat.lt_irrefl _)
  subst running
  rw [point, Option.bind_some] at hc
  obtain rfl := Option.some.inj (body.symm.trans hc)
  obtain ⟨t, decl⟩ := Guards.binder_ref reach.1.2.2.2.1 body hx
  rw [Guards.not_own_of_ref decl] at own
  cases own

end WaitingCreate

open WaitingCreate in
/-- Block F (#1145): `CreateKeepsSuspended`, for every program. -/
theorem createKeepsSuspended : CreateKeepsSuspended := by
  intro C P Ty _ _ R m m' s st f callers store evs k w v d n hfrom hp hm hfr hres old
  have reach := hfrom.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hfrom.2.2.1
  obtain ⟨_, _, hss⟩ := stepBy_next hfrom.2.2.2.1
  have run : R.Running m s st f :=
    ⟨⟨reach.2.2.1, reach.2.2.1.still hfrom.2.2.2.1 hfrom.2.2.1 hp hm hfr⟩, (stepStrand_next_shape hss).1, hfrom.2.2.1, hp, hm, callers, hfr⟩
  -- with no frame waiting there is nothing to keep, and a waiting frame gives the ranges
  by_cases empty : callers = []
  · subst empty
    simp [SeqRun.SuspendedAgree]
  have ranges : rangesWellFormed store = true := by
    cases callers with
    | nil => exact absurd rfl empty
    | cons g rest =>
      rw [SeqRun.SuspendedAgree] at old
      obtain ⟨⟨_, _, _, _, _, _, _, agree⟩, _⟩ := old
      rw [Machine.afterRow_store] at agree
      exact ExitOthers.rangesWellFormed_of_frameAgrees agree
  have step := step_of hfrom run hfr hres
  obtain ⟨name, fn, j, b, hd, user, point, body, own⟩ := destination reach run hres
  have fresh := Hold.unheld reach hfrom.2.2.1 f.origin
  have written := after_state hfrom run hfr hres step ⟨name, hd⟩ fresh (unmade_next reach f.origin) ranges
    ((m.afterRow s store evs).originOf s) old
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  have older : ∀ g ∈ callers, R.order.rank g.act < R.order.rank f.act := fun g hg =>
    ((List.pairwise_cons.mp order).1 g hg).2
  have stored := step.stored
  refine localWriteBelow (R := R) (s := s) (a := (m.afterRow s store evs).originOf s) (name := name)
    (v := .handle (f.origin, (m.counts f.origin).creations)) (d := d) (fun _ h => List.mem_singleton.mp h)
    (by rw [hd]; rfl) user ?_ ?_ ?_ ?_ ?_ ?_ ?_ older written
  · rw [hd, Place.binding, Store.put_root] at stored
    rw [stateWritten_store, Machine.afterRow_store]
    exact (Option.some.inj stored).symm
  · exact step.trace.trans (append_one _ _ _ _)
  · rintro ⟨r, x⟩ hx below
    rcases List.mem_cons.mp hx with eq | hx
    · cases eq
      cases k <;> exact True.intro
    · have hx' := (List.mem_filter.mp hx).1
      rw [Machine.afterRow_store] at hx'
      cases x with
      | owned => exact True.intro
      | ref q =>
        obtain ⟨a, y, rfl, sel⟩ := StackOrder.refsAfterRow reach run hres hx' (ts := [q]) rfl
        exact below_of_accessible (sel.1 q (List.mem_singleton_self q)) below
      | range q es =>
        obtain ⟨a, y, rfl, sel⟩ := StackOrder.refsAfterRow reach run hres hx' (ts := es) rfl
        have base := sel.2 q (by simp [Held.support, RefSupport.places, Held.base])
        exact ⟨below_of_accessible base below,
          fun z hz => below_of_accessible (sel.1 z hz) below⟩
  · intro r x below hr q hq
    by_cases eq : r = k.root (f.origin, (m.counts f.origin).creations)
    · subst eq
      rw [stateWritten_store, Store.root?_setRoot_self] at hr
      cases hr
      simp [Held.selectors] at hq
    · rw [stateWritten_store, Store.root?_setRoot_other _ _ eq, Machine.afterRow_store] at hr
      exact keysAfterRow reach run hres _ r x below hr q hq
  · intro r x ts hr ht
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt step.reached _ _ _ hr ht
    exact ⟨i, last⟩
  · apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · have hz' := (List.mem_filter.mp hz).1
      rw [Machine.afterRow_store] at hz'
      exact List.all_eq_true.mp ranges z hz'
  · have put : (stateWritten (m.afterRow s store evs) s ((m.afterRow s store evs).originOf s)
        k (f.origin, (m.counts f.origin).creations) v).store.put d
          (some (.owned (.handle (f.origin, (m.counts f.origin).creations)))) = some m'.store := by
      rw [stateWritten_store, Machine.afterRow_store]
      exact stored
    exact landed_types reach mem hfr hd point body own put

end Kernel
