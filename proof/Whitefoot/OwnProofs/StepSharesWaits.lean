import Whitefoot.OwnProofs.ExitHoldWait
import Whitefoot.OwnProofs.SharesBound
import Whitefoot.OwnProofs.StatementBindingsTyped

/-!
# The shared targets of a strand that waits

A strand that joins, or that begins an atomic statement, waits at its node: the
row leaves the frame there (`stayed_lands`), and a later step of the strand
takes it along the node's edge. A join of one binding puts the joined strand's
result at the binding (`SharesKept.bound_lands`); a statement that takes effect
binds its variable to the object's whole state, whose declared type every
binding of the stack that names the object agrees on
(`StatementBindings.bindersTyped_reached`).
-/

namespace Kernel
namespace StepShares

open RowShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-! ## A frame that stays at its node -/

/-- Every frame of a strand keeps the shared targets where the step leaves
the running frame at its node. -/
theorem stayed_lands (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers) {X : Strand P}
    (own : m'.strand? s = some X) {f' : Frame P} (stack : X.frames = f' :: callers) (act : f'.act = f.act)
    (point : f'.point = f.point) (wf : rangesWellFormed m'.store = true)
    (top : Keeps R (R.val m f) m'.store st.frames f)
    (keeps : ∀ g ∈ callers, Keeps R (R.val m g) m'.store st.frames g) :
    ∀ g ∈ X.frames, Keeps R (R.val m' g) m'.store X.frames g := by
  obtain ⟨fn, j, _, _, _, atPoint, _⟩ := id top
  have types : R.rootTy X.frames = R.rootTy st.frames := by
    rw [stack, hfr]
    exact rootTy_top act atPoint (by rw [point]; exact atPoint)
  intro g mem
  rw [stack] at mem
  rcases List.mem_cons.mp mem with eq | hg
  · rw [eq]
    exact Keeps.land hfrom.1 wf (SharesKept.carried (g := f) hfrom.1 hfrom.2.2.2.1 hfrom.2.2.1 own hfr stack act
      (.inl ⟨rfl, rfl⟩)) ((top.frame point act).types (congrFun types m'.store))
  · refine waiting_lands hfrom hfr own stack hg hg wf ?_
    exact (keeps g hg).types (congrFun types m'.store)

/-- What each frame of the running strand keeps where the store agrees at each
root the strand reads and keeps the frozen values its frames stand on. -/
theorem same_keeps (reach : R.Reached m) (live : m.ended = none) (agree : R.AllAgree m) (shares : R.AllShare m)
    (hs : m.strand? s = some st) {u : Store}
    (same : ∀ r, StrandLocal.Readable s st.holding r → u.root? r = m.store.root? r)
    (frozen : ∀ x, u.root? (.frozen x) = m.store.root? (.frozen x)) :
    ∀ g ∈ st.frames, Keeps R (R.val m g) u st.frames g := by
  intro g mem
  have ids : ∀ g ∈ st.frames, g.act.1 = s :=
    fun g hg => (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some hs) g hg).trans
      (ExitOthers.strand_id hs)
  have types : R.rootTy st.frames u = R.rootTy st.frames m.store :=
    rootTy_same fun g hg _ => same _ (ids g hg)
  exact Keeps.kept reach (ranges_at live agree hs mem) (.of_same fun _ => same _ (ids g mem))
    (.of_all frozen) (fun r nf named => by
      obtain ⟨reached, held⟩ := named_at reach live hs mem named
      exact same r (StrandLocal.readable_of_accessible (ids g mem) r nf reached held))
    (fun r _ _ => congrFun types r) (shares live s st hs g mem)

/-! ## A node of one event -/

theorem single_of {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {e : Ev Ty}
    (formed : nodeFormed c a node.evs = true) (last : node.evs.getLast? = some e)
    (alone : e.standsAlone = true) : node.evs = [e] := by
  have any : node.evs.any Ev.standsAlone = true :=
    List.any_eq_true.mpr ⟨e, Ev.mem_of_getLast? last, alone⟩
  simp only [nodeFormed, Bool.and_eq_true, any, Bool.not_true, Bool.false_or, beq_iff_eq] at formed
  obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp formed.1.1.2
  rw [eq] at last ⊢
  simp only [List.getLast?_singleton, Option.some.injEq] at last
  rw [last]

/-- The store after all the accesses of a row. -/
theorem final_snapshot (d : RowDone C P Ty) :
    d.snapshot (RowEvent.accesses d.events).length = some d.store := by
  have facts := (rowPrefixCorrespondence C P Ty d).2.1 _ _ _ d.finalBoundary
  have final := facts.2.2.2.1
  rw [facts.2.1] at final
  exact final

theorem first_snapshot (d : RowDone C P Ty) : d.snapshot 0 = some d.m.store :=
  (RowPrefix.entry (r := d.st.reach) (start := d.start)
    (initial := d.m.store)).storeBefore (point := d.f.point)

/-- The row of a node with no access leaves the store as it was. -/
theorem quiet_row (d : RowDone C P Ty) (silent : nodeAccesses d.widths d.context d.input d.node.evs = []) :
    d.store = d.m.store := by
  have count : (RowEvent.accesses d.events).length = 0 := by
    rw [d.toRowRun.access_count, silent]
    rfl
  have final := final_snapshot d
  rw [count, first_snapshot] at final
  exact (Option.some.inj final).symm

/-- A step that leaves the store and the running frame's node keeps the
invariant. -/
theorem allShare_stayed (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers)
    (stored : m'.store = m.store) {X : Strand P} (strands : m'.strands = Strands.setL m.strands X)
    (id : X.id = s) {f' : Frame P} (stack : X.frames = f' :: callers) (act : f'.act = f.act)
    (point : f'.point = f.point) : R.AllShare m' := by
  have reach := hfrom.1
  have live := live_of hfrom
  have shares := hfrom.2.2.2.2.1
  have hs := hfrom.2.2.1
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have wf : rangesWellFormed m'.store = true := by
    rw [stored]
    exact ranges_at live hfrom.2.1 hs top
  have keeps : ∀ g ∈ st.frames, Keeps R (R.val m g) m'.store st.frames g :=
    same_keeps reach live hfrom.2.1 shares hs (fun r _ => by rw [stored]) fun _ => by rw [stored]
  refine allShare_step hfrom strands id wf (fun _ _ _ _ _ _ _ => by rw [stored])
    (fun _ _ _ _ _ _ => .of_all fun _ => by rw [stored]) ?_
  exact stayed_lands hfrom hfr (own_strand hfrom strands id) stack act point wf (keeps f top)
    fun g hg => keeps g (by rw [hfr]; exact List.mem_cons_of_mem _ hg)

/-- A row that joins every strand its frame started, or the one whose result
goes to a binding. -/
theorem _root_.Kernel.joinStepShares : JoinStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs ctl hfrom hp hm hfr hres kind
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have run := running_of hfrom hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 run hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  have quiet : ∀ {e0 : Ev Ty}, node.evs.getLast? = some e0 → (e0 = .join ∨ ∃ x, e0 = .joinOne x) →
      store = m.store := by
    intro e0 last join
    have alone : e0.standsAlone = true := by rcases join with rfl | ⟨_, rfl⟩ <;> rfl
    have single := single_of at'.formed last alone
    refine quiet_row (contextOf hfrom.1 hfrom.2.2.2.2.2.1 run hfr hres at') ?_
    show nodeAccesses _ _ a node.evs = []
    rw [single]
    rcases join with rfl | ⟨_, rfl⟩ <;> rfl
  have control := at'.control
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  rcases kind with ⟨n, rfl⟩ | ⟨d, n, rfl⟩
  · have strands := Strands.join_strands step
    have stored := ControlSame.join_store step
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at stored
    have last : node.evs.getLast? = some .join := by
      have control := (Bool.and_eq_true_iff.mp control).2
      split at control
      · assumption
      · cases control
    exact allShare_stayed hfrom hfr (stored.trans (quiet last (.inl rfl))) strands id rfl rfl rfl
  · obtain ⟨i, y, _, _, _, strands⟩ := Strands.joinOne_strands step
    have stored := ControlSame.joinOne_store step
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at stored
    have last : ∃ x, node.evs.getLast? = some (.joinOne x) := by
      have control := (Bool.and_eq_true_iff.mp control).2
      split at control
      · exact ⟨_, by assumption⟩
      · cases control
    obtain ⟨x, last⟩ := last
    exact allShare_stayed hfrom hfr (stored.trans (quiet last (.inr ⟨x, rfl⟩))) strands id rfl rfl rfl

/-! ## The begin of an atomic statement -/

/-- The row of a begin writes its statement's binding alone. -/
theorem begin_roots (d : RowDone C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) :
    ∀ r, r ≠ .binding d.f.act n → d.store.root? r = d.m.store.root? r := by
  intro r ne
  have result := RowBinding.root_interval d.toRowContext (root := r) (first_snapshot d) (Nat.le_of_eq (Nat.zero_add _))
    (fun y _ _ => by
      by_cases read : y.access.kind = .read
      · rw [y.advance.read_store read]
      · obtain ⟨place, _⟩ := begin_write d.toRowContext only y read
        rcases RowKept.edit_of_advance y.advance with same | ⟨_, edit, _⟩
        · rw [same]
        · rcases edit with same | ⟨v, put⟩
          · rw [same]
          · rw [place] at put
            have eq := (Store.put_root y.before (.binding d.f.act n) v).symm.trans put
            rw [← Option.some.inj eq, Store.root?_setRoot_other _ _ ne])
  rw [Nat.zero_add, final_snapshot, Option.map_some, Option.some.injEq] at result
  exact result

/-- The state on entry to a begin holds its statement's binding invalid. -/
theorem begin_unheld (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : R.stateAt fn j = some a) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : node.evs = [.atomicBegin n p guard]) {h : Holder Ty} (mem : h ∈ a.holders) (valid : h.invalid = none) :
    h.name ≠ n := by
  intro named
  have ready := (FrameSteps.ready (StateRuns.stateTracking atomicStackHolds stateOriginsLanding R) reach run.2.1
    (List.mem_of_find?_eq_some run.2.2.1)).running run.2.2.2.2.1
  rw [hfr] at ready
  have binder : n ∈ b.atomicBinders := by
    unfold Body.atomicBinders
    exact List.mem_flatMap.mpr ⟨node, List.mem_of_getElem? atNode,
      List.mem_filterMap.mpr ⟨.atomicBegin n p guard, by rw [only]; simp, rfl⟩⟩
  have tracked : ExitFacts.trackedFrame R m.store m.trace st.holding f := ready.1.2.2
  obtain ⟨label, _⟩ := (tracked fn j b a point body state).2.1 n binder h mem named valid
  obtain ⟨o, after⟩ := StateLanding.closed_out (StateLanding.closed_of_formed reach.1.2.1 body) atNode label
  unfold Node.openAfter at after
  rw [only] at after
  have closed := (StateLanding.begin_open after).1
  cases closed

/-- On entry to a begin no valid reference depends on a key set in state
(`atomicSelectors`) [PRE-1, WAIT-1]. -/
theorem begin_stateless (d : RowDone C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {h : Holder Ty} (mem : h ∈ d.input.holders)
    (valid : h.invalid = none) {held : Held} (root : d.m.store.root? (.binding d.f.act h.name) = some held) {q : Place}
    (hq : q ∈ held.selectors) (o : ObjId) : q.root ≠ .state o := by
  intro inState
  have sources := (d.toRowWhole.outside_state d.reached).2
  simp only [atomicSelectors, Bool.and_eq_true] at sources
  have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
  have all := sources.1
  rw [begins, Bool.not_true, Bool.false_or] at all
  have one := List.all_eq_true.mp all h mem
  simp only [valid, root, Option.isSome_none, Bool.false_or, Option.all_some] at one
  have each := List.all_eq_true.mp (show held.selectors.all _ = true from one) q hq
  simp [inState] at each

/-- A begin keeps what each valid reference's key sets are known by: none lies
in state, and only the statement's binding changes. -/
theorem begin_keys (d : RowDone C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) (binder : n ∈ d.b.atomicBinders) (user : machineName n = false)
    (wf : rangesWellFormed d.m.store = true) {G : TargetMap} {h : Holder Ty} (mem : h ∈ d.input.holders)
    (valid : h.invalid = none) (named : h.name ≠ n)
    (keys : HolderKeys d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G h) :
    HolderKeys d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act G h := by
  have roots := begin_roots d only
  have entry : ∀ y, d.store.root? (.binding d.f.act (entryName y)) = d.m.store.root? (.binding d.f.act (entryName y)) :=
    fun y => roots _ fun eq => by
      have hm := Creation.entry_machine y
      rw [(Root.binding.inj eq).2, user] at hm
      cases hm
  intro held now
  have before : d.m.store.root? (.binding d.f.act h.name) = some held :=
    (roots _ fun eq => named (Root.binding.inj eq).2).symm.trans now
  have paths : ∀ l ∈ h.targets, .deref ∉ l.known.steps := fun l hl m =>
    (WaitingKept.state_paths d.reached d.body d.state h mem l hl).1 _ m rfl
  refine FrozenBindings.keysOf_kept wf (.of_all fun x => roots _ (by simp)) (fun y => ?_) paths ?_ ?_ (keys held before)
  · simp only [rootSel, entry y]
  · rintro q _ ⟨y, hy, e, root, he⟩
    exact ⟨y, hy, e, (entry y.1).trans root, he⟩
  · intro k _ _ q hq v _ reads
    have stateless := begin_stateless d only mem valid before hq
    obtain ⟨T, address, _⟩ := RowKeyEdits.reads_typed reads
    obtain ⟨_, typed⟩ := rooted_type address
    have nf : q.root.isFrozen = false := RowEdit.ClosedTypes.outside (fun _ => rfl) address
    obtain ⟨z, start, lies⟩ := reads_start wf reads
    have lies := lies nf
    have here : d.store.root? q.root = d.m.store.root? q.root := roots _ fun eq => by
      rw [eq, binder_untyped (d := d.toRowRun) binder] at typed
      cases typed
    have type := rootTy_off_state d.R d.st.frames d.m.store d.store stateless
    refine ⟨RowKeyEdits.reads_on wf nf here type ?_ reads, fun handle => ⟨?_, RowOperands.get_congr here⟩⟩
    · cases hr : k.known.root with
      | binding x => rfl
      | constant c => rfl
      | refParam y => simp only [rootSel, entry y]
      | state y =>
        exfalso
        rw [hr] at start
        simp only [rootSel] at start
        split at start
        · cases start
          exact stateless _ lies
        · cases start
    · rw [RowOperands.addressTy_congr here type]
      exact handle

/-- A row that begins an atomic statement. -/
theorem _root_.Kernel.atomicBeginStepShares : AtomicBeginStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs o hd n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨holding, strands⟩ := Strands.ctlAtomicBegin_strands step
  have holding : st.holding = [] := holding
  have stored := ControlSame.atomicBegin_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  have reach := hfrom.1
  have run := running_of hfrom hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨x, p, guard, last⟩ : ∃ x p guard, node.evs.getLast? = some (.atomicBegin x p guard) := by
    have control := at'.control
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have control := (Bool.and_eq_true_iff.mp control).2
    split at control
    · exact ⟨_, _, _, by assumption⟩
    · cases control
  have only := single_of at'.formed last rfl
  have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at' fun _ => holding
  let d : RowDone C P Ty := contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have only : d.node.evs = [.atomicBegin x p guard] := only
  have wf : rangesWellFormed (commit m1 e).store = true := by rw [show (commit m1 e).store = store from stored]; exact after.ranges
  have own := own_strand hfrom strands id
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have roots : ∀ r, r ≠ .binding f.act x → store.root? r = m.store.root? r := begin_roots d only
  have old := hfrom.2.2.2.2.1 (live_of hfrom) s st hfrom.2.2.1 f top
  obtain ⟨fn', j', b', a', G, point, body, state, shared⟩ := old
  rw [at'.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [at'.body] at body
  obtain rfl := Option.some.inj body
  rw [at'.state] at state
  obtain rfl := Option.some.inj state
  have ranges := ranges_at (live_of hfrom) hfrom.2.1 hfrom.2.2.1 top
  have paths := WaitingKept.state_paths reach at'.body at'.state
  have user := binder_user (d := d.toRowRun) only
  have binders := binder_mem (d := d.toRowRun) only
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_)
    (fun _ _ _ _ _ _ => .of_all (RowEdit.frozen_root (by
      rw [show (commit m1 e).store = store from stored]
      exact row_frozen reach hfrom.2.2.2.2.2.1 run hfr hres)))
    (stayed_lands hfrom hfr own rfl rfl rfl wf ⟨fn, j, b, a, G, at'.point, at'.body, at'.state, ?_⟩ fun g hg => ?_)
  · rw [show (commit m1 e).store = store from stored]
    exact (row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads
  · rw [show (commit m1 e).store = store from stored]
    refine frame_of_holders (fun h member valid => ⟨?_, begin_keys d only binders user ranges member valid
      (begin_unheld reach run hfr at'.point at'.body at'.atNode at'.state only member valid)
      (shared.2.1 h member valid)⟩) after.apart
    rcases witness_of_shared shared.1 member valid with ⟨v, hv, inside, ref⟩ | ⟨w, hw⟩
    · exact .inl ⟨v, (roots _ fun eq =>
        begin_unheld reach run hfr at'.point at'.body at'.atNode at'.state only member valid
          (Root.binding.inj eq).2).trans hv, inside, ref⟩
    apply Or.inr
    obtain ⟨resolved, suffix⟩ := paths h member w.loc hw.1.2.2.1
    refine ⟨w, witness_moved (n := x) hw (RowEdit.known_outside hw.1 fun _ => rfl) resolved suffix ranges ?_ ?_ roots (binder_untyped (d := d.toRowRun) binders store)
      (begin_unheld reach run hfr at'.point at'.body at'.atNode at'.state only member valid) ?_⟩
    · intro q hq o'
      exact atomicSources_holder (d.toRowWhole.outside_state d.reached).1 (by simp [Node.beginsAtomic, only]) member valid
        hw.1.1 hq o'
    · intro r hr
      exact rootTy_off_state R st.frames m.store store hr
    · intro y eq
      have hm := Creation.entry_machine y
      rw [eq, user] at hm
      cases hm
  · rw [show (commit m1 e).store = store from stored]
    exact after.keeps g hg

/-! ## A join that goes on -/

/-- A store without the activations of a list. -/
def dropped (acts : List ActId) (u : Store) : Store := acts.foldl Store.dropActivation u

theorem dropped_mem : ∀ (acts : List ActId) (u : Store), ∀ x ∈ (dropped acts u).roots, x ∈ u.roots
  | [], _, _, mem => mem
  | a :: acts, u, x, mem => by
    have below := dropped_mem acts (u.dropActivation a) x mem
    exact (List.mem_filter.mp below).1

theorem dropped_ranges {acts : List ActId} {u : Store} (wf : rangesWellFormed u = true) :
    rangesWellFormed (dropped acts u) = true :=
  List.all_eq_true.mpr fun x mem => List.all_eq_true.mp wf x (dropped_mem acts u x mem)

theorem dropped_frozen : ∀ (acts : List ActId) (u : Store) (x : ObjId),
    (dropped acts u).root? (.frozen x) = u.root? (.frozen x)
  | [], _, _ => rfl
  | a :: acts, u, x =>
    (dropped_frozen acts (u.dropActivation a) x).trans (RowEdit.frozen_root (RowEdit.frozen_drop a) x)

theorem dropped_outside {acts : List ActId} {u : Store} {act : ActId} (outside : passedRefsOutside u act = true) :
    passedRefsOutside (dropped acts u) act = true :=
  List.all_eq_true.mpr fun x mem => List.all_eq_true.mp outside x (dropped_mem acts u x mem)

theorem drop_set {u : Store} {a act : ActId} {x : String} (ne : a ≠ act) (v : Held) :
    (u.setRoot (.binding a x) (some v)).dropActivation act =
      (u.dropActivation act).setRoot (.binding a x) (some v) := by
  have keep : (a != act) = true := by simpa using ne
  simp only [Store.setRoot, Store.dropActivation, List.filter_cons, keep, ↓reduceIte, List.filter_filter]
  congr 2
  exact List.filter_congr fun z _ => Bool.and_comm _ _

theorem dropped_set {a : ActId} {x : String} (v : Held) : ∀ (acts : List ActId) (u : Store), a ∉ acts →
    dropped acts (u.setRoot (.binding a x) (some v)) = (dropped acts u).setRoot (.binding a x) (some v)
  | [], _, _ => rfl
  | act :: acts, u, no => by
    have ne : a ≠ act := fun eq => no (by rw [eq]; exact List.mem_cons_self)
    show dropped acts ((u.setRoot (.binding a x) (some v)).dropActivation act) = _
    rw [drop_set ne, dropped_set v acts _ fun mem => no (List.mem_cons_of_mem _ mem)]
    rfl

/-- The step of a strand at a join writes the joined strands' results, ends
their first activations and drops them. -/
theorem joining_writes {C : Type} [Code C P] {c : C} {env : Env} {n : Machine P} {e : List Effect}
    {ids : List StrandId} {next : P} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (h : stepStrand c env m s = .next n e) :
    ∃ w, joinResults (m.emit s (ids.map EvKind.join)) s st.reach ids = .ok w ∧
      n.store = dropped (ids.map fun i => (i, 0)) w.store ∧
      n.trace = (w.emit s ((ids.map fun i => (i, 0)).flatMap (activationEnd w))).trace := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    simp only [reduceCells_nil] at h₃
    cases h₃
    split at h
    · rename_i m₄ h₄
      cases h
      refine ⟨m₄, h₄, ?_, ?_⟩
      · simp only [ControlSame.setStrand_store, Machine.dropActivations, Machine.emit_store]
        rfl
      · rfl
    · cases h
  · cases h

theorem joinResults_none {r : StrandReach} : ∀ (ids : List StrandId) {n w : Machine P},
    joinResults n s r ids = .ok w →
      (∀ i ∈ ids, ((Strands.strandAt n.strands i).bind (·.resultTo)).isNone = true) → w = n
  | [], n, w, h, _ => by
    simp only [joinResults] at h
    cases h
    rfl
  | i :: ids, n, w, h, free => by
    have first := free i List.mem_cons_self
    have rest := fun i hi => free i (List.mem_cons_of_mem _ hi)
    simp only [joinResults] at h
    cases hx : n.strand? i with
    | none =>
      simp only [hx] at h
      exact joinResults_none ids h rest
    | some x =>
      have at' : Strands.strandAt n.strands i = some x := hx
      rw [at'] at first
      cases to : x.resultTo with
      | some d => simp [to] at first
      | none =>
        simp only [hx, to] at h
        exact joinResults_none ids h rest

theorem joinResults_one {r : StrandReach} {i : StrandId} {n w : Machine P} {y : Strand P} {d : Place} {v : Held}
    (h : joinResults n s r [i] = .ok w) (hy : n.strand? i = some y) (to : y.resultTo = some d)
    (result : y.result = some v) (straight : d.redirectBy r.redirect = d) :
    n.store.put d (some v) = some w.store ∧
      w.trace = (n.emit s (EvKind.ofWrite { kind := .write, place := d } d v)).trace := by
  simp only [joinResults, hy, to, result, straight] at h
  cases write : lifecycleWrite n s r.writeHolding d v with
  | error err => simp [write] at h
  | ok z =>
    simp only [write] at h
    cases h
    simp only [lifecycleWrite] at write
    split at write
    · rename_i t _ put
      cases write
      refine ⟨?_, ?_⟩
      · rw [Machine.emit_store]
        exact put
      · simp only [Machine.emit]
        split <;> rfl
    · cases write

theorem joinResults_result {r : StrandReach} {i : StrandId} {n w : Machine P} {y : Strand P} {d : Place}
    (h : joinResults n s r [i] = .ok w) (hy : n.strand? i = some y) (to : y.resultTo = some d) :
    ∃ v, y.result = some v := by
  cases result : y.result with
  | some v => exact ⟨v, rfl⟩
  | none => simp [joinResults, hy, to, result] at h

/-- The state a node's events leave, from its state on entry. -/
theorem out_of (reach : R.Reached m) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (state : R.stateAt fn j = some a) :
    R.outAt fn j = some (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1 ∧
      nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have inside := (List.getElem?_eq_some_iff.mp atNode).1
  have ins := Realized.ins_of_stateAt body state
  have left := (pass.atNode inside).after
  have input := Option.some.inj (Option.some.inj ((pass.atNode inside).before.symm.trans ins))
  simp only [Joins.output, input, atNode, Option.getD_some] at left
  exact ⟨Realized.outAt_of (R := R) body left, Creation.formed_at reach.1.2.1 body ins atNode⟩

/-- A joined strand has completed, so a strand with a frame is not one of
those a join goes on from. -/
theorem joined_frameless (reach : R.Reached m) {ids : List StrandId} (done : waitingAtJoin m ids = none)
    {t : StrandId} {o : Strand P} (ho : m.strand? t = some o) (frames : o.frames ≠ []) : t ∉ ids := by
  intro hi
  have no := List.find?_eq_none.mp (show ids.find? _ = none from done) t hi
  have omem : o ∈ m.strands := List.mem_of_find?_eq_some ho
  exact frames (((reached_strands reach.1 reach.2.2.1).2.2 o omem).done (by simpa [ho] using no))

omit [Code C P] [DecidableEq Ty] in
/-- Dropping the first activations of the joined strands leaves what every
other strand reads. -/
theorem dropped_reads {ids : List StrandId} (u : Store) {t : StrandId} {holding : List ObjId} (no : t ∉ ids)
    {r : Root} (reads : StrandLocal.Readable t holding r) :
    (dropped (ids.map fun i => (i, 0)) u).root? r = u.root? r := by
  refine StoreSame.foldDrop_same _ u fun a ha y eq => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  subst eq
  have same : i = t := reads
  exact no (same ▸ hi)

/-- A step of a strand that joins goes on at the join's edge. -/
theorem joining_shares (hfrom : R.StepFrom m s st m') (hp : st.pending = []) {g : Frame P}
    {rest : List (Frame P)} {ids : List StrandId} {next : P} (hfr : st.frames = g :: rest)
    (hm : st.mode = .joining ids [] next)
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) : R.AllShare m' := by
  have reach := hfrom.1
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid : st.id = s := ExitOthers.strand_id hs
  obtain ⟨n, e, hss, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, hs0, running⟩, unspent⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs0)
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have done := Hold.joining_done live hs running unspent hp hm hss
  obtain ⟨X, strands, xid, _, _, _, _, _, _, _, stack⟩ :=
    Strands.joining_strands live hs running unspent hp hm hfr hss
  obtain ⟨w, results, stored, _⟩ := joining_writes live hs running unspent hp hm hss
  have stored : (commit n e).store = dropped (ids.map fun i => (i, 0)) w.store := stored
  have strands : (commit n e).strands = Strands.setL m.strands X := strands
  have own := own_strand hfrom strands (xid.trans sid)
  obtain ⟨fn, j, b, node, point, body, atNode, ⟨k, nextAt, edge⟩, kind, childs⟩ := joins
  have edge : k ∈ node.succ ∨ node.back = some k := by simpa using edge
  have top : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have ids' : ∀ g ∈ st.frames, g.act.1 = s :=
    fun g hg => (ExitHistory.frame_ids reach live mem g hg).trans sid
  have apart : ∀ {t : StrandId} {o : Strand P}, m.strand? t = some o → o.frames ≠ [] → t ∉ ids :=
    fun ho frames => joined_frameless reach done ho frames
  have notMine : s ∉ ids := apart hs (by rw [hfr]; exact List.cons_ne_nil _ _)
  have lower : ∀ (u : Store) (t : StrandId) (holding : List ObjId), t ∉ ids → ∀ r, StrandLocal.Readable t holding r →
      (dropped (ids.map fun i => (i, 0)) u).root? r = u.root? r :=
    fun u _ _ no _ reads => dropped_reads u no reads
  let u : Store := dropped (ids.map fun i => (i, 0)) m.store
  have below := same_keeps reach live hfrom.2.1 shares hs (u := u)
    (fun r reads => lower m.store s st.holding notMine r reads) (dropped_frozen _ m.store)
  have ranges : rangesWellFormed u = true := dropped_ranges (ranges_at live hfrom.2.1 hs top)
  obtain ⟨fn', j', b', a, G, point', body', state, shared⟩ := below g top
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  obtain ⟨left, formed⟩ := out_of reach body atNode state
  have paths := WaitingKept.state_paths reach body state
  have stay : ∀ x ∈ rest, x ∈ st.frames := fun x hx => by rw [hfr]; exact List.mem_cons_of_mem _ hx
  have named : ∀ x ∈ rest, ∀ r, Named R u x r → ExitFacts.accessible x.act r := by
    rintro x hx r ⟨y, held, ts, root, targets, sel, reads⟩
    have before : m.store.root? (.binding x.act y) = some held :=
      (lower m.store s st.holding notMine (.binding x.act y) (ids' x (stay x hx))).symm.trans root
    exact (named_at reach live hs (stay x hx) ⟨y, held, ts, before, targets, sel, reads⟩).1
  rcases kind with ⟨last, noResult⟩ | ⟨name, i, y, last, rfl, hy, to⟩
  · -- a join of every strand writes nothing
    have untouched := joinResults_none ids results (fun i hi => by rw [Machine.emit_strands]; exact noResult i hi)
    rw [untouched, Machine.emit_store] at stored
    have only := single_of formed last rfl
    have same : (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1 = a := by rw [only]; rfl
    rw [same] at left
    have wf : rangesWellFormed (commit n e).store = true := by rw [stored]; exact ranges
    refine allShare_step hfrom strands (xid.trans sid) wf (fun t o ne ho frames r reads => ?_)
      (fun _ _ _ _ _ _ => .of_all fun x => by rw [stored]; exact dropped_frozen _ m.store x) ?_
    · rw [stored]
      exact lower m.store t o.holding (apart ho frames) r reads
    · refine moved_lands (G := G) hfrom hfr own stack rfl point body atNode left nextAt edge wf ?_ ?_ ?_
      · intro z hz valid _
        rw [stored]
        exact holder_of_frame shared hz valid
      · rw [stored]
        exact shared.2.2
      · intro x hx
        rw [stored]
        exact below x (stay x hx)
  · -- a join of one binding puts the strand's result there
    have only := single_of formed last rfl
    have found : (m.emit s ([i].map EvKind.join)).strand? i = some y := by
      unfold Machine.strand?
      rw [Machine.emit_strands]
      exact hy
    obtain ⟨v, result⟩ := joinResults_result results found to
    have ymem : y ∈ m.strands := List.mem_of_find?_eq_some hy
    obtain ⟨v, rfl⟩ : ∃ o, v = .owned o := by
      have plain := StackOrder.result_plain reach y ymem v result
      cases v with
      | owned o => exact ⟨o, rfl⟩
      | ref q => cases plain
      | range q es => cases plain
    have put := (joinResults_one results found to result (Strand.reached_nil shape.redirect _)).1
    rw [Machine.emit_store] at put
    obtain ⟨y', hy', child⟩ := childs i (List.mem_singleton_self i)
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    obtain ⟨fn', k', b', T, point', body', decl, _⟩ := child name to
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [body] at body'
    obtain rfl := Option.some.inj body'
    have fresh : g.act ∉ ([i].map fun i => ((i, 0) : ActId)) := by
      intro hi
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp hi
      have same : z = s := (congrArg Prod.fst eq).trans (ids' g top)
      exact notMine (same ▸ hz)
    rw [Place.binding, Store.put_root] at put
    have set : (commit n e).store = u.setRoot (.binding g.act name) (some (.owned v)) := by
      rw [stored, ← Option.some.inj put]
      exact dropped_set _ _ _ fresh
    have put' : u.put (Place.binding g.act name) (some (.owned v)) = some (commit n e).store := by
      rw [Place.binding, Store.put_root, set]
    have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
    unfold FrameSteps.Ready at ready
    simp only [hm, hfr] at ready
    have names : ReferenceNames.NamesAt R m.store { g with point := next } := ready.2.1.1.2.2
    have output : (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1.holders =
        (writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).holders := by rw [only]; rfl
    have kept : ∀ z ∈ (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1.holders, z.invalid = none →
        z ∈ a.holders := by
      intro z hz valid
      rw [output] at hz
      exact (RowEditAccess.write_survives _ _ _ z valid hz).1
    have outPaths : ∀ z ∈ (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1.holders, z.invalid = none →
        ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved :=
      fun z hz valid => paths z (kept z hz valid)
    obtain ⟨wf, lands⟩ := bound_lands (G := G) hfrom hfr own stack rfl point body atNode left nextAt edge decl
      output outPaths ranges (fun z hz valid _ => holder_of_frame shared (kept z hz valid) valid) shared.2.2
      (fun x hx => below x (stay x hx)) named (dropped_outside (StackOrder.passedOutsideAt reach g.act))
      (by
        rintro z r ⟨held, ts, root, targets, sel⟩
        have before : m.store.root? (.binding g.act z) = some held :=
          (lower m.store s st.holding notMine (.binding g.act z) (ids' g top)).symm.trans root
        exact names fn k b nextAt body z r ⟨held, ts, before, targets, sel⟩) put'
    refine allShare_step hfrom strands (xid.trans sid) wf (fun t o ne ho frames r reads => ?_)
      (fun _ _ _ _ _ _ => .of_all fun x => by
        rw [set, Store.root?_setRoot_other _ _ (by simp)]
        exact dropped_frozen _ m.store x) lands
    have other : r ≠ .binding g.act name := by
      intro eq
      subst eq
      have mine : g.act.1 = t := reads
      exact ne (mine.symm.trans (ids' g top))
    rw [set, Store.root?_setRoot_other _ _ other]
    exact lower m.store t o.holding (apart ho frames) r reads

/-! ## An atomic statement that waits or takes effect -/

/-- The declared type the stack gives an object that the binding of a running
frame's statement names. -/
theorem binder_type (reach : R.Reached m) (mem : st ∈ m.strands) (hfr : st.frames = f :: callers) {fn j : Nat}
    {b : Body Ty} (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) {x : String}
    (hx : x ∈ b.atomicBinders) {o : ObjId} (saved : m.store.root? (.binding f.act x) = some (.ref ⟨.state o, []⟩)) :
    ∃ t, b.decl? x = some (t, .ref) ∧ R.rootTy st.frames m.store (.state o) = some t := by
  have inv := StatementBindings.bindersTyped_reached reach
  have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have binder : ∀ {y : String}, y ∈ b.atomicBinders → BinderSet.Binder R m f b y :=
    fun hy => ⟨st, mem, hfm, fn, j, point, body, hy⟩
  have hnx : StatementBindings.BinderNames R m o (b.decl? x) := ⟨f, b, x, binder hx, saved, rfl⟩
  obtain ⟨t, decl, _⟩ := inv.created o _ hnx
  refine ⟨t, decl, ?_⟩
  simp only [Realized.rootTy, stackRootTy, hfr, List.findSome?_cons, point, body, Option.bind_some]
  cases hfind : b.atomicBinders.find?
      (fun y => m.store.root? (.binding f.act y) == some (.ref ⟨.state o, []⟩)) with
  | none =>
    have := List.find?_eq_none.mp hfind x hx
    simp [saved] at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hfind
    have hyv : m.store.root? (.binding f.act y) = some (.ref ⟨.state o, []⟩) := by
      simpa using List.find?_some hfind
    have e := inv.agree o _ _ ⟨f, b, y, binder hy, hyv, rfl⟩ hnx
    simp [e, decl]

/-- A guard that takes effect opens the statement at the block it goes on to,
whose binding names the object the strand then holds. -/
theorem effect_saved (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st) {g : Frame P}
    {rest : List (Frame P)} (hfr : st.frames = g :: rest) (reached : R.Reached m') (ended : m'.ended = none)
    {X : Strand P} (own : m'.strand? s = some X) {next : P} (stack : X.frames = { g with point := next } :: rest)
    {o : ObjId} (holding : X.holding = [o]) (stored : m'.store = m.store) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (nextAt : R.nodeOf next = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) (atomic : b.hasAtomic = true) {x : String} {p : RPlace Ty}
    {guard : List (RPlace Ty)} (only : node.evs = [.atomicBegin x p guard]) :
    m.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨before, _⟩ := atomicStackHolds C P Ty R m s st reach live hs
  rw [hfr] at before
  unfold ExitFacts.stackHolding at before
  obtain ⟨f0, j0, b0, p0, h0, before⟩ := before
  rw [point] at p0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p0)
  rw [body] at h0
  obtain rfl := Option.some.inj h0
  simp only [atomic, ↓reduceIte] at before
  obtain ⟨l, label⟩ : ∃ l, ExitFacts.labelAt b j = some l := by
    unfold ExitFacts.labelAt
    cases eq : (b.opensOnEntry[j]?).bind id with
    | none => simp only [eq] at before
    | some l => exact ⟨l, rfl⟩
  have closed := StateLanding.closed_of_formed reach.1.2.1 body
  obtain ⟨l', opened⟩ := StateLanding.closed_out closed atNode label
  have now := opened
  unfold Node.openAfter at now
  rw [only] at now
  obtain ⟨_, rfl⟩ := StateLanding.begin_open now
  have there := StateLanding.label_next closed (StateLanding.edges_of_formed reach.1.2.1 body) atomic atNode
    edge label opened
  obtain ⟨after, _⟩ := atomicStackHolds C P Ty R m' s X reached ended own
  rw [stack, holding] at after
  unfold ExitFacts.stackHolding at after
  obtain ⟨f0, j0, b0, p0, h0, after⟩ := after
  have p0 : R.nodeOf next = some (f0, j0) := p0
  rw [nextAt] at p0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p0)
  rw [body] at h0
  obtain rfl := Option.some.inj h0
  simp only [atomic, ↓reduceIte] at after
  unfold ExitFacts.labelAt at there
  simp only [there] at after
  obtain ⟨o', eq, saved, _⟩ := after
  obtain rfl := (List.cons.inj eq).1
  rw [stored] at saved
  exact saved

/-- A step of a strand whose atomic statement has begun and not taken
effect. -/
theorem atomic_shares (hfrom : R.StepFrom m s st m') (hp : st.pending = []) {g : Frame P}
    {rest : List (Frame P)} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hfr : st.frames = g :: rest) (hm : st.mode = .atomic o hd seen next)
    (waits : Strands.AtomicWait R.prog R.nodeOf g next) : R.AllShare m' := by
  intro ended
  suffices all : R.AllShare m' from all ended
  have reach := hfrom.1
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid : st.id = s := ExitOthers.strand_id hs
  have reached := hfrom.next_reached
  obtain ⟨n, e, hss, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, hs0, running⟩, unspent⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs0)
  have stored : (commit n e).store = m.store := StackOrder.atomic_store (u := n) live hs running unspent hp hm hss
  obtain ⟨X, strands, xid, _, _, _, _, _, kind⟩ :=
    Strands.atomic_strands live hs running unspent hp hm hfr
      ((reached_strands reach.1 reach.2.2.1).held_alone hs hm) hss
  have strands : (commit n e).strands = Strands.setL m.strands X := strands
  have own := own_strand hfrom strands (xid.trans sid)
  rcases kind with ⟨_, stack, _⟩ | ⟨holding, _, stack⟩
  · exact allShare_stayed hfrom hfr stored strands (xid.trans sid) (stack.trans hfr) rfl rfl
  · obtain ⟨fn, j, b, node, point, body, atNode, ⟨k, nextAt, edge⟩, x, p, guard, last⟩ := waits
    have edge : k ∈ node.succ ∨ node.back = some k := by simpa using edge
    have top : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
    have below := same_keeps reach live hfrom.2.1 shares hs (u := m.store) (fun _ _ => rfl) fun _ => rfl
    obtain ⟨fn', j', b', a, G, point', body', state, shared⟩ := below g top
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [body] at body'
    obtain rfl := Option.some.inj body'
    obtain ⟨left, formed⟩ := out_of reach body atNode state
    have only := single_of formed last rfl
    have binder : x ∈ b.atomicBinders := by
      unfold Body.atomicBinders
      exact List.mem_flatMap.mpr ⟨node, List.mem_of_getElem? atNode,
        List.mem_filterMap.mpr ⟨.atomicBegin x p guard, by rw [only]; simp, rfl⟩⟩
    have atomic := StateLanding.atomic_of_binder binder
    -- the statement is open at the next node, whose binding names the object it holds
    have saved : m.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩) :=
      effect_saved reach live hs hfr reached ended own stack holding stored point body atNode nextAt edge atomic only
    obtain ⟨t, decl, stateTy⟩ := binder_type reach mem hfr point body binder saved
    have wf : rangesWellFormed (commit n e).store = true := by
      rw [stored]
      exact ranges_at live hfrom.2.1 hs top
    refine allShare_step hfrom strands (xid.trans sid) wf (fun _ _ _ _ _ _ _ => by rw [stored])
      (fun _ _ _ _ _ _ => .of_all fun _ => by rw [stored]) ?_
    refine moved_lands (G := G) hfrom hfr own stack rfl point body atNode left nextAt edge wf ?_ ?_ ?_
    · intro z hz valid _
      rw [stored]
      have hz : z ∈ (evStep (ctxAt R.tc (R.pr fn) b j) a (.atomicBegin x p guard)).1.holders := by
        rw [only] at hz
        exact hz
      by_cases named : z.name = x
      · have targets := (begin_holder _ a x p guard).1 z hz named
        refine ⟨.inr ⟨⟨.ref ⟨.state o, []⟩, [⟨.state o, []⟩], .path ⟨.state x, []⟩⟩, ⟨⟨?_, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩⟩,
          fun held now => ?_⟩
        · rw [named]
          exact saved
        · rw [targets]
          simp
        · simp [locHolds, locSelects, concretize, rootSel, saved, Sel.matchesCapture, Held.base, Loc.boundedAt,
            boundedIn, shapedAlong, Loc.known]
        · simp [Held.qualified, named, decl, Held.sel?, RowEdit.selectionTyped, RowEdit.addressTy, stateTy, RowEdit.route]
        · simp [Loc.knownTyped, basesTyped, Loc.known]
        · simp [Loc.typedBelow, Loc.readsBelow]
        · rw [named, saved] at now
          cases now
          exact ⟨fun q hq => by simp [Held.selectors] at hq, fun into => by simp [Held.intoFrozen, Root.isFrozen] at into⟩
      · refine holder_of_frame shared ?_ valid
        simp only [evStep, AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hz
        rcases hz with ⟨hz, _⟩ | rfl
        · exact hz
        · exact (named rfl).elim
    · rw [stored]
      exact shared.2.2
    · intro y hy
      rw [stored]
      exact below y (by rw [hfr]; exact List.mem_cons_of_mem _ hy)

/-- Every other step. -/
theorem _root_.Kernel.otherStepsShare : OtherStepsShare := by
  intro C P Ty _ _ R m m' s st hfrom hp hrow runs
  have reach := hfrom.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hfrom.2.2.1
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  rcases shape.mode with hm | ⟨g, rest, ids, next, hfr, hm, joins⟩ | ⟨g, rest, o, hd, seen, next, hfr, hm, _, waits⟩ |
      ⟨g, rest, k, dest, writes, produced, _, hm⟩
  · exact (hrow ⟨hm, row_of_stepFrom hfrom hp hm⟩).elim
  · exact joining_shares hfrom hp hfr hm joins
  · exact atomic_shares hfrom hp hfr hm waits
  · exact (runs ⟨_, _, _, _, _, hm⟩).elim

end StepShares
end Kernel
