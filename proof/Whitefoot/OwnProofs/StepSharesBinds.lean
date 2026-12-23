import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.SharesBound
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.WaitingCreate

/-!
# The shared targets where a row's control writes after the row

A creation writes the new object's state and then its handle, a further handle
is written to its binding, and a start binds the arguments of the strand it
starts. Each writes only roots no frame of the running strand reads through a
reference, but for the handle's own binding (`SharesKept.bound_lands`), so what
the row left shared (`SharesKept.after_row`) carries to the machine after the
step (`across_row`).
-/

namespace Kernel
namespace StepShares

open RowShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P}

/-! ## Across the writes that follow a row -/

omit [Code C P] in
/-- A name a waiting frame reads after the row it read before. -/
theorem named_back {b : Body Ty} {node : Node Ty} {out : AState Ty} (live : m.ended = none) (shares : R.AllShare m)
    (hs : m.strand? s = some st) (hfr : st.frames = f :: callers) (after : After R m st f callers store b node out)
    {g : Frame P} (mem : g ∈ callers) {r : Root} (named : Named R store g r) : Named R m.store g r := by
  obtain ⟨x, held, ts, root, targets, sel, reads⟩ := named
  refine ⟨x, held, ts, ?_, targets, sel, reads⟩
  have mem' : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_of_mem _ mem
  have refs := after.refs g mem
  obtain ⟨fn, j, b, a, point, body, state, which⟩ := reads
  rcases which with ⟨z, hz, valid, rfl⟩ | ⟨i, y, t, param, rfl⟩
  · obtain ⟨fn', j', b', a', G, point', body', state', shared⟩ := (shares live s st hs g mem').1
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [body] at body'
    obtain rfl := Option.some.inj body'
    rw [state] at state'
    obtain rfl := Option.some.inj state'
    obtain ⟨w, hw⟩ := witness_of_shared shared.1 hz valid
    have now := refs.keep _ _ _ hw.1.1 hw.1.2.1
    rw [now] at root
    rw [← root]
    exact hw.1.1
  · exact refs.back _ held ts (Creation.argument_machine i) root targets

/-- What the holders of a node's output state stand for is resolved. -/
theorem output_paths (d : RowContext C P Ty)
    (eq : d.output = (passEvents (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs).1) :
    ∀ y ∈ d.output.holders, ∀ l ∈ y.targets, Joins.Resolved l ∧ l.suffixResolved := by
  have good := RowEdit.prefix_good (d := d.toRowRun) (List.prefix_refl d.node.evs)
  rw [(d.toRowRun.capturePositions _).2.2.1] at good
  rw [Joins.passEvents_fst] at eq
  have good : Joins.Good (fun _ => True) d.output := by
    rw [eq]
    exact good
  exact fun y hy l hl => ⟨(good.holders.paths y hy l hl).known, (good.holders.paths y hy l hl).suffix⟩

/-- What every frame of the running strand keeps where the store after the
step's other writes agrees with the row's at each root the first activation can
read. -/
theorem across_row (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (other : ∀ o hd n, ctl ≠ .atomicBegin o hd n) (ordinary : node.transfers = false) (quiet : node.evs.any Ev.isTailCall = false) {X : Strand P}
    (own : m'.strand? s = some X) (holding : X.holding = st.holding) {f' : Frame P}
    (stack : f' ∈ X.frames) (act : f'.act = f.act) (next : R.nodeOf f'.point = some (fn, k))
    (ended : m'.ended = none) {u : Store}
    (same : ∀ r, ExitFacts.accessible f.act r → ExitFacts.stateHeld st.holding r → u.root? r = store.root? r)
    (there : ∀ y held ts, store.root? (.binding f.act y) = some held → held.targets = some ts →
      m'.store.root? (.binding f.act y) = some held) :
    ∃ G, (∀ y ∈ out.holders, y.invalid = none → (∃ a, R.stateAt fn k = some a ∧
          ∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
        HolderShared R.tc (R.val m f) u (R.rootTy st.frames u) b f.act G y) ∧
      entryKeysApart u b f.act ∧ R.PreparedAt u st.frames f ∧ (∀ g ∈ callers, Keeps R (R.val m g) u st.frames g) ∧
      ∀ g ∈ callers, ∀ r, Named R u g r → ExitFacts.accessible g.act r := by
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have run := running_of hfrom hp hm hfr
  have after := after_row reach hfrom.2.2.2.2.2 run hfr hres at' ordinary (at'.unbegun other)
  let d : RowContext C P Ty := contextOf reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
  have ids : ∀ g ∈ st.frames, g.act.1 = s :=
    fun g hg => (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some hs) g hg).trans
      (ExitOthers.strand_id hs)
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have sub : ∀ g ∈ callers, g ∈ st.frames := fun g hg => by rw [hfr]; exact List.mem_cons_of_mem _ hg
  have below : ∀ g ∈ st.frames, g.act.2 ≤ f.act.2 := by
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some hs)
    rw [hfr] at order ⊢
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 g hg).2
  have reads : ∀ g ∈ st.frames, ∀ r, ExitFacts.accessible g.act r → ExitFacts.accessible f.act r := by
    intro g hg r acc
    cases r with
    | binding a x =>
      exact ⟨acc.1.trans ((ids g hg).trans (ids f top).symm), Nat.le_trans acc.2 (below g hg)⟩
    | constant _ | state _ => trivial
    | frozen _ | word _ => exact acc
  have bindings : ∀ g ∈ st.frames, ∀ n, u.root? (.binding g.act n) = store.root? (.binding g.act n) :=
    fun g hg _ => same _ (reads g hg _ ⟨rfl, Nat.le_refl _⟩) trivial
  have types : R.rootTy st.frames u = R.rootTy st.frames store :=
    rootTy_same bindings
  have back : ∀ g ∈ callers, ∀ r, Named R u g r → Named R m.store g r := by
    rintro g hg r ⟨x, held, ts, root, rest⟩
    rw [bindings g (sub g hg)] at root
    exact named_back live shares hs hfr after hg ⟨x, held, ts, root, rest⟩
  have reached : R.Reached m' :=
    ⟨reach.1, reach.2.1, Reaches.tail (s := StepSource.strand s) reach.2.2.1 hfrom.2.2.2.1, reach.2.2.2⟩
  obtain ⟨G, shared⟩ := after.frame (at'.no_begin other)
  refine ⟨G, ?_, apart_same (fun n => bindings f top _) shared.2.2, ?_, ?_, ?_⟩
  · intro y hy valid ⟨a', state, z, hz, zvalid, name⟩
    have states := (stateRootsHeld C P Ty R m' s X reached ended own f'
      stack).2 fn k b a' next at'.body state
    refine (holder_of_frame shared hy valid).kept (output_paths d at'.output y hy) after.ranges
      (.of_same (bindings f top)) ?_ fun r _ _ => congrFun types r
    rintro r ⟨held, ts, root, targets, sel⟩
    have now : m'.store.root? (.binding f'.act z.name) = some held := by
      rw [act, name]
      exact there _ _ _ root targets
    have inside := states.1 z hz zvalid held ts now targets
    rw [holding] at inside
    exact same r (of_points (StackOrder.targetsAfterRow reach run hres root targets) sel) (of_points inside sel)
  · have empty : Idle store f.act := .of_empty (d.noPreparedRefs_of_noTail quiet)
    exact (empty.kept (.of_same (bindings f top))).prepared
  · intro g hg
    refine Keeps.kept reach after.ranges (.of_same (bindings g (sub g hg))) (fun r named => ?_)
      (fun r _ _ => congrFun types r) (after.keeps g hg)
    obtain ⟨acc, held⟩ := named_at reach live hs (sub g hg) (named_back live shares hs hfr after hg named)
    exact same r (reads g (sub g hg) r acc) held
  · intro g hg r named
    exact (named_at reach live hs (sub g hg) (back g hg r named)).1

/-- A node whose last event is neither a self-tail call nor a scope exit has
no self-tail call. -/
theorem quiet_of {c : Ctx Ty} {a : AState Ty} {node : Node Ty} {e : Ev Ty}
    (formed : nodeFormed c a node.evs = true) (last : node.evs.getLast? = some e)
    (tail : e.isTailCall = false) (exit : e.isScopeExit = false) : node.evs.any Ev.isTailCall = false := by
  refine no_tail_of_ends tail exit ?_ last
  cases h : tailCallEnds node.evs with
  | true => rfl
  | false => simp [nodeFormed, h] at formed

/-! ## A row whose control writes one own binding -/

/-- A row that ends by writing a whole own-mode binding, after writes at roots
no strand reads. -/
theorem bound_row (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (other : ∀ o hd n, ctl ≠ .atomicBegin o hd n) {e : Ev Ty}
    (last : node.evs.getLast? = some e) (tail : e.isTailCall = false) (exit : e.isScopeExit = false)
    (transfer : ∀ callee n, e ≠ .transfer callee n) {x : String} (writes : x ∈ e.valueWrites)
    (output : ∀ before, ∃ before', (evStep (ctxAt R.tc (R.pr fn) b j) before e).1.holders =
      (writeEffect (ctxAt R.tc (R.pr fn) b j) before' (wholeOf x)).holders)
    {n : P} (next : R.nodeOf n = some (fn, k)) (edge : k ∈ node.succ ∨ node.back = some k) {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) (holding : X.holding = st.holding)
    (stack : X.frames = { f with point := n } :: callers) {u : Store}
    (same : ∀ t o, m.strand? t = some o → ∀ r, StrandLocal.Readable t o.holding r → u.root? r = store.root? r)
    (roots : ∀ z ∈ u.roots, z ∈ store.roots ∨ ∃ o v, z = (.state o, .owned v)) {v : Owned}
    (put : u.put (Place.binding f.act x) (some (.owned v)) = some m'.store) : R.AllShare m' := by
  intro ended
  suffices all : R.AllShare m' from all ended
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have run := running_of hfrom hp hm hfr
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have ordinary := ordinary_of reach at' fun callee i eq => by
    rw [last] at eq
    exact transfer callee i (Option.some.inj eq)
  have quiet := quiet_of at'.formed last tail exit
  have own := own_strand hfrom strands id
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have fid : f.act.1 = s :=
    (ExitHistory.frame_ids reach live mem f top).trans (ExitOthers.strand_id hs)
  let d : RowContext C P Ty := contextOf reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
  obtain ⟨T, decl⟩ : ∃ T, b.decl? x = some (T, .own) := by
    have isOwn : b.isOwn x = true := Guards.own_of_formed at'.formed e (Ev.mem_of_getLast? last) x writes
    unfold Body.isOwn at isOwn
    cases eq : b.decl? x with
    | none => simp [eq] at isOwn
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode
      · exact ⟨t, rfl⟩
      · simp [eq] at isOwn
  have names : ReferenceNames.Names store f.act b := by
    have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
    unfold FrameSteps.Ready at ready
    simp only [hm, hfr] at ready
    have now : ReferenceNames.NamesAt R m.store f := ready.1.2.2
    exact ReferenceNames.ordinary_names d.toRowRun (now fn j b at'.point at'.body)
  have mine : ∀ n, u.root? (.binding f.act n) = store.root? (.binding f.act n) := fun n => same s st hs _ fid
  have names' : ReferenceNames.Names u f.act b := by
    rintro y r ⟨held, ts, root, targets, sel⟩
    have root : u.root? (.binding f.act y) = some held := root
    rw [mine] at root
    exact names y r ⟨held, ts, root, targets, sel⟩
  have set : m'.store = u.setRoot (.binding f.act x) (some (.owned v)) := by
    rw [Place.binding, Store.put_root] at put
    exact (Option.some.inj put).symm
  have held := Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)
  have ranges : rangesWellFormed u = true := by
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases roots z hz with old | ⟨o, v, rfl⟩
    · exact List.all_eq_true.mp held.2 z old
    · rfl
  have outside : passedRefsOutside u f.act = true := by
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases roots z hz with old | ⟨o, v, rfl⟩
    · exact List.all_eq_true.mp held.1 z old
    · rfl
  obtain ⟨G, tops, apart, prepared, keeps, below⟩ := across_row (k := k) hfrom hp hm hfr hres at' other ordinary quiet own holding
    (f' := { f with point := n }) (by rw [stack]; exact List.mem_cons_self) rfl next ended
    (fun r acc held => same s st hs r (StrandLocal.readable_of_accessible fid r acc held)) (by
      intro y held ts root targets
      have other := own_free reach at'.body decl names y held ts root targets
      rw [set, Store.root?_setRoot_other u (some (.owned v)) (r := .binding f.act x) (r' := .binding f.act y)
        (fun eq => other eq.symm), mine]
      exact root)
  obtain ⟨before, holders⟩ := output (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
  have paths : ∀ y ∈ out.holders, y.invalid = none → ∀ l ∈ y.targets, Joins.Resolved l ∧ l.suffixResolved :=
    fun y hy _ => output_paths d at'.output y hy
  obtain ⟨wf, lands⟩ := bound_lands (G := G) hfrom hfr own stack rfl at'.point at'.body at'.atNode at'.left next edge
    decl (before := before) (by rw [at'.output, pass_last last]; exact holders) paths ranges tops apart prepared keeps
    below outside names' put
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_) lands
  have other : r ≠ .binding f.act x := by
    intro eq
    subst eq
    have mine : f.act.1 = t := reads
    exact ne (mine.symm.trans fid)
  rw [set, Store.root?_setRoot_other _ _ other, same t o ho r reads]
  exact (row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads

/-- A row that creates a shared object. -/
theorem _root_.Kernel.createStepShares : CreateStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs w v d n hfrom hp hm hfr hres
  have run := running_of hfrom hp hm hfr
  have id : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  have made := WaitingCreate.step_of hfrom run hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have strands := Strands.ctlCreate_strands step
  rw [Machine.afterRow_strands] at strands
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 run hres
  obtain ⟨⟨x, src, ty, last, place⟩, k, next, edge⟩ :=
    Creation.next_of_create (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  subst place
  refine bound_row hfrom hp hm hfr hres at' (fun _ _ _ eq => by cases eq) last rfl rfl (fun _ _ eq => by cases eq) List.mem_cons_self
    (fun before => ⟨(useLeaves (ctxAt R.tc (R.pr fn) b j) before src.leaves).1, rfl⟩) next edge strands
    id rfl rfl ?_ ?_ made.stored
  · intro t o ho r reads
    refine Store.root?_setRoot_other _ _ fun eq => ?_
    subst eq
    exact WaitingCreate.unheld hfrom.1 ho f.origin reads
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl (List.mem_filter.mp hz).1

/-- The binding and the node a further handle's row goes on at. -/
theorem next_of_share {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {o : ObjId} {d : Place} {n : P}
    (atNode : c.body.nodes[c.node]? = some node)
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.share o d n) = true) :
    (∃ x h, node.evs.getLast? = some (.handle x h) ∧ d = Place.binding act x) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  split at control
  · rename_i x h last
    obtain ⟨control, onward⟩ := Bool.and_eq_true_iff.mp control
    refine ⟨⟨x, h, last, eq_of_beq (Bool.and_eq_true_iff.mp control).1⟩, ?_⟩
    simp only [atNode, Option.map_some, Option.getD_some] at onward
    cases next : nodeOf n with
    | none => simp [next] at onward
    | some pair =>
      obtain ⟨g, k⟩ := pair
      simp only [next, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at onward
      exact ⟨k, by rw [onward.1], onward.2⟩
  · cases control

/-- A further handle's step writes the handle to its destination. -/
theorem share_store {env : Env} {m1 m2 : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {o : ObjId} {dest : Place} {n : P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m2 e) :
    m1.store.put (st.reached dest) (some (.owned (.handle o))) = some m2.store := by
  simp only [applyControl] at h
  split at h
  · rename_i mc shared
    cases h
    show m1.store.put (st.reached dest) (some (.owned (.handle o))) = some mc.store
    unfold share at shared
    split at shared
    · split at shared
      · simp only [lifecycleWrite] at shared
        split at shared
        · rename_i put
          cases shared
          simp only [Machine.emit_store] at put ⊢
          exact put
        · cases shared
      · cases shared
    · cases shared
  · cases h

/-- A row that gives a further handle. -/
theorem _root_.Kernel.shareStepShares : ShareStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs o d n hfrom hp hm hfr hres
  have run := running_of hfrom hp hm hfr
  have straight : st.redirect = [] :=
    (exitStackOrigins C P Ty R m s st hfrom.1 (live_of hfrom) hfrom.2.2.1).1
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have strands := Strands.ctlShare_strands step
  have stored := share_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  have stored : store.put (st.reached d) (some (.owned (.handle o))) = some (commit m1 e).store := stored
  rw [Strand.reached_nil straight] at stored
  have id : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 run hres
  obtain ⟨⟨x, h, last, place⟩, k, next, edge⟩ :=
    next_of_share (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  subst place
  exact bound_row hfrom hp hm hfr hres at' (fun _ _ _ eq => by cases eq) last rfl rfl (fun _ _ eq => by cases eq) List.mem_cons_self
    (fun before => ⟨before, rfl⟩) next edge strands id rfl rfl
    (fun _ _ _ _ _ => rfl) (fun z hz => .inl hz) stored

/-! ## A row that starts a strand -/

/-- The node a start's row goes on at. -/
theorem next_of_start {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {entry : P} {args : List (String × Held)}
    {dest : Option Place} {n : P} {walk : Option (Owned → List ObjId)}
    (atNode : c.body.nodes[c.node]? = some node)
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.start entry args dest n walk) = true) :
    (∃ callee actuals d, node.evs.getLast? = some (.start callee actuals d) ∧ nodeOf entry = some (callee, 0)) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  obtain ⟨callee, actuals, d, last, enter, _⟩ := Strands.controlMatches_start control
  refine ⟨⟨callee, actuals, d, last, enter⟩, ?_⟩
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  rw [last] at control
  have onward := (Bool.and_eq_true_iff.mp control).2
  simp only [atNode, Option.map_some, Option.getD_some] at onward
  cases next : nodeOf n with
  | none => simp [next] at onward
  | some pair =>
    obtain ⟨g, k⟩ := pair
    simp only [next, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at onward
    exact ⟨k, by rw [onward.1], onward.2⟩

/-- A running frame's function has the node it is at. -/
theorem entry_node (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) {fn j : Nat} {b : Body Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) : j < b.nodes.length := by
  obtain ⟨fn', j', at0, hz⟩ := realizes_at reach.1 run
  rw [point] at at0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at0)
  unfold stepRealizes stepRealizesAt at hz
  split at hz
  · cases hz
  · rename_i c a node hat
    obtain ⟨b', body', _, atNode, _⟩ := nodeAt?_some hat
    obtain rfl := Option.some.inj (body'.symm.trans body)
    exact (List.getElem?_eq_some_iff.mp atNode).1

/-- The strands of a machine that replaces one record and adds one. -/
theorem started_after {S X : Strand P} (strands : m'.strands = Strands.setL (m.strands ++ [S]) X) (id : X.id = s)
    {t : StrandId} {o : Strand P} (ho : m'.strand? t = some o) :
    (t = s ∧ o = X) ∨ (t ≠ s ∧ m.strand? t = some o) ∨ (t = S.id ∧ o = S) := by
  have eq : Strands.strandAt (Strands.setL (m.strands ++ [S]) X) t = some o := by
    rw [← strands]
    exact ho
  rw [Strands.strandAt_setL] at eq
  obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp eq
  have eq : (if (y.id == X.id) = true then X else y) = o := eq
  have idy : y.id = t := (Strands.strandAt_some hy).2
  by_cases same : t = s
  · refine .inl ⟨same, ?_⟩
    have yes : (y.id == X.id) = true := by rw [idy, id, same]; exact beq_self_eq_true _
    rw [ite_eq_left yes] at eq
    exact eq.symm
  · have no : ¬ (y.id == X.id) = true := by
      rw [idy, id]
      simpa using same
    rw [ite_eq_right no] at eq
    rw [← eq]
    have hy : (m.strands ++ [S]).find? (·.id == t) = some y := hy
    rw [List.find?_append] at hy
    cases old : m.strands.find? (·.id == t) with
    | some z =>
      rw [old, Option.some_or] at hy
      exact .inr (.inl ⟨same, old.trans hy⟩)
    | none =>
      rw [old, Option.none_or] at hy
      have eq : y = S := List.mem_singleton.mp (List.mem_of_find?_eq_some hy)
      exact .inr (.inr ⟨by rw [← eq, idy], eq⟩)

/-- The record a start's step adds. -/
theorem started {env : Env} {m1 m2 : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {entry n : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}
    {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m2 e) :
    ∃ S : Strand P, m2.strands = Strands.setL (m1.strands ++ [S])
        { st with frames := { f with point := n, children := f.children ++ [S.id] } :: callers } ∧
      S.id = f.origin ++ [(m1.counts f.origin).started] ∧
      S.frames = [{ point := entry, act := (S.id, 0), origin := S.id }] ∧ S.mode = .run ∧ S.pending = [] := by
  simp only [applyControl] at h
  cases h
  refine ⟨{ id := f.origin ++ [(m1.counts f.origin).started],
            frames := [{ point := entry, act := (f.origin ++ [(m1.counts f.origin).started], 0),
                         origin := f.origin ++ [(m1.counts f.origin).started] }],
            resultTo := dest, resultRelease := walk }, ?_, rfl, rfl, rfl, rfl⟩
  (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl

/-- A row that starts a strand. -/
theorem _root_.Kernel.startStepShares : StartStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs entry args dest n walk hfrom hp hm hfr hres ended
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have run := running_of hfrom hp hm hfr
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid := ExitOthers.strand_id hs
  have reached : R.Reached m' :=
    ⟨reach.1, reach.2.1, Reaches.tail (s := StepSource.strand s) reach.2.2.1 hfrom.2.2.2.1, reach.2.2.2⟩
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨S, strands, idS, framesS, modeS, pendingS⟩ := started step
  have stored := start_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_counts] at idS
  rw [Machine.afterRow_store, Machine.afterRow_counts, ← idS] at stored
  have stored : (commit m1 e).store = bindArgs store (S.id, 0) args := stored
  have strands : (commit m1 e).strands = Strands.setL (m.strands ++ [S])
      { st with steps := st.steps + 1,
                frames := { f with point := n, children := f.children ++ [S.id] } :: callers } := strands
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  obtain ⟨⟨callee, actuals, d, last, enter⟩, k, next, edge⟩ :=
    next_of_start (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  have ordinary := ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
  have quiet := quiet_of at'.formed last rfl rfl
  have after := after_row reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
    (at'.unbegun fun _ _ _ eq => by cases eq)
  let row : RowContext C P Ty := contextOf reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
  have plain : ∀ z ∈ args, z.2.targets = none := StackOrder.arguments row.toRowRun
  -- the started strand's identity is new
  have inv := FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)
  have fresh : ∀ y ∈ m.strands, y.id ≠ S.id := by
    intro y hy eq
    have r := inv.ids y hy
    rw [eq, idS] at r
    exact Nat.lt_irrefl _ (r f.origin (m.counts f.origin).started (List.prefix_refl _))
  have ne : s ≠ S.id := fun eq => fresh st mem (sid.trans eq)
  have fid : f.act.1 = s :=
    (ExitHistory.frame_ids reach live mem f (by rw [hfr]; exact List.mem_cons_self)).trans sid
  have same : ∀ t, t ≠ S.id → ∀ (holding : List ObjId) r, StrandLocal.Readable t holding r →
      (commit m1 e).store.root? r = store.root? r := by
    intro t other holding r reads
    rw [stored]
    refine bindArgs_other _ _ _ _ fun x eq => ?_
    subst eq
    have mine : S.id = t := reads
    exact other mine.symm
  have wf : rangesWellFormed (commit m1 e).store = true := by
    rw [stored]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases bindArgs_roots store _ args z hz with old | ⟨x, held, hx, rfl⟩
    · exact List.all_eq_true.mp after.ranges z old
    · have idle := plain _ hx
      cases held with
      | owned v => rfl
      | ref q => cases idle
      | range q es => cases idle
  have own : (commit m1 e).strand? s = some
      { st with steps := st.steps + 1,
                frames := { f with point := n, children := f.children ++ [S.id] } :: callers } := by
    have eq := Strands.strandAt_setL_self (xs := m.strands ++ [S])
      (st := { st with steps := st.steps + 1,
                       frames := { f with point := n, children := f.children ++ [S.id] } :: callers })
      (i := s) (Strands.strandAt_append_some hs) rfl
    rw [← strands] at eq
    exact eq
  obtain ⟨G, tops, apart, prepared, keeps, _⟩ := across_row (k := k) hfrom hp hm hfr hres at'
    (fun _ _ _ eq => by cases eq) ordinary quiet own rfl
    (f' := { f with point := n, children := f.children ++ [S.id] }) List.mem_cons_self rfl next ended
    (u := (commit m1 e).store)
    (fun r acc held => same s ne st.holding r (StrandLocal.readable_of_accessible fid r acc held)) (by
      intro y held ts root _
      exact (same s ne st.holding (.binding f.act y) fid).trans root)
  intro t o ho g gmem
  rcases started_after strands sid ho with ⟨_, eq⟩ | ⟨other, before⟩ | ⟨idT, eq⟩
  · rw [eq] at gmem ⊢
    exact moved_lands (G := G) hfrom hfr own rfl rfl at'.point at'.body at'.atNode at'.left next edge wf tops
      apart prepared keeps g gmem
  · have old : t ≠ S.id := fun eq => fresh o (List.mem_of_find?_eq_some before)
      ((ExitOthers.strand_id before).trans eq)
    refine others_keep reach hfrom.2.2.2.1 live hfrom.2.1 shares before ho rfl wf (fun r reads => ?_) g gmem
    rw [same t old o.holding r reads]
    exact (row_unread reach hfrom.2.1 run hfr hres other before).root r reads
  · -- the started strand's one frame is at its function's entry, with no reference parameter
    have typed := (callsTyped_at reach.1.2.2.2.1 at'.body (List.mem_of_getElem? at'.atNode)
      (Ev.mem_of_getLast? last)).1
    obtain ⟨cb, body, owned⟩ : ∃ cb, R.prog[callee]? = some cb ∧ cb.params.all (·.2.2 == .own) = true := by
      cases eq : R.prog[callee]? with
      | none => simp [evTyped, eq] at typed
      | some cb =>
        simp only [evTyped, eq, Bool.and_eq_true] at typed
        exact ⟨cb, rfl, typed.1.2⟩
    have refs : ∀ {x t}, (x, t, BindMode.ref) ∉ cb.params := by
      intro x t param
      have is : (BindMode.ref == BindMode.own) = true := List.all_eq_true.mp owned _ param
      exact absurd is (by decide)
    rw [idT, eq] at ho
    have start := entry_node reached ⟨reached.2.2.1, ended, ho, pendingS, modeS, [], framesS⟩ enter body
    rw [eq, framesS] at gmem
    rw [eq, framesS]
    obtain rfl := List.mem_singleton.mp gmem
    have apart : entryKeysApart (commit m1 e).store cb (S.id, 0) := by
      rintro q ⟨x, _, held, root, hq⟩
      exfalso
      obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hq
      have none : store.root? (.binding (S.id, 0) (entryName x.1)) = none := by
        rw [idS]
        exact StatementBindings.fresh_root reach hres
          (fun inside => Nat.lt_irrefl _ ((PlaceFrame.reached reach.2.2.1).2.2.child _ _ inside)) _
      rw [stored] at root
      rcases bindArgs_roots store _ args _ (ov_root?_mem root) with old | ⟨y, w, mem, eq⟩
      · unfold Store.root? at none
        have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
        simp at no
      · cases eq
        rw [plain _ mem] at targets
        cases targets
    refine ⟨?_, fun fn' j' b' point' body' => ?_⟩
    · obtain ⟨a', G', state, shared⟩ := entry_shares (v := R.val (commit m1 e)
          { point := entry, act := (S.id, 0), origin := S.id })
        (rt := R.rootTy [{ point := entry, act := (S.id, 0), origin := S.id }] (commit m1 e).store)
        (act := (S.id, 0)) reached body start wf
        (fun x t param => (refs param).elim) apart
      exact ⟨callee, 0, cb, a', G', enter, body, state, shared⟩
    · have point' : R.nodeOf entry = some (fn', j') := point'
      rw [enter] at point'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
      rw [body] at body'
      obtain rfl := Option.some.inj body'
      exact ⟨fun i x t param => (refs (List.mem_of_getElem? param)).elim,
        fun _ _ _ _ _ j u param => (refs (List.mem_of_getElem? param)).elim⟩

end StepShares
end Kernel
