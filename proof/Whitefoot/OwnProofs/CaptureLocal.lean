module

public import Whitefoot.OwnProofs.CaptureBound
public import Whitefoot.OwnProofs.CaptureHostNow
public import Whitefoot.OwnProofs.StepSharesClose
public import Whitefoot.OwnProofs.HostSteps

/-! # Edits to a running activation after its last row access -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept StepShares RowShares

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {n : Machine P} {rest : List (Frame P)} {p : P} {x : String}

/-- Keep root typing separately. Removing an owned handle and writing
an owned value have different proofs of that equality. -/
structure LocalEdit (d : RowDone C P Ty) (s : Store) : Prop where
  ranges : rangesWellFormed s = true
  types : d.R.rootTy d.st.frames s = d.R.rootTy d.st.frames d.store
  older : ∀ g ∈ d.st.frames, d.R.order.rank g.act < d.R.order.rank d.f.act →
    ∀ r, r.isFrozen = false → ExitFacts.accessible d.R.order g.act r → ExitFacts.stateHeld d.st.holding r →
      s.root? r = d.store.root? r
  top : ∀ entry G chosen,
    Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store) →
    Delivery d entry G chosen s (d.R.rootTy d.st.frames s)

theorem LocalEdit.lower {s : Store} (edit : LocalEdit d s) (stack : d.st.frames = d.f :: rest)
    (other : ∀ o hd k, d.ctl ≠ .atomicBegin o hd k)
    (g : Frame P) (hg : g ∈ rest) (fn j : Nat) (b : Body Ty) (a : AState Ty)
    (point : d.R.nodeOf g.point = some (fn, j)) (body : d.R.prog[fn]? = some b)
    (state : d.R.stateAt fn j = some a) (entry : Holder Ty → Loc Ty → Prop) (G : TargetMap)
    (paths : Paths entry d.R.tc (d.R.val d.m g) d.store (d.R.rootTy d.st.frames d.store) g.act G b a) :
    Paths entry d.R.tc (d.R.val d.m g) s (d.R.rootTy d.st.frames s) g.act G b a := by
  obtain ⟨_, _, _, _, _, _, atRow⟩ := at_of d.reached d.running d.ran
  have after := after_row d.reached d.history d.running stack d.ran atRow (atRow.unbegun other)
  have order := StackOrder.activationOrder d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
  rw [stack] at order
  have sub : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ hg
  have same := edit.older g sub ((List.pairwise_cons.mp order).1 g hg).2
  refine paths.kept (fun _ => rfl) (ranges_after d) (.of_same fun _ => same _ rfl ExitFacts.accessible.self trivial)
    ?_ (fun _ _ _ r _ _ => congrFun edit.types r)
  rintro h hm valid r nf ⟨held, ts, root, targets, sel⟩
  have named : Named d.R d.store g r :=
    ⟨h.name, held, ts, root, targets, sel, fn, j, b, a, point, body, state, h, hm, valid, rfl⟩
  obtain ⟨acc, heldState⟩ := named_at d.reached d.running.2.1 d.running.2.2.1 sub
    (named_back d.running.2.1 d.history.share d.running.2.2.1 stack after hg named)
  exact same _ nf acc heldState

private theorem after_binding {u : Store} {e : Ev Ty} {v : Owned} {s : Store}
    (last : d.node.evs.getLast? = some e) (writes : x ∈ e.valueWrites)
    (output : ∀ before, ∃ a, (evStep d.context before e).1.holders =
      (writeEffect d.context a (wholeOf x)).holders)
    (pre : LocalEdit d u)
    (mine : ∀ y, u.root? (.binding d.f.act y) = d.store.root? (.binding d.f.act y))
    (outside : passedRefsOutside u d.f.act = true)
    (put : u.put (Place.binding d.f.act x) (some (.owned v)) = some s) :
    LocalEdit d s := by
  obtain ⟨T, decl⟩ : ∃ T, d.b.decl? x = some (T, .own) := by
    have own : d.b.isOwn x = true :=
      Guards.own_of_formed d.binding_formed e (Ev.mem_of_getLast? last) x writes
    unfold Body.isOwn at own
    cases eq : d.b.decl? x with
    | none => simp [eq] at own
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode
      · exact ⟨t, rfl⟩
      · simp [eq] at own
  have set := put
  rw [Place.binding, Store.put_root] at set
  have written := (Option.some.inj set).symm
  refine ⟨?_, (bound_types d decl put).trans pre.types, ?_, ?_⟩
  · rw [written]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact List.all_eq_true.mp pre.ranges z (List.mem_filter.mp hz).1
  · intro g hg older r nf acc held
    rw [written, ← pre.older g hg older r nf acc held]
    refine Store.root?_setRoot_other _ _ ?_
    rintro rfl
    exact Nat.not_le_of_lt older acc.le
  · intro tr G chosen saved
    have names : ReferenceNames.Names d.store d.f.act d.b := by
      have ready := FrameSteps.ready (ReferenceNames.nameTracking d.R) d.reached d.running.2.1
        (List.mem_of_find?_eq_some d.running.2.2.1)
      obtain ⟨tail, stack⟩ := d.running.2.2.2.2.2
      unfold FrameSteps.Ready at ready
      simp only [d.running.2.2.2.2.1, stack] at ready
      have now : ReferenceNames.NamesAt d.R d.m.store d.f := ready.1.2.2
      exact ReferenceNames.ordinary_names d.toRowWhole (now d.fn d.j d.b d.point d.body)
    obtain ⟨a, eq⟩ := output (stateBeforeLast d.context d.input d.node.evs)
    have current : ReferenceNames.Names u d.f.act d.b := by
      rintro y r ⟨held, ts, root, targets, sel⟩
      rw [mine] at root
      exact names y r ⟨held, ts, root, targets, sel⟩
    refine (pre.top tr G chosen saved).bound (a := a) decl ?_ pre.ranges outside current put
    rw [d.output_after, ← Joins.passEvents_fst, pass_last last]
    exact eq

theorem close_edit {handle dest : Place} (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .close handle dest p) (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    LocalEdit d n.store := by
  obtain ⟨_, y, _, rfl, _, _, _, dead, _⟩ := RowControl.close_event d ctl
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  have straight := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  have still : ∀ q, ({ d.st with steps := d.st.steps + 1, frames := d.f :: rest } : Strand P).reached q = q :=
    fun q => Strand.reached_nil straight q
  rw [ctl] at control
  simp only [applyControl, still] at control
  split at control
  case h_2 => cases control
  rename_i mc ps closed
  cases control
  obtain ⟨o, store, get, put, grows, _⟩ := ConsumeKeeps.close_shape closed
  rw [Machine.afterRow_store] at get put
  have removed : d.store.put (Place.binding d.f.act y) none = some n.store := by
    rw [done]
    exact put.trans (congrArg some grows.store.symm)
  have release : ConsumeKeeps.Released (.binding d.f.act y) d.store n.store :=
    ConsumeKeeps.Released.of_put removed
  have plain : ConsumeKeeps.NoRef (.binding d.f.act y) d.store := by
    have root : d.store.root? (.binding d.f.act y) = some (.owned (.handle o)) := get
    intro v hv
    rw [root] at hv
    cases hv
    rfl
  have types : d.R.rootTy d.st.frames n.store = d.R.rootTy d.st.frames d.store :=
    StrandLocal.stackRootTy_congr release.sameOn d.st.frames fun g _ => release.bindRead plain g.act
  refine ⟨released_ranges release (ranges_after d), types, ?_, ?_⟩
  · intro g _ older r _ acc _
    refine release.root r ?_
    rintro rfl
    exact Nat.not_le_of_lt older acc.le
  · intro tr G chosen saved
    refine saved.kept (fun _ => rfl) (ranges_after d) (release.refs plain d.f.act) ?_
      (fun _ _ _ r _ _ => congrFun types r)
    rintro h hm valid r _ ⟨held, ts, root, targets, sel⟩
    refine release.root r ?_
    obtain ⟨one, base⟩ := ConsumeKeeps.heldAvoids_roots (RowControl.dead_away d dead h hm valid held root) targets
    exact of_points (Z := fun r => r ≠ .binding d.f.act y) ⟨one, base⟩ sel

theorem share_edit {o : ObjId} {dest : Place} (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .share o dest p) (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    LocalEdit d n.store := by
  have matched := HostSteps.matched_control d
  rw [ctl] at matched
  obtain ⟨⟨name, _, last, rfl⟩, _⟩ := next_of_share (c := d.context) d.atNode matched
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  rw [ctl] at control
  have stored := share_store control
  rw [Machine.afterRow_store] at stored
  have straight := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  have put : d.store.put (d.st.reached (Place.binding d.f.act name)) (some (.owned (.handle o))) =
      some n.store := by rw [done]; exact stored
  rw [Strand.reached_nil straight] at put
  exact after_binding last List.mem_cons_self (fun before => ⟨before, rfl⟩)
    ⟨ranges_after d, rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ saved => saved⟩ (fun _ => rfl)
    (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1 put

theorem input_edit {dest : Place} (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .input dest p) (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    LocalEdit d n.store := by
  obtain ⟨_, _, actual⟩ := stepBy_next step
  obtain ⟨st, found, live⟩ := (stepStrand_next_shape actual).2.1
  obtain rfl := Option.some.inj (d.running.2.2.1.symm.trans found)
  have matched := HostSteps.matched_control d
  have fit := HostCalls.values_fit d.reached.1 d.running live d.ran d.point d.body d.atNode
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  rw [ctl] at matched fit control
  obtain ⟨name, _, last, rfl, _⟩ := controlMatches_input matched
  simp only [controlValuesFit, last] at fit
  obtain ⟨v, value, _⟩ := HostCalls.ownedFits_owned fit
  have straight := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  have still : ({ d.st with steps := d.st.steps + 1, frames := d.f :: rest } : Strand P).reached
      (Place.binding d.f.act name) = Place.binding d.f.act name := Strand.reached_nil straight _
  simp only [applyControl, still, Machine.afterRow_counts, value] at control
  split at control
  case h_2 => cases control
  rename_i mc ok
  have stored := StoreSame.lifecycleWrite_put ok
  rw [Machine.afterRow_store] at stored
  cases control
  have put : d.store.put (Place.binding d.f.act name) (some (.owned v)) = some n.store := by
    rw [done]
    exact stored
  exact after_binding last List.mem_cons_self (fun before => ⟨before, rfl⟩)
    ⟨ranges_after d, rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ saved => saved⟩ (fun _ => rfl)
    (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1 put

/-- The fresh state write precedes the handle write. Use the row's
output holders to exclude the state, including empty range bases. -/
theorem create_edit {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .create kind walk value dest p)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) : LocalEdit d n.store := by
  have matched := HostSteps.matched_control d
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  rw [ctl] at matched control
  obtain ⟨⟨name, src, _, last, rfl⟩, _⟩ := Creation.next_of_create (c := d.context) d.atNode matched
  have states : ExitFacts.frameStatesHeld d.store d.st.holding d.f.act d.b d.output := by
    refine output_states_held d.toRowWhole stack ?_ ?_
    · intro y q gs mem
      have only := StateLanding.alone d.toRowWhole mem rfl
      rw [only] at last
      simp at last
    · intro y mem
      have only := StateLanding.alone d.toRowWhole mem rfl
      rw [only] at last
      simp at last
  let o := (d.f.origin, (d.m.counts d.f.origin).creations)
  let t := d.store.setRoot (kind.root o) (some (.owned value))
  have fresh : o ∉ d.st.holding := Hold.unheld d.reached d.running.2.2.1 d.f.origin
  have same : StrandLocal.SameOn (StrandLocal.Readable d.R.order.home d.st.id d.st.holding) d.store t :=
    WaitingCreate.state_same fresh d.st.id
  have ids := ExitHistory.frame_ids d.reached d.running.2.1 (List.mem_of_find?_eq_some d.running.2.2.1)
  have bindings : ∀ g ∈ d.st.frames, ∀ x, t.root? (.binding g.act x) = d.store.root? (.binding g.act x) :=
    fun g hg _ => same.root _ (ids g hg)
  have types : d.R.rootTy d.st.frames t = d.R.rootTy d.st.frames d.store := rootTy_same bindings
  have mine := bindings d.f (by rw [stack]; exact List.mem_cons_self)
  have held := Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)
  have pre : LocalEdit d t := by
    refine ⟨?_, types, ?_, ?_⟩
    · refine List.all_eq_true.mpr fun z hz => ?_
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact List.all_eq_true.mp held.2 _ (List.mem_filter.mp hz).1
    · intro g hg _ r nf acc hs
      exact same.root r (StrandLocal.readable_of_accessible (ids g hg) r nf acc hs)
    · intro tr G chosen saved
      refine saved.kept (fun _ => rfl) held.2 (.of_same mine) ?_ (fun _ _ _ r _ _ => congrFun types r)
      rintro h hm valid r nf ⟨v, ts, root, targets, sel⟩
      have acc := StackOrder.targetsAfterRow d.reached d.running d.ran root targets
      have hs := states.1 h hm valid v ts root targets
      exact same.root r (StrandLocal.readable_of_accessible (ids d.f (by rw [stack]; exact List.mem_cons_self))
        r nf (of_points acc sel) (of_points hs sel))
  have outside : passedRefsOutside t d.f.act = true := by
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · cases kind <;> rfl
    · exact List.all_eq_true.mp held.1 _ (List.mem_filter.mp hz).1
  have straight := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  have still : ∀ q, ({ d.st with steps := d.st.steps + 1, frames := d.f :: rest } : Strand P).reached q = q :=
    fun q => Strand.reached_nil straight q
  simp only [applyControl, still, Machine.afterRow_counts] at control
  split at control
  · rename_i mc ok
    have stored := create_ok_store ok
    rw [Machine.afterRow_store] at stored
    cases control
    have put : t.put (Place.binding d.f.act name) (some (.owned (.handle o))) = some n.store := by
      rw [done]
      exact stored
    exact after_binding last List.mem_cons_self
      (fun before => ⟨(useLeaves d.context before src.leaves).1, rfl⟩) pre mine outside put
  · cases control

open CapturePrefix

theorem LocalEdit.frames [PointReading P] {y : Strand P}
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some y)
    (frames : y.frames = { d.f with point := p } :: rest)
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p) (leaves : GoesOn d.ctl p)
    (edit : LocalEdit d n.store)
    (other : ∀ o hd k, d.ctl ≠ .atomicBegin o hd k)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ future d.f.act →
      CaptureFresh.freshAt d.b k i = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = []) :
    ∀ g ∈ y.frames, ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
      (old g.act) (origins g.act) (future g.act) v origin := by
  exact edited_frames (children := d.f.children) accounts values free before after step stack found
    frames goes leaves edit.top (edit.lower stack other) edit.ranges shape fresh same silent

end Kernel.CaptureArrival
