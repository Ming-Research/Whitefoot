import Whitefoot.OwnProofs.UpdateReturn

/-!
# Part L4, block F, part 3 (#930): a call keeps the frame invariant

A call saves the caller at its resume edge, where the result is still
pending. The proof tracks the call site through the intervening steps,
including transfers. The caller's resume edge and a loop head at the callee's
entry both use the settled pass of block E. `CallEntry.lean`,
`CallHistory.lean`, `CallWaits.lean` and `CallReturn.lean` prove the parts;
this file joins them for every program. A return is `ReturnStep.lean`'s.
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

/-! ## The result binding a call keeps ready -/

/-- The analysis's state after a node of a reached run's function keeps
every location of a reference variable resolved, and none is the state an
atomic statement opened under the name of an own-mode binding. -/
private theorem Realized.ReachedOver.goodOut {now : Prop} {fn j : Nat} {b : Body Ty} {node : Node Ty} {o : AState Ty}
    {name : String} {t : Ty}
    {K : Machine P → Prop} (h : R.ReachedOver now K m) (hb : R.prog[fn]? = some b) (decl : b.decl? name = some (t, .own))
    (hn : b.nodes[j]? = some node) (ho : R.outAt fn j = some o) :
    Joins.Good (· ≠ SRoot.state name) o := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨_, pass⟩ := Joins.final_pass_for (allow := (· ≠ SRoot.state name)) real.1 real.2.1 hb
    (fun _ e => by cases e) (Creation.formation_roots_own real.2.2.2.1 hb decl)
  have out := Realized.outAt_of (R := R) hb (pass.atNode hj).after
  rw [ho] at out
  rw [Option.some.inj out]
  exact (pass.goodAt hj).2

/-- Every destination of an ordinary call is a declared binding of the call,
of the type of the callee's result at its place [FN-1, FN-3]. Discarded results
have no destination. -/
private theorem Realized.StepFrom.callResultTyped {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {names : List String} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (he : node.evs.getLast? = some (.call fa actuals writes names false))
    (hcb : R.prog[fa]? = some cb)
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    ∀ (i : Nat) d, dests[i]? = some d → ∃ y t, y ∈ names ∧ d = Place.binding f.act y ∧
      b.decl? y = some (t, .own) ∧ cb.results[i]? = some t := by
  intro i d hd
  have shape : dests = names.map (Place.binding f.act) := pendingDest_of_call ctrl he
  rw [shape, List.getElem?_map] at hd
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨t, result, decl⟩ := evTyped_dest_at (typed_last_event h.1.1.2.2.2.1 hb hn he) hcb hy
  exact ⟨y, t, List.mem_of_getElem? hy, rfl, decl, result⟩

/-- The destinations of a call are its distinct bindings. -/
private theorem Realized.StepFrom.callResultDistinct {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {names : List String} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (he : node.evs.getLast? = some (.call fa actuals writes names false))
    (hcb : R.prog[fa]? = some cb)
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    dests.Pairwise fun p q => p.root ≠ q.root := by
  have shape : dests = names.map (Place.binding f.act) := pendingDest_of_call ctrl he
  rw [shape]
  by_cases none_ : names = []
  · rw [none_]
    exact .nil
  · have typed := evTyped_dests (typed_last_event h.1.1.2.2.2.1 hb hn he) hcb none_
    exact List.pairwise_map.mpr ((resultsTyped_nodup typed).imp fun ne eq => ne (Root.binding.inj eq).2)

/-- A place outside every frozen value covers nothing a reference into one
selects. -/
private theorem frozen_clear {x : Held} {dest : Place} (nf : dest.root.isFrozen = false)
    (into : x.intoFrozen = true) : x.selectsInside dest = false := by
  have away : ∀ q : Place, q.root.isFrozen = true → dest.covers q = false := by
    intro q inside
    refine Bool.eq_false_iff.mpr fun cover => ?_
    rw [(ov_covers_iff.mp cover).1, nf] at inside
    cases inside
  cases x with
  | owned => rfl
  | ref q _ =>
    have no := away q into
    simp [Held.selectsInside, no]
  | range b _ _ => exact away b into

/-- The last boundary is the store returned by the row, including
the records of the final access. Its surviving holders therefore have
the physical types of their declarations in that store, or select in a frozen
value. -/
theorem RowDone.qualifiedAfter (d : RowDone C P Ty) :
    ∀ y ∈ d.output.holders, y.invalid = none →
      ∀ v, d.store.root? (.binding d.f.act y.name) = some v → v.intoFrozen = true ∨
        v.qualified d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b y = true := by
  obtain ⟨G, shared⟩ := d.shares
  have witnesses := RowShares.rowBoundaryWitnesses C P Ty d G shared
  have cut := d.finalBoundary
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have atJ := pass.atNode (List.getElem?_eq_some_iff.mp d.atNode).1
  have eq := Option.some.inj (Option.some.inj
    (atJ.before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have out := Option.some.inj (d.out.symm.trans (Realized.outAt_of (R := d.R) d.body atJ.after))
  have final : d.output = (d.captures d.node.evs).input := by
    rw [out, (d.toRowRun.capturePositions d.node.evs).2.2.1]
    simp only [Joins.output, eq, d.atNode, Option.getD_some, Joins.passEvents_fst, RowRun.context]
  intro y hy hv v hv'
  rw [final] at hy
  rcases witnesses _ _ _ cut y hy hv with ⟨w, root, into, _⟩ | ⟨w, hw⟩
  · rw [Option.some.inj (hv'.symm.trans root)]
    exact .inl into
  have same := Option.some.inj (hv'.symm.trans hw.1.1)
  rw [same]
  exact .inr hw.1.2.2.2.2.1

private theorem clearOfComparison {x : Held} {left right : Sel} {dest : Place}
    (mem : dest ∈ left.places) (nf : dest.root.isFrozen = false) (held : x.sel? = some right)
    (no : RowComparison.NoProper left right) : x.selectsInside dest = false := by
  cases x with
  | owned => rfl
  | range b es =>
    change some (Sel.elems b es) = some right at held
    cases held
    exact ov_unfrozen nf (no.2 dest mem b rfl)
  | ref q =>
    change some (Sel.one q) = some right at held
    cases held
    cases cover : dest.covers q with
    | false => simp [Held.selectsInside, cover]
    | true =>
      have test := ov_unfrozen nf (no.1 dest mem q (by simp [Sel.places]))
      obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
      have len : q.path.length ≤ dest.path.length := by
        apply Nat.le_of_not_lt
        intro lt
        simp [machineRel, root, lt, List.isPrefixOf_iff_prefix.mpr pre] at test
      obtain ⟨tail, path⟩ := pre
      rw [← path, List.length_append] at len
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      have eq : q = dest := by
        cases q
        cases dest
        simp only [empty, List.append_nil] at path
        simp only [Place.mk.injEq]
        exact ⟨root, path.symm⟩
      simp [Held.selectsInside, eq]

/-- A holder surviving an update still holds the selection used for
its comparison before the event. The accesses between these two
stores read or clear places and cannot install a different reference. -/
theorem RowDone.updateClear (d : RowDone C P Ty)
    {p : RPlace Ty} {fa : Nat} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : Place} {old : Owned} {t : Ty}
    (last : d.node.evs.getLast? = some (.update p fa actuals writes))
    (out : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals writes)).1)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals writes)).2 = [])
    (ty : d.b.placeTy d.R.tc p = some t)
    (addr : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some t)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∀ z ∈ d.output.holders, z.invalid = none → ∀ x, d.store.root? (.binding d.f.act z.name) = some x →
      x.selectsInside dest = false := by
  intro z hz hv x found
  cases prim : d.R.tc.primitive t with
  | true =>
    exact (d.qualifiedAfter z hz hv x found).elim (frozen_clear (Realized.unfrozen_of_address addr))
      (RowEditAccess.primitive_clear addr prim)
  | false =>
    rw [out] at hz
    obtain ⟨live, passed⟩ := survivesUpdate ok hz hv
    obtain ⟨G, s, prior, _, cut, good, shared, facts, roots⟩ := d.sharedBeforeLast last
    obtain ⟨l, hl, left, mem, chosen⟩ := CallAccess.selectedTarget (d := d.toRowContext)
      (split_last last) cut good shared (updateReady ok) pending (Realized.unfrozen_of_address addr) selected matched
    have nf := Realized.unfrozen_of_address addr
    obtain ⟨right, held, located⟩ := RowComparison.holder good shared live hv
    have test : RowComparison.NoProper (.one dest) right := by
      cases side : right.inFrozen with
      | true =>
        have ranges := (Bool.and_eq_true_iff.mp facts.held).2
        exact RowComparison.noProper (RowComparison.beside_frozen nf (RowComparison.stored_sibs ranges held) side)
      | false =>
        obtain ⟨r, hr, other⟩ := located side
        have whole := RowComparison.noProper_at facts (d.grounded · ·) roots chosen other ((passed (by
          change ((d.b.placeTy d.R.tc p).map d.R.tc.primitive).getD false = false
          simp [ty, prim]) l hl).1 r hr)
        exact ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact whole.1 dest mem,
          fun w hw => by rw [List.mem_singleton.mp hw]; exact whole.2 dest mem⟩
    have callee : (Ev.update p fa actuals writes).callee = some (fa, writes) := rfl
    cases sel : x.sel? with
    | none => cases x <;> simp [Held.sel?, Held.selectsInside] at sel ⊢
    | some y =>
      have after : (d.store.root? (.binding d.f.act z.name)).bind Held.sel? = some y := by
        rw [found]; exact sel
      have before := RowDone.holderBefore (d := d) last callee cut after
      exact clearOfComparison (left := .one dest) (List.mem_singleton_self dest) nf (sel.trans (before.symm.trans held)) test

/-- No reference the caller holds valid after the calling node selects
strictly inside a result binding. For a primitive the physical route
rules this out. For any other result the call's write of the whole
binding invalidates proper descendants. -/
private theorem Realized.StepFrom.callResultClear {fn j k fa : Nat} {b : Body Ty}
    {node : Node Ty} {o u : AState Ty} {names : List String} {name : String} {t : Ty} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fa actuals writes names false)) (mem : name ∈ names)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (ho : R.outAt fn j = some o)
    (decl : b.decl? name = some (t, .own)) (point : R.nodeOf f.point = some (fn, j))
    (qualified : R.tc.primitive t = true → ∀ y ∈ o.holders, y.invalid = none →
      ∀ v, store.root? (.binding f.act y.name) = some v → v.intoFrozen = true ∨
        v.qualified R.tc store (R.rootTy st.frames store) b y = true)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true) :
    ∀ y ∈ o.holders, y.invalid = none → ∀ x, store.root? (.binding f.act y.name) = some x →
      x.selectsInside (Place.binding f.act name) = false := by
  intro y0 hy0 vy x hx0
  obtain ⟨recv, _, o', ho', _, whole⟩ :=
    h.1.receiver (g := { f with point := resume }) (fs := fs) (rs := store) hk hb hn hed he mem decl hu
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  cases np : R.tc.primitive t
  case true =>
    have root : R.rootTy st.frames store (.binding f.act name) = some t := by
      simp [Realized.rootTy, stackRootTy, hs, point, hb, decl]
    refine (qualified np y0 hy0 vy x hx0).elim (frozen_clear rfl) (RowEditAccess.primitive_clear ?_ np)
    simp [RowEdit.addressTy, Place.binding, root, RowEdit.route]
  obtain ⟨x', ts, hx', ht, locs, _, _, _⟩ := holder_of_frameAgrees hag hy0 vy
  obtain rfl := Option.some.inj (hx0.symm.trans hx')
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp locs
  obtain ⟨resolved, off⟩ := (h.1.goodOut hb decl hn ho).holders.paths y0 hy0 l hl
  have whole' : l.known.root = .binding name → ts = [Place.binding f.act name] ∧ x.base = none := by
    intro root
    have eq := whole np y0 hy0 vy l hl resolved root
    rw [eq] at sel
    exact Creation.selected_whole sel
  obtain ⟨o0, track⟩ : ∃ o, Creation.Tracked o store (m.afterRow st.id store evs).trace := by
    refine Creation.tracked_unused fun r x ts held targets => ?_
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter h.1 (h.running hp hm hs) hr _ _ _ held targets
    rw [h.strandId]
    exact ⟨i, last⟩
  have outside : passedRefsOutside store f.act = true := by
    have hw := hag
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hw
    exact hw.1.2.2.1
  have inst : Creation.Installed o0 f.act name store
      (store.setRoot (.binding f.act name) (some (.owned .unit))) (m.afterRow st.id store evs).trace .unit :=
    ⟨rfl, track, outside, recv.user⟩
  have off' : l.known.root ≠ .state name := by
    rw [Joins.known_root]
    exact off
  obtain ⟨_, prot⟩ := inst.location resolved off' whole' sel
  cases x with
  | owned => cases ht
  | ref q =>
    have eq : [q] = ts := Option.some.inj ht
    subst eq
    rcases prot with ⟨ap, _⟩ | ⟨eq, _⟩
    · have ne := (ap q List.mem_cons_self).2
      simp [Held.selectsInside, Place.covers, Place.binding, ne]
    · obtain rfl := (List.cons.inj eq).1
      simp [Held.selectsInside]
  | range q es =>
    have eq : es = ts := Option.some.inj ht
    subst eq
    rcases prot with ⟨_, ap⟩ | ⟨_, hb'⟩
    · have ne := (ap q rfl).2
      simp [Held.selectsInside, Place.covers, Place.binding, ne]
    · simp [Held.base] at hb'

/-- The new waiting link for an ordinary call. At the resume node the
binding still has its declared type, even before its first value arrives.
Both obligations quantify over the destinations saved by this call. -/
private theorem Realized.StepFrom.pendingCall {fn j k fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a o u : AState Ty} {name : List String} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (tr : Joins.Transfer k (o.atHeader k (reboundAt b k)) u)
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true)
    (clear : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      ∀ d ∈ dests, v.selectsInside d = false) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs dests
      { point := entry, act, dests, origin := f.origin } := by
  intro row act
  have site := h.callResultTyped hb hn he hcb ctrl
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_, h.callResultDistinct hb hn he hcb ctrl⟩
  · intro z hz valid x hx
    refine List.all_eq_true.mpr fun d hd => ?_
    obtain ⟨g', hg', name', hv, _⟩ := tr.refs z hz valid
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Holder.atHeader_name] at name'
    rw [Holder.atHeader_invalid] at hv
    have lt : f.act.2 < act.2 := (h.rowBound hp hm hs hr).2 f (by rw [hs]; exact List.mem_cons_self)
    have lookup : store.root? (.binding f.act g.name) = some x := by
      rw [name', ← hx, (h.callControl hp hm hs hr).2.1]
      exact ((BelowView.bind store act args).root (.binding f.act z.name) lt).symm
    simp only [clear g hg hv x lookup d hd, Bool.not_false]
  · intro i d hd
    obtain ⟨y, t, _, rfl, decl, result⟩ := site i d hd
    refine ⟨fa, 0, cb, t, hen, hcb, result, ?_⟩
    simp [pendingPosition, slotFilled, lastPart, typedAt, typeUnder, Place.binding, Realized.rootTy,
      stackRootTy, hk, hb, decl, ov_covers_refl, Root.isFrozen]

/-- The saved position is checked in the calling store. Binding
arguments changes only the fresh activation, and a resume point
has the same declarations as the calling point. -/
private theorem Realized.StepFrom.pendingUpdate {fn j k fa : Nat} {b cb : Body Ty}
    {o u : AState Ty} {entry resume : P} {args : List (String × Held)} {dest : Place} {t : Ty}
    (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args [dest] resume))
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (tr : Joins.Transfer k (o.atHeader k (reboundAt b k)) u)
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (result : cb.results = [t])
    (clear : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      v.selectsInside dest = false)
    (position : pendingPosition R.tc store (R.rootTy st.frames store) t dest = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs [dest]
      { point := entry, act, dests := [dest], origin := f.origin } := by
  intro row act
  have view : BelowView act.2 store m'.store := by
    rw [(h.callControl hp hm hs hr).2.1]
    exact BelowView.bind store act args
  have older := (h.rowBound hp hm hs hr).2
  rw [hs] at older position
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_, List.pairwise_singleton _ _⟩
  · intro z hz valid x hx
    obtain ⟨g', hg', name, hv, _⟩ := tr.refs z hz valid
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Holder.atHeader_name] at name
    rw [Holder.atHeader_invalid] at hv
    have lookup : store.root? (.binding f.act g.name) = some x := by
      rw [name, ← hx]
      exact (view.root (.binding f.act z.name) (older f List.mem_cons_self)).symm
    simp [clear g hg hv x lookup]
  · intro i d hd
    have hd : [dest][i]? = some d := hd
    obtain ⟨first, eq⟩ : i = 0 ∧ d = dest := by
      cases i with
      | zero => exact ⟨rfl, (Option.some.inj hd).symm⟩
      | succ => simp at hd
    subst i
    subst d
    refine ⟨fa, 0, cb, t, hen, hcb, by rw [result]; rfl, ?_⟩
    change pendingPosition R.tc m'.store
      (stackRootTy R.prog R.nodeOf ({ f with point := resume } :: fs) m'.store) t dest = true
    rw [stackRootTy_point (prog := R.prog) point hk]
    exact (view.pendingPosition_frames (R := R) (List.cons_ne_nil _ _) older dest t).trans position

omit [Code C P] [DecidableEq Ty] in
/-- An event that pushes a frame is an ordinary call or an update. -/
private theorem callee_cases {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (h : e.callee = some (fa, ws)) :
    (∃ actuals name, e = .call fa actuals ws name false) ∨ ∃ p actuals, e = .update p fa actuals ws := by
  cases e with
  | call i actuals writes name tail =>
    cases tail with
    | true => cases h
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inl ⟨actuals, name, rfl⟩
  | update p i actuals writes =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨p, actuals, rfl⟩
  | _ => cases h

/-- What the holders an ordinary call passes give at the boundary before its
event: its destination is a binding of the caller, so no place outside the
activation waits for the result. -/
private theorem RowDone.callPassed (d : RowDone C P Ty) (selected : RowBoundarySelected) {fa : Nat}
    {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {name : List String} {G : TargetMap}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {before : Store} {prior : List RowEvent}
    (he : d.node.evs.getLast? = some (.call fa actuals ws name false))
    (ctl : d.ctl = .call entry args dests resume)
    (pend : d.ctl.pendingDest = name.map (Place.binding d.f.act))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (same : ∀ r, (∀ y, r ≠ .binding d.f.act y) → d.store.root? r = before.root? r) :
    PassedReady d.toRowContext (.call fa actuals ws name false) before G := by
  have inside : ∀ t ∈ d.ctl.pendingDest, outsideAct d.f.act t = false := by
    intro t ht
    rw [pend] at ht
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht
    simp [outsideAct, Place.binding]
  exact d.passedReady selected cut facts ctl
    (fun E hole out => d.entryTarget inside hole out (RowDone.callTypesKept (d := d) he rfl cut)
      (same E.root (outside_root out)))
    (fun H hH out => by rw [inside H hH] at out; cases out)

private theorem RowDone.callOutput (d : RowDone C P Ty) {e : Ev Ty} (last : d.node.evs.getLast? = some e) :
    d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1 := by
  rw [d.output_after, Creation.last_event last, List.foldl_append]
  unfold stateBeforeLast
  rw [List.dropLast_concat]
  rfl

private theorem RowDone.ordinaryValues (ctx : RowDone C P Ty)
    (row : RowEventsAgreeShared) (selected : RowBoundarySelected)
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {name : List String}
    {fa : Nat} {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {cb : Body Ty} {fresh : ActId}
    (ctl : ctx.ctl = .call entry args dests resume)
    (he : ctx.node.evs.getLast? = some (.call fa actuals ws name false))
    (hcb : ctx.R.prog[fa]? = some cb) (bind : EntryBindings cb ctx.store fresh args)
    (call : CheckedCall ctx.context (ctx.R.val ctx.m ctx.f) ctx.m.store ctx.store ctx.f.act
      (stateBeforeLast ctx.context ctx.input ctx.node.evs) cb args actuals 0) :
    ArgumentValues ctx.R.tc ctx.store (ctx.R.rootTy ctx.st.frames ctx.store) cb args := by
  have hc : (Ev.call fa actuals ws name false).callee = some (fa, ws) := rfl
  have acts := ctx.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast he
  have pend : ctx.ctl.pendingDest = name.map (Place.binding ctx.f.act) := pendingDest_of_call ctrl he
  have initial : FirstOperand ctx before (.call fa actuals ws name false) := .call pend
  have same : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = before.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc (ctx.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1 r
      (fun y _ _ => hr y)
  have passed : PassedReady ctx.toRowContext (.call fa actuals ws name false) before G :=
    ctx.callPassed selected he ctl pend cut facts same
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial (ctx.callOutput he) row good
    (ctx.reached.targetsBeforeLast ctx.body ctx.atNode ctx.state) facts shared passed
  exact CheckedCall.valuesAtCall (d := ctx) (e := .call fa actuals ws name false) call selected he hc hcb
    cut good shared facts bind roots

private theorem RowDone.updateValues (ctx : RowDone C P Ty)
    (row : RowEventsAgreeShared) (selected : RowBoundarySelected)
    {entry resume : P} {args : List (String × Held)} {dest : Place} {p : RPlace Ty}
    (all : ctx.R.AllAgree ctx.m)
    {fa : Nat} {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {cb : Body Ty} {fresh : ActId}
    (ctl : ctx.ctl = .call entry args [dest] resume)
    (he : ctx.node.evs.getLast? = some (.update p fa actuals ws))
    (hcb : ctx.R.prog[fa]? = some cb) (bind : EntryBindings cb ctx.store fresh args)
    (call : CheckedCall ctx.context (ctx.R.val ctx.m ctx.f) ctx.m.store ctx.store ctx.f.act
      (stateBeforeLast ctx.context ctx.input ctx.node.evs) cb args actuals 1)
    {t : Ty} {old : Owned}
    (type : ctx.b.placeTy ctx.R.tc p = some t) (layout : argumentLayoutTyped ctx.R.tc ctx.b p = true)
    (tags : variantsProved (fun r => r.holds ctx.R.tc (ctx.R.val ctx.m ctx.f) ctx.store ctx.f.act) p = true)
    (sel : resolvePlace ctx.R.tc ctx.b (ctx.R.val ctx.m ctx.f) ctx.store ctx.f.act p = some (.one dest))
    (fit : fitsTy ctx.R.tc t old = true)
    (matched : updateMatches ctx.context (ctx.R.val ctx.m ctx.f) ctx.store ctx.f.act ctx.input
      (stateBeforeLast ctx.context ctx.input ctx.node.evs) ctx.node.evs ctx.events p [dest] old = true) :
    ArgumentValues ctx.R.tc ctx.store (ctx.R.rootTy ctx.st.frames ctx.store) cb args ∧
      pendingPosition ctx.R.tc ctx.store (ctx.R.rootTy ctx.st.frames ctx.store) t dest = true := by
  have hc : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast he
  have ok : (evStep ctx.context (stateBeforeLast ctx.context ctx.input ctx.node.evs)
      (.update p fa actuals ws)).2 = [] :=
    accepted_last_event ctx.reached.1.1 ctx.toRowWhole.nodeAtNode he
  have pend : ctx.ctl.pendingDest = [dest] := by rw [ctl]; rfl
  obtain ⟨initial, position, mid, snapshot, read, posT, slotB⟩ := CheckedCall.firstUpdate (d := ctx) call
    row he cut good shared facts.held ok type layout tags pend sel matched fit
    (ctx.entryUpdateSlot all selected he cut pend)
    (ctx.holderUpdateSlot all selected he cut pend)
  have nc : ∀ c, dest.root ≠ .constant c := fun _ root =>
    ctx.updateNotConstant all pend root
  have posB : pendingPosition ctx.R.tc before (ctx.R.rootTy ctx.st.frames before) t dest = true := by
    rcases read.first with ⟨_, put, addrB⟩ | ⟨_, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨EntriesTyped.typed_of_address addrB ⟨_, read.read⟩,
        Bool.and_eq_true_iff.mpr ⟨slotB, CallFill.last_of_get read.read⟩⟩
    · exact posT
  have sameT : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = mid.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc snapshot r (fun y _ _ => hr y)
  have written := ctx.updateSource he pend
  have rows : rowsOnRefParams ctx.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx.reached.1.2.1).2).1
  have passed : PassedReady ctx.toRowContext (.update p fa actuals ws) before G := by
    refine ctx.passedReady selected cut facts ctl
      (fun E hole out => ctx.entryTargetUpdate (RowDone.callTypesKept (d := ctx) he hc cut) pend read sameT
        fit posT posB nc written hole out) ?_
    intro H hH out
    rw [pend, List.mem_singleton] at hH
    rw [hH] at out ⊢
    refine ⟨?_, t, old, posB, read.read, fit⟩
    rcases written out with ⟨e, mem, hw, z, hz, cz⟩ | opened
    rotate_left
    · exact ⟨⟨dest.root, []⟩, List.mem_append_right _ opened,
        ov_covers_iff.mpr ⟨rfl, dest.path, rfl⟩⟩
    cases hr : ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param)) with
    | none => simp [hr, heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨y, hy, rfl⟩ := heldRowPlaces_target hz
      refine ⟨y, List.mem_append_left _ ?_, ov_covers_trans (ov_covers_below _ _) cz⟩
      obtain ⟨u, decl⟩ := rowParameter rows (List.mem_of_getElem? ctx.body) mem
      have inRow : ctx.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, mem, by simp⟩
      simp only [rowHoles, List.nil_append, List.mem_flatMap]
      exact ⟨(e.path.param, u, .ref), decl, by simpa [inRow, heldTargets, hr] using hy⟩
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial (ctx.callOutput he) row good
    (ctx.reached.targetsBeforeLast ctx.body ctx.atNode ctx.state) facts shared passed
  refine ⟨?_, position⟩
  exact CheckedCall.valuesAtCall (d := ctx) (e := .update p fa actuals ws) call selected he hc hcb
    cut good shared facts bind roots

/-- The values passed by a completed call row, even where the machine
cannot step again. Only the caller's agreement and the row are needed. -/
theorem RowDone.callValues (d : RowDone C P Ty)
    (row : RowEventsAgreeShared) (selected : RowBoundarySelected) (all : d.R.AllAgree d.m)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests resume) {fa : Nat} {cb : Body Ty}
    (enter : d.R.nodeOf entry = some (fa, 0)) (body : d.R.prog[fa]? = some cb) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb args := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, _, e, ws, _, _, at_, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans enter))
  obtain ⟨⟨_, bind⟩, call⟩ := d.checkedCall ctl last callee body
  rcases callee_cases callee with ⟨actuals, name, rfl⟩ | ⟨p, actuals, rfl⟩
  · exact d.ordinaryValues row selected ctl last body bind call
  · have matched := (stepLeaves_parts d.stepChecks.2).callArgsMatch
    rw [ctl] at matched
    obtain ⟨tags, dest, rfl, sel⟩ := callArgsMatch_update last matched
    obtain ⟨_, _, _, type, layout, _, _, _, fit, same⟩ :=
      d.reached.updateValue d.toRowWhole.nodeAtNode last body matched
    exact (d.updateValues row selected all ctl last body bind call type layout tags sel fit same).1

/-- What the call from frame `f` spares: for each reference the caller holds
valid in the state `o` after the calling node, no structural entry of the
callee's row writes strictly above what it selects or at or above a key set it
was selected by, and no place that waits for the result has it selected
inside. A join at the resume node may leave such a reference invalid, so
`waitsHeld` and `PendingHeld` say it of fewer. -/
def CallSpares (R : Realized C P Ty) (store : Store) (act fresh : ActId) (args : List (String × Held))
    (cb : Body Ty) (dests : List Place) (o : AState Ty) : Prop :=
  ∀ z ∈ o.holders, z.invalid = none → ∀ w, store.root? (.binding act z.name) = some w →
    (∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      protectHeld [w] q = true) ∧ ∀ d ∈ dests, w.selectsInside d = false

/-- Block F, part 3, at an ordinary call: the callee's frame agrees on
entry, the caller waits on it, every older frame keeps agreeing and the call
spares what the caller holds valid (`CallSpares`). The
passed holders' selections come from `RowBoundarySelected` at the
boundary before the call's event. What the call passes has its parameters'
types. -/
private theorem Realized.StepFrom.ordinaryCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (others : OtherStrandsAgree) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m')
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {a u : AState Ty} {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {name : List String}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (hk : R.nodeOf resume = some (fn, k))
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0))
    (he : node.evs.getLast? = some (.call fa actuals ws name false))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.call fa actuals ws name false)).1)
    (tr : Joins.Transfer k ((evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
        (.call fa actuals ws name false)).1.atHeader k (reboundAt b k)) u)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] (evStep (ctxAt R.tc (R.pr fn) b j)
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.call fa actuals ws name false)).1 = true) :
    R.AllAgree m' ∧ ∃ cb, R.prog[fa]? = some cb ∧
      ArgumentValues R.tc store (R.rootTy st.frames store) cb args ∧
      CallSpares R store f.act
        (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args cb dests
        (evStep (ctxAt R.tc (R.pr fn) b j) (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
          (.call fa actuals ws name false)).1 := by
  have hc : (Ev.call (Ty := Ty) fa actuals ws name false).callee = some (fa, ws) := rfl
  obtain ⟨node', hn', _, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hp hm hs hr hb hn ha he hc hnames hargs
  have names : args.map Prod.fst = cb.boundNames := by
    rw [hcb] at hnames
    exact hnames
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho
  have values := ctx.ordinaryValues row selected rfl he hcb bind call
  have head := h.calleeFrame hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb names hag values
    bind outside (CheckedCall.entryApart (d := ctx) call he hc hcb sub bind)
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hp hm hs hr
  obtain ⟨_, hlt⟩ := h.rowBound hp hm hs hr
  obtain ⟨waits, spares⟩ := h.waitsForCall hp hm hs hr hfn hb hn ha ho hk hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart C P Ty R u) hst pushed sub bind call tr
  have clear : ∀ y ∈ (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.call fa actuals ws name false)).1.holders,
      y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
        ∀ d ∈ dests, v.selectsInside d = false := by
    intro y hy hv v found d hd
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨x, t, mem, rfl, decl, _⟩ := h.callResultTyped hb hn he hcb ctrl i d hi
    exact h.callResultClear hp hm hs hr hb hn hed he mem hk hu ho decl hfn (fun _ => ctx.qualifiedAfter) hag
      y hy hv v found
  have pending := h.pendingCall hp hm hs hr hb hn he hk hu tr hcb hen ctrl clear
  exact ⟨h.callBelow hw others edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hcb names hag head waits
    pending, cb, hcb, values, fun z hz hv w found => ⟨spares z hz hv w found, clear z hz hv w found⟩⟩

/-- Block F, part 3, at an atomic update: the callee's frame agrees on
entry, the caller waits on it with the saved destination ready for the
result, every older frame keeps agreeing and the call spares what the caller
holds valid (`CallSpares`). The first operand's take or
read and its old value come from the update's access record, the passed
holders' selections from `RowBoundarySelected` at the boundary before the
update's event. What the call passes has its parameters' types. -/
private theorem Realized.StepFrom.updateCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (others : OtherStrandsAgree) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m')
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {a u : AState Ty} {p : RPlace Ty}
    {actuals : List (Arg Ty)} {ws : List (RPlace Ty)}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (hk : R.nodeOf resume = some (fn, k))
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0))
    (he : node.evs.getLast? = some (.update p fa actuals ws))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.update p fa actuals ws)).1)
    (tr : Joins.Transfer k ((evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
        (.update p fa actuals ws)).1.atHeader k (reboundAt b k)) u)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] (evStep (ctxAt R.tc (R.pr fn) b j)
        (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) (.update p fa actuals ws)).1 = true) :
    R.AllAgree m' ∧ ∃ cb, R.prog[fa]? = some cb ∧
      ArgumentValues R.tc store (R.rootTy st.frames store) cb args ∧
      CallSpares R store f.act
        (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args cb dests
        (evStep (ctxAt R.tc (R.pr fn) b j) (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs)
          (.update p fa actuals ws)).1 := by
  have hc : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  obtain ⟨tags, dest, rfl, sel⟩ := callArgsMatch_update he hargs
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hp hm hs hr hb hn ha he hc hnames hargs
  have names : args.map Prod.fst = cb.boundNames := by
    rw [hcb] at hnames
    exact hnames
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hp hm hs hr
  obtain ⟨t, _, old, type, layout, result, _, _, fit, matched⟩ :=
    h.1.updateValue ctx.toRowWhole.nodeAtNode he hcb hargs
  have ok := accepted_last_event h.1.1.1 ctx.toRowWhole.nodeAtNode he
  have pend : ctx.ctl.pendingDest = [dest] := rfl
  have all : R.AllAgree m := h.2.1
  obtain ⟨initial, position, mid, snapshot, read, posT, slotB⟩ := CheckedCall.firstUpdate (d := ctx) call
    row he cut good shared facts.held ok type layout tags pend sel matched fit
    (ctx.entryUpdateSlot all selected he cut pend)
    (ctx.holderUpdateSlot all selected he cut pend)
  have nc : ∀ c, dest.root ≠ .constant c := fun _ root =>
    ctx.updateNotConstant all pend root
  have posB : pendingPosition R.tc before (ctx.R.rootTy ctx.st.frames before) t dest = true := by
    rcases read.first with ⟨_, put, addrB⟩ | ⟨_, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨EntriesTyped.typed_of_address addrB ⟨_, read.read⟩,
        Bool.and_eq_true_iff.mpr ⟨slotB, Bool.and_eq_true_iff.mpr ⟨CallFill.last_of_get read.read,
          by simp [Realized.unfrozen_of_address addrB]⟩⟩⟩
    · exact posT
  have sameT : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = mid.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc snapshot r (fun y _ _ => hr y)
  have written := ctx.updateSource he pend
  have rows : rowsOnRefParams ctx.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx.reached.1.2.1).2).1
  have passed : PassedReady ctx.toRowContext (.update p fa actuals ws) before G := by
    refine ctx.passedReady selected cut facts rfl
      (fun E hole out => ctx.entryTargetUpdate (RowDone.callTypesKept (d := ctx) he hc cut) pend read sameT
        fit posT posB nc written hole out) ?_
    intro H hH out
    rw [pend, List.mem_singleton] at hH
    rw [hH] at out ⊢
    refine ⟨?_, t, old, posB, read.read, fit⟩
    rcases written out with ⟨e, mem, hw, z, hz, cz⟩ | opened
    rotate_left
    · exact ⟨⟨dest.root, []⟩, List.mem_append_right _ opened,
        ov_covers_iff.mpr ⟨rfl, dest.path, rfl⟩⟩
    cases hr : ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param)) with
    | none => simp [hr, heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨y, hy, rfl⟩ := heldRowPlaces_target hz
      refine ⟨y, List.mem_append_left _ ?_, ov_covers_trans (ov_covers_below _ _) cz⟩
      obtain ⟨u, decl⟩ := rowParameter rows (List.mem_of_getElem? ctx.body) mem
      have inRow : ctx.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, mem, by simp⟩
      simp only [rowHoles, List.nil_append, List.mem_flatMap]
      exact ⟨(e.path.param, u, .ref), decl, by simpa [inRow, heldTargets, hr] using hy⟩
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial rfl row good
    (h.1.targetsBeforeLast hb hn ha) facts shared passed
  have values := CheckedCall.valuesAtCall (d := ctx) call selected he hc hcb cut good shared facts bind roots
  have head := h.calleeFrame hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb names hag values
    bind outside (CheckedCall.entryApart (d := ctx) call he hc hcb sub bind)
  obtain ⟨_, hlt⟩ := h.rowBound hp hm hs hr
  obtain ⟨waits, spares⟩ := h.waitsForCall hp hm hs hr hfn hb hn ha ho hk hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart C P Ty R u) hst pushed sub bind call tr
  have addr : RowEdit.addressTy R.tc store (R.rootTy st.frames store) dest = some t :=
    CallFill.address_of_typed nc
      (RowEdit.typedAt_some nc (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1)
      (Bool.and_eq_true_iff.mp position).1
  have clear := ctx.updateClear he rfl ok type addr pend sel matched
  have pending := h.pendingUpdate hp hm hs hr hfn hb hk hu tr hcb hen result clear position
  refine ⟨h.callBelow hw others edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hcb names hag head waits
    pending, cb, hcb, values, fun z hz hv w found => ⟨spares z hz hv w found, fun d hd => ?_⟩⟩
  rw [List.mem_singleton.mp hd]
  exact clear z hz hv w found

end

/-- Block F, part 3, at a call: the node's last
event is an ordinary call (`Realized.StepFrom.ordinaryCall`) or an atomic
update (`Realized.StepFrom.updateCall`). -/
private theorem callEntry_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (selected : RowBoundarySelected) [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {entry : P} {args : List (String × Held)} {dests : List Place} {resume : P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: callers)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    ∃ fn j b o fa, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.outAt fn j = some o ∧
      R.nodeOf entry = some (fa, 0) ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames store)
        b f.act dests [] o = true ∧
      R.AllAgree m' ∧ ∃ cb, R.prog[fa]? = some cb ∧
        ArgumentValues R.tc store (R.rootTy st.frames store) cb args ∧
        CallSpares R store f.act (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args cb dests o := by
  obtain ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu, hen, he, hc, hnames, hargs,
    ho, tr, hag⟩ := h.callResume row hp hm hs hr
  refine ⟨fn, j, b, _, fa, hfn, hb, ho, hen, hag, ?_⟩
  rcases callee_cases hc with ⟨actuals, name, rfl⟩ | ⟨p, actuals, rfl⟩
  · exact h.ordinaryCall row suspendedFramesAgree others selected hp hm hs hr hfn hb hn ha hk hed hu
      hen he hnames hargs ho tr hag
  · exact h.updateCall row suspendedFramesAgree others selected hp hm hs hr hfn hb hn ha hk hed hu
      hen he hnames hargs ho tr hag

/-- Block F, part 3: the invariant holds after a call. -/
theorem callEntryAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (selected : RowBoundarySelected)
    [Code C P] [DecidableEq Ty] (R : Realized C P Ty) :
    ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
      (store : Store) (evs : List RowEvent) (entry : P) (args : List (String × Held)) (dests : List Place)
      (resume : P),
      R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
      R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m' := by
  intro m m' s st f callers store evs entry args dests resume h hp hm hs hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, all, _⟩ := callEntry_of_obligations row others selected h hp hm hs hr
  exact all

/-- The frame of a call agrees with the state `o` after the calling node, and
the call spares what `o` holds valid. -/
theorem callSpares_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (selected : RowBoundarySelected) [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {entry : P} {args : List (String × Held)} {dests : List Place} {resume : P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: callers)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    ∃ fn j b o fa cb, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.outAt fn j = some o ∧
      R.nodeOf entry = some (fa, 0) ∧ R.prog[fa]? = some cb ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames store)
        b f.act dests [] o = true ∧
      CallSpares R store f.act (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args cb dests o := by
  obtain ⟨fn, j, b, o, fa, point, body, out, enter, agree, _, cb, callee, _, spares⟩ :=
    callEntry_of_obligations row others selected h hp hm hs hr
  exact ⟨fn, j, b, o, fa, cb, point, body, out, enter, callee, agree, spares⟩

/-- What a call passes has its parameters' types in the store its row leaves:
each reference selects places of the type its parameter states, which hold
values of that type. -/
theorem callValues_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (selected : RowBoundarySelected) [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {entry : P} {args : List (String × Held)} {dests : List Place} {resume : P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: callers)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) {fa : Nat} {cb : Body Ty}
    (enter : R.nodeOf entry = some (fa, 0)) (body : R.prog[fa]? = some cb) :
    ArgumentValues R.tc store (R.rootTy st.frames store) cb args := by
  obtain ⟨_, _, _, _, _, _, _, _, enter', _, _, _, body', values, _⟩ :=
    callEntry_of_obligations row others selected h hp hm hs hr
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (enter.symm.trans enter'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  exact values

end Kernel
