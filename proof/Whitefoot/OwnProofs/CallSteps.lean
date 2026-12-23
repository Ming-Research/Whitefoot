import Whitefoot.OwnProofs.UpdateReturn

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

A call saves the caller at its resume edge, where the result is still
pending. A return uses the destination saved by that call. The proof
tracks the call site through the intervening steps, including transfers.
The caller's resume edge and a loop head at the callee's entry both use
the settled pass of block E. `CallEntry.lean`, `CallHistory.lean`,
`CallWaits.lean`, `CallReturn.lean` and, for a return to an update (#1674),
`UpdateReturn.lean` prove the parts; this file joins them.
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
every location of a reference variable resolved and off the state of an
atomic statement. -/
private theorem Realized.Reached.goodOut {fn j : Nat} {b : Body Ty} {node : Node Ty} {o : AState Ty}
    (h : R.Reached m) (hseq : R.prog.sequential = true) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ho : R.outAt fn j = some o) : Joins.Good Creation.OffState o := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨_, pass⟩ := Joins.final_pass_for real.1 real.2.1 hb (by simp [Creation.OffState])
    (Creation.formation_roots hseq real.2.2.2.1 hb)
  have out := Realized.outAt_of (R := R) hb (pass.atNode hj).after
  rw [ho] at out
  rw [Option.some.inj out]
  exact (pass.goodAt hj).2

/-- Every destination of an ordinary call is the declared result binding,
of the callee's result type [FN-3]. A discarded result has no destination. -/
private theorem Realized.StepFrom.callResultTyped {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)}
    {name : Option String} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (hcb : R.prog[fa]? = some cb)
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true) :
    ∀ d ∈ dests, ∃ y t, name = some y ∧ d = Place.binding f.act y ∧
      b.decl? y = some (t, .own) ∧ cb.result = some t := by
  intro d hd
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [he, Bool.and_eq_true] at ctrl
  have hdd := beq_iff_eq.mp ctrl.2.1.2
  cases name with
  | none =>
    simp only [Option.map_none, Option.toList_none] at hdd
    subst hdd
    cases hd
  | some y =>
    simp only [Option.map_some, Option.toList_some] at hdd
    subst hdd
    obtain rfl := List.mem_singleton.mp hd
    have typed := typed_last_event h.1.1.2.2.2.1 hb hn he
    cases de : b.decl? y with
    | none => simp [evTyped, hcb, de] at typed
    | some pair =>
      obtain ⟨ty, mode⟩ := pair
      cases mode with
      | ref => simp [evTyped, hcb, de] at typed
      | own =>
        cases hres : cb.result with
        | none => simp [evTyped, hcb, de, hres] at typed
        | some t =>
          have eq : ty = t := by
            simp only [evTyped, hcb, de, hres, Bool.and_eq_true, beq_iff_eq] at typed
            exact typed.2.1
          subst eq
          exact ⟨y, ty, rfl, rfl, de, rfl⟩

/-- The last boundary is the store returned by the row, including
the records of the final access. Its surviving holders therefore have
the physical types of their declarations in that store. -/
private theorem RowContext.qualifiedAfter (d : RowContext C P Ty) (boundaries : RowBoundaryWitnesses) :
    ∀ y ∈ d.output.holders, y.invalid = none →
      ∀ v, d.store.root? (.binding d.f.act y.name) = some v →
        v.qualified d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b y.name = true := by
  obtain ⟨G, shared⟩ := d.shares
  have witnesses := boundaries C P Ty d G shared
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
  obtain ⟨w, hw⟩ := witnesses _ _ _ cut y hy hv
  have same := Option.some.inj (hv'.symm.trans hw.1.1)
  rw [same]
  exact hw.1.2.2.2.2.1

omit [Code C P] in
/-- A primitive has no field or slot. Checking the base of a range here
matters even when the range has no elements. -/
private theorem primitiveClear {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {dest : Place} {holder : String} {t : Ty} {x : Held}
    (addr : RowEdit.addressTy tc store rt dest = some t) (prim : tc.primitive t = true)
    (qualified : x.qualified tc store rt b holder = true) :
    x.selectsInside dest = false := by
  have leaf (q : Place) (a : Ty) (physical : RowEdit.addressTy tc store rt q = some a)
      (under : dest.covers q = true) : q = dest := by
    obtain ⟨r, path⟩ := dest
    obtain ⟨r', path'⟩ := q
    obtain ⟨same, tail, eq⟩ := ov_covers_iff.mp under
    change r' = r at same
    change path ++ tail = path' at eq
    subst r' path'
    cases root : rt r with
    | none => simp [RowEdit.addressTy, root] at addr
    | some u =>
      simp only [RowEdit.addressTy, root, Option.bind_some] at addr physical
      have nil := RowEdit.primitive_leaf prim (RowEdit.route_cut addr physical)
      simp [nil]
  cases hd : b.decl? holder with
  | none => simp [Held.qualified, hd] at qualified
  | some pair =>
    obtain ⟨u, mode⟩ := pair
    cases mode with
    | own => simp [Held.qualified, hd] at qualified
    | ref =>
      cases x with
      | owned => rfl
      | ref q =>
        simp only [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, beq_iff_eq] at qualified
        cases under : dest.covers q with
        | false => simp [Held.selectsInside, under]
        | true => simp [Held.selectsInside, leaf q u qualified under]
      | range q es =>
        cases base : RowEdit.storageAt tc store rt q with
        | none => simp [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, base] at qualified
        | some a =>
          obtain ⟨physical, nonprim, _⟩ := RowEdit.storage_facts base
          change dest.covers q = false
          cases under : dest.covers q with
          | false => rfl
          | true =>
            obtain rfl := leaf q a physical under
            obtain rfl := Option.some.inj (physical.symm.trans addr)
            simp [prim] at nonprim

private theorem clearOfComparison {x : Held} {left right : Sel} {dest : Place}
    (mem : dest ∈ left.places) (held : x.sel? = some right)
    (no : RowComparison.NoProper left right) : x.selectsInside dest = false := by
  cases x with
  | owned => rfl
  | range b es =>
    change some (Sel.elems b es) = some right at held
    cases held
    exact no.2 dest mem b rfl
  | ref q =>
    change some (Sel.one q) = some right at held
    cases held
    cases cover : dest.covers q with
    | false => simp [Held.selectsInside, cover]
    | true =>
      have test := no.1 dest mem q (by simp [Sel.places])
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
private theorem RowContext.updateClear (d : RowContext C P Ty) (boundaries : RowBoundaryWitnesses)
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
  | true => exact primitiveClear addr prim (d.qualifiedAfter boundaries z hz hv x found)
  | false =>
    rw [out] at hz
    obtain ⟨live, passed⟩ := survivesUpdate ok hz hv
    obtain ⟨G, s, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast boundaries last
    obtain ⟨l, hl, left, mem, chosen⟩ := CallAccess.selectedTarget (d := d)
      (split_last last) cut good shared (updateReady ok) pending selected matched
    obtain ⟨r, hr, right, held, other⟩ := RowComparison.holder good shared live hv
    have test := (RowComparison.compare facts chosen other).1 ((passed (by
      change ((d.b.placeTy d.R.tc p).map d.R.tc.primitive).getD false = false
      simp [ty, prim]) l hl).1 r hr)
    have callee : (Ev.update p fa actuals writes).callee = some (fa, writes) := rfl
    cases sel : x.sel? with
    | none => cases x <;> simp [Held.sel?, Held.selectsInside] at sel ⊢
    | some y =>
      have after : (d.store.root? (.binding d.f.act z.name)).bind Held.sel? = some y := by
        rw [found]; exact sel
      have before := RowContext.holderBefore (d := d) last callee cut after
      exact clearOfComparison mem (sel.trans (before.symm.trans held)) test

/-- No reference the caller holds valid at its resume node selects
strictly inside the result binding. For a primitive the physical route
rules this out. For any other result the call's write of the whole
binding invalidates proper descendants. The edge carries each valid
reference from one of the same name holding the same selection. -/
private theorem Realized.StepFrom.callResultClear {fn j k fa : Nat} {b : Body Ty}
    {node : Node Ty} {o u : AState Ty} {name : String} {t : Ty} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {fresh : ActId} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fa actuals writes (some name) false))
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (ho : R.outAt fn j = some o)
    (decl : b.decl? name = some (t, .own)) (point : R.nodeOf f.point = some (fn, j))
    (qualified : R.tc.primitive t = true → ∀ y ∈ o.holders, y.invalid = none →
      ∀ v, store.root? (.binding f.act y.name) = some v →
        v.qualified R.tc store (R.rootTy st.frames store) b y.name = true)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true)
    (bound : m'.store = bindArgs store fresh args) (hlt : f.act.2 < fresh.2) :
    ∀ z ∈ u.holders, z.invalid = none → ∀ x, m'.store.root? (.binding f.act z.name) = some x →
      x.selectsInside (Place.binding f.act name) = false := by
  intro z hz hv x hx
  obtain ⟨recv, _, o', ho', carries, whole⟩ :=
    h.1.receiver (g := { f with point := resume }) (fs := fs) (rs := store) hseq hk hb hn hed he decl hu
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨y', hy', ny, vy, _⟩ := carries z hz hv
  have hy'' : y' ∈ o.holders.map (Holder.atHeader k (reboundAt b k)) := hy'
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy''
  rw [Holder.atHeader_name] at ny
  rw [Holder.atHeader_invalid] at vy
  have hx0 : store.root? (.binding f.act y0.name) = some x := by
    rw [ny, ← hx, bound]
    exact ((BelowView.bind store fresh args).root (.binding f.act z.name) hlt).symm
  cases np : R.tc.primitive t
  case true =>
    have root : R.rootTy st.frames store (.binding f.act name) = some t := by
      simp [Realized.rootTy, stackRootTy, hs, point, hb, decl]
    refine primitiveClear ?_ np (qualified np y0 hy0 vy x hx0)
    simp [RowEdit.addressTy, Place.binding, root, RowEdit.route]
  obtain ⟨x', ts, hx', ht, locs, _, _, _⟩ := holder_of_frameAgrees hag hy0 vy
  obtain rfl := Option.some.inj (hx0.symm.trans hx')
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp locs
  obtain ⟨resolved, off⟩ := (h.1.goodOut hseq hb hn ho).holders.paths y0 hy0 l hl
  have whole' : l.known.root = .binding name → ts = [Place.binding f.act name] ∧ x.base = none := by
    intro root
    have eq := whole np y0 hy0 vy l hl resolved root
    rw [eq] at sel
    exact Creation.selected_whole sel
  have safe : Creation.Safe (m.afterRow st.id store evs) := by
    have origins := Creation.origins_at (R := R) hseq h.1.1
    have before := Creation.safe_reached hseq h.1.1 origins h.1.2.2.1
    have writes := (before.strands st (List.mem_of_find?_eq_some h.2.2.1)).1
    exact (before.row (origins m before) (h.running hp hm hs) writes hr).1
  obtain ⟨o0, track⟩ := trackedStore safe
  rw [(afterRow_state m st.id store evs).1] at track
  have outside : passedRefsOutside store f.act = true := by
    have hw := hag
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hw
    exact hw.1.2.2.1
  have inst : Creation.Installed o0 f.act name store
      (store.setRoot (.binding f.act name) (some (.owned .unit))) (m.afterRow st.id store evs).trace .unit :=
    ⟨.inl rfl, track, outside, recv.user⟩
  have off' : Creation.OffState l.known.root := by
    rw [Joins.known_root]
    exact off
  obtain ⟨_, prot⟩ := inst.location resolved (off' name) whole' sel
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
    {node : Node Ty} {a o u : AState Ty} {name : Option String} {actuals : List (Arg Ty)}
    {writes : List (RPlace Ty)} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (ho : R.outAt fn j = some o) (hcb : R.prog[fa]? = some cb)
    (hen : R.nodeOf entry = some (fa, 0))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true)
    (qualified : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      v.qualified R.tc store (R.rootTy st.frames store) b y.name = true)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs dests
      { point := entry, act, dests, origin := f.origin } := by
  intro row act
  have site := h.callResultTyped hb hn he hcb ctrl
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_⟩
  · intro z hz valid x hx
    refine List.all_eq_true.mpr fun d hd => ?_
    obtain ⟨y, t, rfl, rfl, decl, _⟩ := site d hd
    have bound := (h.callControl hseq hp hm hs hr).2.1
    have lt : f.act.2 < act.2 := (h.rowBound hseq hp hm hs hr).2 f (by rw [hs]; exact List.mem_cons_self)
    have clear := h.callResultClear hseq hp hm hs hr hb hn hed he hk hu ho decl point
      (fun _ => qualified) hag bound lt z hz valid x hx
    simp only [clear, Bool.not_false]
  · intro d hd
    obtain ⟨y, t, _, rfl, decl, result⟩ := site d hd
    refine ⟨fa, 0, cb, t, hen, hcb, result, ?_⟩
    simp [pendingPosition, slotFilled, typedAt, typeUnder, Place.binding, Realized.rootTy,
      stackRootTy, hk, hb, decl, ov_covers_refl]

/-- The saved position is checked in the calling store. Binding
arguments changes only the fresh activation, and a resume point
has the same declarations as the calling point. -/
private theorem Realized.StepFrom.pendingUpdate {fn j k fa : Nat} {b cb : Body Ty}
    {o u : AState Ty} {entry resume : P} {args : List (String × Held)} {dest : Place} {t : Ty}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args [dest] resume))
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (tr : Joins.Transfer k (o.atHeader k (reboundAt b k)) u)
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (result : cb.result = some t)
    (clear : ∀ y ∈ o.holders, y.invalid = none → ∀ v, store.root? (.binding f.act y.name) = some v →
      v.selectsInside dest = false)
    (position : pendingPosition R.tc store (R.rootTy st.frames store) t dest = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    R.PendingHeld m' { f with point := resume } fs [dest]
      { point := entry, act, dests := [dest], origin := f.origin } := by
  intro row act
  have view : BelowView act.2 store m'.store := by
    rw [(h.callControl hseq hp hm hs hr).2.1]
    exact BelowView.bind store act args
  have older := (h.rowBound hseq hp hm hs hr).2
  rw [hs] at older position
  refine ⟨⟨fn, k, b, u, hk, hb, hu, ?_⟩, ?_⟩
  · intro z hz valid x hx
    obtain ⟨g', hg', name, hv, _⟩ := tr.refs z hz valid
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Holder.atHeader_name] at name
    rw [Holder.atHeader_invalid] at hv
    have lookup : store.root? (.binding f.act g.name) = some x := by
      rw [name, ← hx]
      exact (view.root (.binding f.act z.name) (older f List.mem_cons_self)).symm
    simp [clear g hg hv x lookup]
  · intro d hd
    have eq : d = dest := List.mem_singleton.mp hd
    subst d
    refine ⟨fa, 0, cb, t, hen, hcb, result, ?_⟩
    change pendingPosition R.tc m'.store
      (stackRootTy R.prog R.nodeOf ({ f with point := resume } :: fs) m'.store) t dest = true
    rw [stackRootTy_point (prog := R.prog) point hk]
    exact (view.pendingPosition_frames (R := R) older dest t).trans position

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

omit [Code C P] in
/-- An ordinary call saves exactly its declared result binding, if any. -/
private theorem callDests {fn j fa : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    {actuals : List (Arg Ty)} {writes : List (RPlace Ty)} {name : Option String}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {val : Valuation} {act : ActId}
    (he : node.evs.getLast? = some (.call fa actuals writes name false))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf val a
      node.evs store act (.call entry args dests resume) = true) :
    dests = (name.map (Place.binding act)).toList := by
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [he, Bool.and_eq_true] at ctrl
  exact beq_iff_eq.mp ctrl.2.1.2

/-- Block F, part 3, at an ordinary call: the callee's frame agrees on
entry, the caller waits on it and every older frame keeps agreeing. The
passed holders' selections come from `RowBoundarySelected` at the
boundary before the call's event. -/
private theorem Realized.StepFrom.ordinaryCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {a u : AState Ty} {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {name : Option String}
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
    R.AllAgree m' := by
  have hc : (Ev.call (Ty := Ty) fa actuals ws name false).callee = some (fa, ws) := rfl
  obtain ⟨node', hn', _, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hseq hp hm hs hr hb hn ha he hc hnames hargs
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho he hc
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast boundaries he
  have pend : ctx.ctl.pendingDest = (name.map (Place.binding ctx.f.act)).toList := callDests (R := R) he ctrl
  have initial : FirstOperand ctx before (.call fa actuals ws name false) := .call pend
  have dests : ∀ t ∈ ctx.ctl.pendingDest, outsideAct ctx.f.act t = false := by
    intro t ht
    rw [pend] at ht
    have inAct : ∃ y, t = Place.binding ctx.f.act y := by
      cases hn : name with
      | none => simp [hn] at ht
      | some y =>
        simp only [hn, Option.map_some, Option.toList_some, List.mem_singleton] at ht
        exact ⟨y, ht⟩
    obtain ⟨y, rfl⟩ := inAct
    simp [outsideAct, Place.binding]
  have same : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = before.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc (ctx.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1 r
      (fun y _ _ => hr y)
  have passed : PassedReady ctx (.call fa actuals ws name false) before G :=
    ctx.passedReady hseq selected cut facts
      (fun E hole out => ctx.entryTarget hseq row dests hole out (same E.root (outside_root out)))
      (fun H hH out => by rw [dests H hH] at out; cases out)
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial rfl row good
    (h.1.targetsBeforeLast hb hn ha) facts shared passed
  have values := CheckedCall.valuesAtCall (d := ctx) call boundaries selected hseq he hc hcb cut good shared facts bind roots
  have head := h.calleeFrame hseq hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb hag values
    bind outside (CheckedCall.entryApart (d := ctx) call boundaries he hc hcb sub bind)
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hseq hp hm hs hr
  obtain ⟨_, hlt⟩ := h.rowBound hseq hp hm hs hr
  have params := (h.1.comparedRows hb hn ha he hcb sub).1
  have waits := h.waitsForCall hseq hp hm hs hr hfn hb hn ha hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart_of_sequential boundaries hseq u) hst pushed rfl sub bind params call tr hag
    (h.callProtect hp hm hs hr hfn hb hn ha ho he hc hcb) (h.callKeys hp hm hs hr hfn hb hn ha ho he hc hcb call)
    (h.liveBeforeLast hb hn ha)
  have pending := h.pendingCall hseq hp hm hs hr hfn hb hn hed he hk hu ho hcb hen ctrl
    (ctx.qualifiedAfter boundaries) hag
  exact h.callBelow hseq hw edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hag head waits pending

/-- Block F, part 3, at an atomic update: the callee's frame agrees on
entry, the caller waits on it with the saved destination ready for the
result, and every older frame keeps agreeing. The first operand's take or
read and its old value come from the update's access record, the passed
holders' selections from `RowBoundarySelected` at the boundary before the
update's event. -/
private theorem Realized.StepFrom.updateCall (row : RowEventsAgreeShared) (hw : SuspendedFramesAgree)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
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
    R.AllAgree m' := by
  have hc : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  obtain ⟨node', hn', _, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  obtain ⟨tags, dest, rfl, sel⟩ := callArgsMatch_update he hargs
  obtain ⟨cb, hcb, sub, bind, outside, call⟩ :=
    h.checkedEntry hseq hp hm hs hr hb hn ha he hc hnames hargs
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho he hc
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := ctx.sharedBeforeLast boundaries he
  have lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
    simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, ctxAt]
  obtain ⟨_, hst, _, pushed⟩ := h.callControl hseq hp hm hs hr
  let push : UpdatePush R :=
    ⟨m, m', s, st, f, fs, store, evs,
      { point := entry, act := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts),
        dests := [dest], origin := f.origin },
      args, dest, resume, fn, j, fa, ctxAt R.tc (R.pr fn) b j, a, node, cb, p,
      actuals, ws, h, hp, hm, hs, hfn, lookup, he, hr, hen, hcb, pushed, rfl⟩
  obtain ⟨t, _, old, type, layout, result, _, _, fit, matched⟩ := push.oldValue
  have ok : (evStep ctx.context (stateBeforeLast ctx.context ctx.input ctx.node.evs)
      (.update p fa actuals ws)).2 = [] :=
    accepted_last_event h.1.1.1 lookup he
  have pend : ctx.ctl.pendingDest = [dest] := rfl
  have all : R.AllAgree m := h.2.1
  obtain ⟨initial, position, mid, snapshot, read, posT, slotB⟩ := CheckedCall.firstUpdate (d := ctx) call
    hseq row he cut good shared facts.held ok type layout tags pend sel matched fit
    (ctx.entryUpdateSlot hseq all selected he cut good shared ok pend sel matched)
    (ctx.holderUpdateSlot hseq all selected he cut good shared ok pend sel matched)
  obtain ⟨dact, dname, droot⟩ : ∃ act name, dest.root = .binding act name := by
    have typed := (Bool.and_eq_true_iff.mp position).1
    cases hroot : dest.root with
    | binding act name => exact ⟨act, name, rfl⟩
    | constant c =>
      exact (ctx.updateNotConstant hseq all he cut good shared ok pend sel matched hroot).elim
    | state o => simp [typedAt, hroot, RowKept.state_untyped (R := ctx.R) hseq] at typed
    | frozen o => simp [typedAt, hroot, Realized.rootTy, stackRootTy] at typed
    | word o => simp [typedAt, hroot, Realized.rootTy, stackRootTy] at typed
  have posB : pendingPosition R.tc before (ctx.R.rootTy ctx.st.frames before) t dest = true := by
    rcases read.first with ⟨_, put, addrB⟩ | ⟨_, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨EntriesTyped.typed_of_address addrB ⟨_, read.read⟩, slotB⟩
    · exact posT
  have sameT : ∀ r, (∀ y, r ≠ .binding ctx.f.act y) → ctx.store.root? r = mid.root? r :=
    fun r hr => call.writtenRoot (d := ctx) he hc snapshot r (fun y _ _ => hr y)
  have written (outside : OutsideActivation ctx.f.act dest) : ∃ e ∈ ctx.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param))),
        z.covers dest = true := by
    obtain ⟨e, mem, hw, _, z, hz, cz⟩ := ctx.updateWrite he cut good shared ok pend sel matched outside
    exact ⟨e, mem, hw, z, hz, cz⟩
  have rows : rowsOnRefParams ctx.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ctx.reached.1.2.1).2).1
  have passed : PassedReady ctx (.update p fa actuals ws) before G := by
    refine ctx.passedReady hseq selected cut facts
      (fun E hole out => ctx.entryTargetUpdate hseq row pend read sameT fit posT posB droot written hole out) ?_
    intro H hH out
    rw [pend, List.mem_singleton] at hH
    rw [hH] at out ⊢
    refine ⟨?_, t, old, posB, read.read, fit⟩
    have outside : OutsideActivation ctx.f.act dest :=
      ⟨dact, dname, droot, fun same => by simp [outsideAct, droot, same] at out⟩
    obtain ⟨e, mem, hw, z, hz, cz⟩ := written outside
    cases hr : ctx.m.store.root? (.binding ctx.f.act (entryName e.path.param)) with
    | none => simp [hr, heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨y, hy, rfl⟩ := heldRowPlaces_target hz
      refine ⟨y, ?_, ov_covers_trans (ov_covers_below _ _) cz⟩
      obtain ⟨u, decl⟩ := rowParameter rows (List.mem_of_getElem? ctx.body) mem
      have inRow : ctx.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, mem, by simp⟩
      simp only [rowHoles, List.nil_append, List.mem_flatMap]
      exact ⟨(e.path.param, u, .ref), decl, by simpa [inRow, heldTargets, hr] using hy⟩
  have roots := CheckedCall.argumentRoots (d := ctx) call he hc cut initial rfl row good
    (h.1.targetsBeforeLast hb hn ha) facts shared passed
  have values := CheckedCall.valuesAtCall (d := ctx) call boundaries selected hseq he hc hcb cut good shared facts bind roots
  have head := h.calleeFrame hseq hp hm hs hr (h.callEnded hp hm hs hr) hfn hk hen hcb hag values
    bind outside (CheckedCall.entryApart (d := ctx) call boundaries he hc hcb sub bind)
  obtain ⟨_, hlt⟩ := h.rowBound hseq hp hm hs hr
  have params := (h.1.comparedRows hb hn ha he hcb sub).1
  have waits := h.waitsForCall hseq hp hm hs hr hfn hb hn ha hed hu he hc hcb
    (hlt f (by rw [hs]; exact List.mem_cons_self)) hen
    (fun u => updateEntryApart_of_sequential boundaries hseq u) hst pushed rfl sub bind params call tr hag
    (h.callProtect hp hm hs hr hfn hb hn ha ho he hc hcb) (h.callKeys hp hm hs hr hfn hb hn ha ho he hc hcb call)
    (h.liveBeforeLast hb hn ha)
  have addr : RowEdit.addressTy R.tc store (R.rootTy st.frames store) dest = some t :=
    CallFill.typed_address droot (Bool.and_eq_true_iff.mp position).1
  have clear := ctx.updateClear boundaries he rfl ok type addr pend sel matched
  have pending := h.pendingUpdate hseq hp hm hs hr hfn hb hk hu tr hcb hen result clear position
  exact h.callBelow hseq hw edgeKeepsAgreement hp hm hs hr hfn hb hn hed ho hk hu hen hag head waits pending

end

/-- Block F, part 3, at a return of a sequential program: the last frame
ends the strand, a caller without a destination resumes, and a caller
with one resumes with the result written to its binding or to the place
its update saved. -/
theorem returnAgrees_of_obligations [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hseq : R.prog.sequential = true) :
    ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store)
      (evs : List RowEvent) (r : List Owned),
      R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
      R.result m st f = .ok store evs (.ret r) → R.AllAgree m' := by
  intro m m' s st f callers store evs r h hp hm hs hr
  cases callers with
  | nil => exact returnAgrees_last h hseq hp hm hs hr
  | cons g fs =>
    obtain ⟨_, control⟩ := h.returnControl hseq hp hm hs hr
    rcases control with ⟨hd, _, _⟩ | ⟨d, v, hd, hv, _, _, fn, j, t, hfn, fit, site⟩
    · exact returnAgrees_discard suspendedFramesAgree h hseq hp hm hs hr hd
    subst hv
    obtain ⟨fi, k, next, b, node, prev, sid, caller, site, post, events, entry, args, hpt, hed, hb, hn,
      hrun, hsp, hact, hres, kept, kind⟩ := site
    rcases kind with ⟨as, ws, name, he, decl, rfl⟩ | ⟨p, as, ws, he, _⟩
    · exact h.bindingReturn hseq suspendedFramesAgree hp hm hs hr hd hpt hb hn hed he decl fit
    · obtain ⟨fn', j', cb, _, hfn', hcb, _⟩ := (h.beforeRow hp hm hs).1
      exact h.updateReturn hseq hp hm hs hr hd hfn' hcb hpt hed hb hn hrun hsp hact hres kept he

/-- Block F, part 3, at a return to a caller waiting at an update. The call
history supplies the call that saved the place, with the entry references the
caller's activation still holds. -/
theorem updateReturnAgrees : UpdateReturnAgrees := by
  intro C P Ty _ _ R m m' s st f g fs store evs v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hseq h hp hm hs hr
  intros
  exact returnAgrees_of_obligations R hseq m m' s st f (g :: fs) store evs [v] h hp hm hs hr

/-- Block F, part 3, at a call of a sequential program: the node's last
event is an ordinary call (`Realized.StepFrom.ordinaryCall`) or an atomic
update (`Realized.StepFrom.updateCall`). -/
theorem callEntryAgrees_of_obligations (row : RowEventsAgreeShared)
    (boundaries : RowBoundaryWitnesses) (selected : RowBoundarySelected)
    [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (hseq : R.prog.sequential = true) :
    ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
      (store : Store) (evs : List RowEvent) (entry : P) (args : List (String × Held)) (dests : List Place)
      (resume : P),
      R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
      R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m' := by
  intro m m' s st f callers store evs entry args dests resume h hp hm hs hr
  obtain ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu, hen, he, hc, hnames, hargs,
    ho, tr, hag⟩ := h.callResume row hp hm hs hr
  rcases callee_cases hc with ⟨actuals, name, rfl⟩ | ⟨p, actuals, rfl⟩
  · exact h.ordinaryCall row suspendedFramesAgree boundaries selected hseq hp hm hs hr hfn hb hn ha hk hed hu
      hen he hnames hargs ho tr hag
  · exact h.updateCall row suspendedFramesAgree boundaries selected hseq hp hm hs hr hfn hb hn ha hk hed hu
      hen he hnames hargs ho tr hag

end Kernel
