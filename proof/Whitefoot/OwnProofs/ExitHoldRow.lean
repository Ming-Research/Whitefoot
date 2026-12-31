module

public import Whitefoot.OwnProofs.ExitHoldHead
public import Whitefoot.OwnProofs.ExitStoreSame
public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.OwnProofs.ExitBinderSet
public import Whitefoot.OwnProofs.ExitDests
public import Whitefoot.OwnProofs.ExitScopeOwn
public import Whitefoot.OwnProofs.ExitControls
public import Whitefoot.OwnProofs.HostCalls

/-!
# The row of a running frame keeps the invariant of holding (#1584)

A running strand with no work owed executes the row of its head frame's node and then
its control. This file collects what the invariant needs of the row and the node it
realizes (`RowFacts`), what the row and the control leave of the roots of open and
awaited statements' bindings (`RowStep`), and proves the step for each control that
moves the head frame within its function: a goto, a scope exit, a creation of an
object, a share, a close, an input, a host call, a join and the begin of a statement.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands ControlSame

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## What the control of a row says -/

/-- The function an event calls or starts has a body. -/
theorem entry_body {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty}
    {node : Node Ty} {e : Ev Ty} {f : Nat} (ct : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (hn : node ∈ b.nodes) (hl : node.evs.getLast? = some e)
    (hf : entersFn f e) : ∃ cb, prog[f]? = some cb := by
  have hty := (callsTyped_at ct hb hn (Ev.mem_of_getLast? hl)).1
  cases e
  case call g a w d tail =>
    have hg : g = f := hf
    rw [← hg]
    cases hp : prog[g]? with
    | none => simp [evTyped, hp] at hty
    | some cb => exact ⟨cb, rfl⟩
  case update p g a w =>
    have hg : g = f := hf
    rw [← hg]
    cases hp : prog[g]? with
    | none => simp [evTyped, hp] at hty
    | some cb => exact ⟨cb, rfl⟩
  case start g a d =>
    have hg : g = f := hf
    rw [← hg]
    cases hp : prog[g]? with
    | none => simp [evTyped, hp] at hty
    | some cb => exact ⟨cb, rfl⟩
  all_goals exact False.elim hf

/-- What a row at a node of a realized run says of the node and its control. -/
structure RowFacts (R : SeqRun C P Ty) (f : Frame P) (u : Store) (ctl : Control P)
    (fn j : Nat) (b : Body Ty) (node : Node Ty) : Prop where
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  hn : b.nodes[j]? = some node
  steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false
  edge : ControlEdge R.nodeOf fn node ctl
  plain : LastPlain node → (∀ e ∈ node.evs, ∀ x h g, e ≠ Ev.atomicBegin x h g) ∧
    ∀ e ∈ node.evs, ∀ x, e ≠ Ev.atomicEnd x
  quiet : ∀ x, (b.opensOnEntry[j]?).bind id = some (some x) → ∀ e ∈ node.evs, Guards.Quiet e
  opens : ∀ o hd n, ctl = .atomicBegin o hd n → ∃ x h gd,
    node.evs.getLast? = some (Ev.atomicBegin x h gd) ∧
      NamesAll u f.act x (Ev.atomicBegin x h gd).begun (hd.held o)
  closed : b.atomicsClosed = true
  edges : b.edgesFormed = true
  call : ∀ entry args dests resume, ctl = .call entry args dests resume →
    ∃ fn' cb, R.nodeOf entry = some (fn', 0) ∧ R.prog[fn']? = some cb
  start : ∀ entry args dest n walk, ctl = .start entry args dest n walk →
    ∃ fn' cb, R.nodeOf entry = some (fn', 0) ∧ R.prog[fn']? = some cb
  closes : ∀ handle dest n, ctl = .close handle dest n → ∃ y, handle = Place.binding f.act y ∧
    y ∉ b.atomicBinders
  /-- A started function has at most one result [WAIT-3]. -/
  startOne : ∀ entry args dest n walk, ctl = .start entry args dest n walk → ∀ fn' cb,
    R.nodeOf entry = some (fn', 0) → R.prog[fn']? = some cb → cb.results.length ≤ 1
  /-- A self-tail transfer's node neither begins nor ends a statement, and has none open. -/
  tail : ∀ entry args rel, ctl = .tail entry args rel → LastPlain node ∧
    ∀ x, (b.opensOnEntry[j]?).bind id ≠ some (some x)

/-- The facts of a row whose point has a known source node. -/
theorem row_facts_at {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
    {ctl : Control P} {K : Machine P → Prop} {fn j : Nat} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (point : R.nodeOf f.point = some (fn, j)) :
    ∃ b node, RowFacts R f u ctl fn j b node := by
  have hz := realizes_at_node reach.1 run point
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨cx, a0, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, hb, _, hnd, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  have hcm := acts.2
  have edge := controlMatches_edge hnd hcm
  have closed := closed_of_form reach.1.2.1 hb
  have ct := reach.1.2.2.2.1
  refine ⟨b, node, ⟨point, hb, hnd, Guards.steps_of_formed formed, edge,
    fun lp => plain_of_formed formed lp,
    fun x hl => Guards.open_label closed hnd hl formed, ?_, closed, edges_of_form reach.1.2.1 hb,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro o hd n hctl
    subst hctl
    exact begin_ctl hcm
  · intro entry args dests resume hctl
    subst hctl
    obtain ⟨_, ⟨fn', e0, hl, hf, hn0⟩, _⟩ := edge
    obtain ⟨cb, hcb⟩ := entry_body ct hb (List.mem_of_getElem? hnd) hl hf
    exact ⟨fn', cb, hn0, hcb⟩
  · intro entry args dest n walk hctl
    subst hctl
    obtain ⟨_, ⟨fn', e0, hl, hf, hn0⟩, _⟩ := edge
    obtain ⟨cb, hcb⟩ := entry_body ct hb (List.mem_of_getElem? hnd) hl hf
    exact ⟨fn', cb, hn0, hcb⟩
  · intro handle dest n hctl
    subst hctl
    obtain ⟨_, _, _, _, _, y, _, at', hb', _, _, place, _, _, binder, _⟩ :=
      ExitHistory.close_handle reach run res
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨y, place, binder⟩
  · intro entry args dest n walk hctl fn' cb point' hcb
    subst hctl
    unfold controlMatches at hcm
    generalize nodeReleases _ a0 node.evs = pair at hcm
    obtain ⟨rels, ends⟩ := pair
    have hk := (Bool.and_eq_true_iff.mp hcm).2
    have kind := hk
    split at kind
    · rename_i g eargs d hl
      simp only [Bool.and_eq_true, beq_iff_eq] at kind
      have same : some (fn', 0) = some (g, 0) := by
        rw [← point']
        first | exact kind.1 | exact kind.1.1 | exact kind.1.1.1 | exact kind.1.1.1.1
      obtain rfl : fn' = g := (Prod.mk.inj (Option.some.inj same)).1
      have hty := (callsTyped_at ct hb (List.mem_of_getElem? hnd) (Ev.mem_of_getLast? hl)).1
      simp only [evTyped, hcb, Bool.and_eq_true] at hty
      match hr : cb.results with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ =>
        have two := hty.2
        rw [hr] at two
        cases d <;> simp at two
    · cases kind
  · intro entry args rel hctl
    subst hctl
    refine ⟨⟨fun x h g last => ?_, fun x last => ?_⟩, fun x label => ?_⟩
    · rcases Guards.tail_plain formed edge.1 last with call | exit
      · cases call
      · cases exit
    · rcases Guards.tail_plain formed edge.1 last with call | exit
      · cases call
      · cases exit
    · have quiet := Guards.open_label_noTail closed hnd label formed
      rw [edge.1] at quiet
      cases quiet

/-- A completed row has the facts of its source node, or is a library body's. -/
theorem row_facts_cases {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
    {ctl : Control P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    (∃ fn j b node, RowFacts R f u ctl fn j b node) ∨ R.SuppliedRow m st f := by
  rcases row_cases reach.1 run with ⟨fn, j, point, _⟩ | library
  · obtain ⟨b, node, facts⟩ := row_facts_at reach run res point
    exact .inl ⟨fn, j, b, node, facts⟩
  · exact .inr library

theorem row_facts {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
    {ctl : Control P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) : ∃ fn j b node, RowFacts R f u ctl fn j b node := by
  obtain ⟨fn, j, point, _⟩ := realizes_at reach.1 run
  obtain ⟨b, node, facts⟩ := row_facts_at reach run res point
  exact ⟨fn, j, b, node, facts⟩

/-! ## Where a frame is -/

omit [Code C P] [DecidableEq Ty] in
/-- A frame open at a statement is at a node of a body with atomic events, whose
label names the statement. -/
theorem openAt_node {g : Frame P} {fn k : Nat} {b : Body Ty} {x : String}
    (hg : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b) (h : OpenAt R g x) :
    b.hasAtomic = true ∧ ∃ t, (b.opensOnEntry[k]?).bind id = some (some t) ∧ x ∈ b.statementBinders t := by
  obtain ⟨fn', j', b', hn', hb', ha', t, hl', bound⟩ := h
  have e3 : (fn, k) = (fn', j') := Option.some.inj (hg.symm.trans hn')
  have efn : fn = fn' := (Prod.mk.inj e3).1
  rw [← efn] at hb'
  have eb : b = b' := Option.some.inj (hb.symm.trans hb')
  rw [← eb] at ha' bound
  rw [← (Prod.mk.inj e3).2, ← eb] at hl'
  exact ⟨ha', t, hl', bound⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame at a node whose label is closed is open at no statement. -/
theorem not_open_of_closed {g : Frame P} {fn k : Nat} {b : Body Ty} {x : String}
    (hg : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hl : (b.opensOnEntry[k]?).bind id = some none) : ¬ OpenAt R g x := by
  intro h
  obtain ⟨_, _, hl', _⟩ := openAt_node hg hb h
  rw [hl] at hl'
  cases hl'

omit [Code C P] [DecidableEq Ty] in
/-- The statement a node's last event begins is the only statement a frame at the node
begins. -/
theorem beginTarget_eq {g : Frame P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {x x' : String}
    {h : RPlace Ty} {gd : AtomicHead Ty} (hg : R.nodeOf g.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hlast : node.evs.getLast? = some (Ev.atomicBegin x h gd)) (hB : BeginTarget R g x') : x' = x := by
  obtain ⟨fn2, j2, b2, node2, hn2, hb2, hnd2, h2, gd2, hl2⟩ := hB
  have e3 : (fn, j) = (fn2, j2) := Option.some.inj (hg.symm.trans hn2)
  have efn : fn = fn2 := (Prod.mk.inj e3).1
  have ej : j = j2 := (Prod.mk.inj e3).2
  rw [← efn] at hb2
  have eb : b = b2 := Option.some.inj (hb.symm.trans hb2)
  rw [← eb, ← ej] at hnd2
  have en : node = node2 := Option.some.inj (hn.symm.trans hnd2)
  rw [← en] at hl2
  have := Option.some.inj (hlast.symm.trans hl2)
  exact ((Ev.atomicBegin.inj this).1).symm

omit [Code C P] [DecidableEq Ty] in
/-- A binding open or awaited in a strand whose frames are a head frame above callers is
the head frame's activation's or is open in a caller. -/
theorem prS_head {st' : Strand P} {f' : Frame P} {callers : List (Frame P)}
    (hfr' : st'.frames = f' :: callers) {a : ActId} {x : String} (h : PrS R st' a x) :
    a = f'.act ∨ ∃ g ∈ callers, g.act = a ∧ OpenAt R g x := by
  obtain ⟨g, hg, hact, hp⟩ := h
  rw [hfr'] at hg
  rcases List.mem_cons.mp hg with e | hc
  · left
    rw [← hact, e]
  · rcases hp with ho | ⟨_, rest, hfr2, _⟩
    · right
      exact ⟨g, hc, hact, ho⟩
    · left
      have hh := List.cons.inj (hfr'.symm.trans hfr2)
      rw [← hact, ← hh.1]

omit [Code C P] [DecidableEq Ty] in
/-- Replacing the head of a strand's frames keeps the open and awaited bindings but those
of the head's activation. -/
theorem pr_set_head {m₂ : Machine P} {st st' : Strand P} {f f' : Frame P} {callers : List (Frame P)}
    (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers)
    (hs : m₂.strands = setL m.strands st') (hfr' : st'.frames = f' :: callers) :
    ∀ a x, Pr R m₂ a x → Pr R m a x ∨ a = f'.act := by
  intro a x hp
  obtain ⟨y, hy, hpy⟩ := hp
  have hy2 : y ∈ setL m.strands st' := by rw [← hs]; exact hy
  rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
  · rw [hyx] at hpy
    rcases prS_head hfr' hpy with ha | ⟨g, hg, hact, ho⟩
    · exact Or.inr ha
    · exact Or.inl ⟨st, hmem, g, by rw [hfr]; exact List.mem_cons_of_mem _ hg, hact, Or.inl ho⟩
  · exact Or.inl ⟨y, hy', hpy⟩

/-- A binding a frame's saved destination names is of an earlier activation the frame's
strand runs. -/
theorem destsBelowAct {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) {st : Strand P} (mem : st ∈ m.strands)
    {f : Frame P} (hf : f ∈ st.frames) {d : Place} (hd : d ∈ f.dests) {a : ActId} {x : String}
    (hr : d.root = .binding a x) :
    R.order.home a.1 = R.order.home f.act.1 ∧ R.order.rank a < R.order.rank f.act := by
  obtain ⟨hbef, below⟩ := StackOrder.destsBelow h mem f hf d hd
  rw [hr] at hbef
  exact ⟨hbef.1, below a x hr⟩

/-- No place that any strand's frame saves as a destination is the root of a binding of
the running frame's activation: a frame saves only bindings of strictly older activations. -/
theorem new_root_fresh {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers) {y : Strand P} (hy : y ∈ m.strands)
    {f2 : Frame P} (hf2 : f2 ∈ y.frames) {d : Place} (hd : d ∈ f2.dests) {x : String}
    (hroot : d.root = .binding f.act x) : False := by
  obtain ⟨h1, h2⟩ := destsBelowAct reach hy hf2 hd hroot
  have own := reached_inv1 reach.1 reach.2.2.1
  have o1 := own.2 y hy f2 hf2
  have o2 := own.2 st hmem f (by rw [hfr]; exact List.mem_cons_self)
  have hid : y.id = st.id := by rw [← o1.1, ← h1, o2.1]
  have hyst := strand_eq_of_id reach hy hmem hid
  subst hyst
  rw [hfr] at hf2
  rcases List.mem_cons.mp hf2 with e | hc
  · rw [e] at h2
    exact Nat.lt_irrefl _ h2
  · have ord := StackOrder.activationOrder reach hmem
    rw [hfr] at ord
    have hlt := (List.pairwise_cons.mp ord).1 f2 hc
    exact Nat.lt_asymm h2 hlt.2

/-- No place a frame saves is the root of an open or awaited binding, where the bindings
that are new are of the running frame's activation and the destinations saved are those
of the frames before. -/
theorem da_new {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (hinv : HoldInv R m) {m₂ : Machine P} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers)
    (hnew : ∀ a x, Pr R m₂ a x → Pr R m a x ∨ a = f.act)
    (hdest : ∀ y ∈ m₂.strands, ∀ f2 ∈ y.frames, ∀ d ∈ f2.dests,
      ∃ y0 ∈ m.strands, ∃ f0 ∈ y0.frames, d ∈ f0.dests) :
    ∀ y ∈ m₂.strands, ∀ f2 ∈ y.frames, ∀ d ∈ f2.dests, d.path = [] →
      ∀ a x, Pr R m₂ a x → d.root ≠ .binding a x := by
  intro y hy f2 hf2 d hd hpath a x hpx hroot
  obtain ⟨y0, hy0, f0, hf0, hd0⟩ := hdest y hy f2 hf2 d hd
  rcases hnew a x hpx with hold | ha
  · exact hinv.da y0 hy0 f0 hf0 d hd0 hpath a x hold hroot
  · exact new_root_fresh reach hmem hfr hy0 hf0 hd0 (by rw [hroot, ha])

/-! ## What a row leaves -/

/-- What a row step of a running strand leaves, as every control's proof reads it. -/
structure RowStep (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (u : Store) (ctl : Control P) (M1 : Machine P)
    (fn j : Nat) (b : Body Ty) (node : Node Ty) : Prop where
  hmem : st ∈ m.strands
  hfr : st.frames = f :: callers
  hmode : st.mode = .run
  hred : st.redirect = []
  hpend0 : st.pending = []
  rf : RowFacts R f u ctl fn j b node
  roots : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store u ∧
    ∀ q ∈ ctl.pendingDest, q.path = [] → q.root ≠ .binding a x
  hM1s : M1.strands = m.strands
  hM1 : M1.store = u
  hM1c : ∀ o, M1.counts o = m.counts o

/-- A row keeps the root of an open or awaited statement's binding, and no place its
control writes after the row is such a root. -/
theorem row_roots {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
    {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {callers : List (Frame P)}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (rf : RowFacts R f u ctl fn j b node)
    (hfr : st.frames = f :: callers) {a : ActId} {x : String} (hpr : Pr R m a x) :
    RootKept.Same (.binding a x) m.store u ∧
      ∀ q ∈ ctl.pendingDest, q.path = [] → q.root ≠ .binding a x := by
  obtain ⟨o, ho⟩ := pr_ref hinv hpr
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have hmode : st.mode = .run := run.2.2.2.2.1
  have hnone : ∀ s', R.rootTy st.frames s' (Root.binding a x) = none :=
    fun s' => rootTy_none reach hpr.br hmem s'
  have hbin : ∀ y, Root.binding a x = Root.binding f.act y → y ∈ b.atomicBinders := by
    intro y heq
    obtain ⟨e1, e2⟩ := Root.binding.inj heq
    have hp := pr_frame reach hpr hmem hfm e1.symm
    obtain ⟨fn', j', b', hn', hb', hx'⟩ : ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧
        R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
      rcases hp with ho | ⟨_, rest, _, hbg⟩
      · exact ho.binder
      · exact hbg.binder
    have e3 : (fn, j) = (fn', j') := Option.some.inj (rf.point.symm.trans hn')
    have efn : fn = fn' := (Prod.mk.inj e3).1
    rw [← efn] at hb'
    have eb : b = b' := Option.some.inj (rf.body.symm.trans hb')
    rw [eb, ← e2]
    exact hx'
  have nb : ∀ y, Root.binding a x = Root.binding f.act y → ∀ e ∈ node.evs, y ∉ e.begun := by
    intro y heq e he
    obtain ⟨e1, e2⟩ := Root.binding.inj heq
    have hp := pr_frame reach hpr hmem hfm e1.symm
    rcases hp with hop | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
    · obtain ⟨_, t, label, _⟩ := openAt_node rf.point rf.body hop
      exact Ev.not_begun (rf.quiet t label e he).1 y
    · rw [hmode] at hm'
      cases hm'
  refine ⟨row_keeps reach run res rf.point rf.body rf.hn hnone (fun _ eq => nomatch eq) hbin nb, ?_⟩
  exact Dests.dest_avoids reach run res rf.point rf.body rf.hn hnone (fun _ eq => nomatch eq) hbin nb ho

/-- No place a row's call to the host names is the root of an open or awaited
statement's binding: the outcome goes where a pending destination does, and
each place the host writes holds a value, where such a binding holds a
reference. -/
theorem host_avoids {K : Machine P → Prop} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
    {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {callers : List (Frame P)}
    (reach : R.ReachedWith K m) (hinv : HoldInv R m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.host name args waits dest writes n))
    (rf : RowFacts R f u (.host name args waits dest writes n) fn j b node)
    (hfr : st.frames = f :: callers) {a : ActId} {x : String} (hpr : Pr R m a x) :
    ∀ q ∈ dest :: writes, q.path = [] → q.root ≠ .binding a x := by
  obtain ⟨kept, dests⟩ := row_roots reach hinv run res rf hfr hpr
  intro q hq whole root
  rcases List.mem_cons.mp hq with rfl | mem
  · exact dests q (List.mem_singleton_self _) whole root
  · obtain ⟨v, held⟩ := HostCalls.written_value reach.1 run res q mem
    obtain ⟨o, ho⟩ := pr_ref hinv hpr
    have there : u.root? (.binding a x) = some (.ref ⟨.state o, []⟩) := Eq.trans kept ho
    obtain ⟨r, path⟩ := q
    cases whole
    cases root
    have held' : u.root? (.binding a x) = some (.owned v) := held
    rw [there] at held'
    cases held'

omit [Code C P] [DecidableEq Ty] in
/-- An edge out of a node that begins and ends no statement keeps the head frame's label. -/
theorem lab_edge {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
    {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} (hinv : HoldInv R m)
    (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers)
    (rf : RowFacts R f u ctl fn j b node) {k : Nat} (lp : LastPlain node)
    (edge : (node.succ.contains k || node.back == some k) = true) :
    b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id := by
  intro ha
  have sh0 := hinv.sh st hmem
  rw [hfr] at sh0
  obtain ⟨l, hl⟩ := label_of_sh sh0 rf.point rf.body ha
  have pl := rf.plain lp
  rw [hl]
  exact label_edge rf.closed rf.edges ha rf.hn hl pl.1 pl.2 edge

omit [Code C P] [DecidableEq Ty] in
/-- A frame that went on along an edge of a node that neither begins nor ends
a statement is open at a statement only where it was open before. -/
theorem open_moved {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
    {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {n : P} (hinv : HoldInv R m)
    (hmem : st ∈ m.strands) (hfr : st.frames = f :: callers) (rf : RowFacts R f u ctl fn j b node)
    (lp : LastPlain node) (edge : EdgeTo R.nodeOf fn node n) {x : String}
    (h : OpenAt R { f with point := n } x) : OpenAt R f x := by
  obtain ⟨k, hk, edge⟩ := edge
  obtain ⟨ha, t, hl, bound⟩ := openAt_node (g := { f with point := n }) hk rf.body h
  exact ⟨fn, j, b, rf.point, rf.body, ha, t, (lab_edge hinv hmem hfr rf lp edge ha).symm.trans hl, bound⟩

/-! ## Small facts about modes and queues -/

omit [Code C P] [DecidableEq Ty] in
theorem wr_run {store : Store} {y : Strand P} (h : y.mode = .run) : WRs R store y := by
  intro o hd seen next g rest hm
  rw [h] at hm
  cases hm

omit [Code C P] [DecidableEq Ty] in
theorem wl_run {y : Strand P} (h : y.mode = .run) : WLs R y := by
  refine ⟨?_, ?_⟩
  · intro ids next g rest hm
    rw [h] at hm
    cases hm
  · intro o hd seen next g rest hm
    rw [h] at hm
    cases hm

omit [Code C P] [DecidableEq Ty] in
theorem pn_nil {y : Strand P} (h : y.pending = []) : PNs R y := by
  intro g rest hfr p w hit
  rw [h] at hit
  cases hit

omit [Code C P] [DecidableEq Ty] in
theorem pn_frames_nil {y : Strand P} (h : y.frames = []) : PNs R y := by
  intro g rest hfr
  rw [h] at hfr
  cases hfr

omit [Code C P] [DecidableEq Ty] in
/-- A frame at the first node of a function with a body holds nothing and closes nothing. -/
theorem sh_single {store : Store} {c : Frame P} {fn : Nat} {b : Body Ty}
    (hc : R.nodeOf c.point = some (fn, 0)) (hb : R.prog[fn]? = some b) :
    stackHolding R store [c] [] := by
  cases ha : b.hasAtomic with
  | false => exact (sh_cons_plain hc hb ha).mpr rfl
  | true => exact (sh_cons_closed hc hb ha (Body.label_zero b (hasAtomic_pos ha))).mpr rfl

omit [Code C P] [DecidableEq Ty] in
/-- A step of a running strand that moves its head frame within the function and leaves its
mode running. -/
theorem run_head_inv {m₂ : Machine P} {st st' : Strand P} {f f' : Frame P} {callers : List (Frame P)}
    {fn j k : Nat} {b : Body Ty} (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (hid : st'.id = st.id)
    (hfr : st.frames = f :: callers) (hfr' : st'.frames = f' :: callers)
    (hact : f'.act = f.act) (hdests : f'.dests = f.dests) (hh : st'.holding = st.holding)
    (h1 : R.nodeOf f.point = some (fn, j)) (h1' : R.nodeOf f'.point = some (fn, k))
    (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (hmode' : st'.mode = .run)
    (hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ x, q.root = .binding f.act x → x ∉ b.atomicBinders)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store) :
    HoldInv R m₂ :=
  head_inv hinv hmem hs hid hfr hfr' hact hdests hh h1 h1' hb hlab
    (fun o hd seen next h => by rw [hmode'] at h; cases h)
    (fun ids next g rest h _ => by rw [hmode'] at h; cases h) hpend same

omit [Code C P] [DecidableEq Ty] in
/-- The label of the node a join goes on at is the label of the node. -/
theorem wl_join {st' : Strand P} {f' : Frame P} {callers : List (Frame P)} {n : P}
    {ids0 : List StrandId} {fn j k : Nat} {b : Body Ty} (hmode' : st'.mode = .joining ids0 [] n)
    (hfr' : st'.frames = f' :: callers) (h1 : R.nodeOf f'.point = some (fn, j))
    (hk : R.nodeOf n = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id) :
    ∀ ids next g rest, st'.mode = .joining ids [] next → st'.frames = g :: rest →
      ∀ fn' j' k' b', R.nodeOf g.point = some (fn', j') → R.nodeOf next = some (fn', k') →
        R.prog[fn']? = some b' → b'.hasAtomic = true →
          (b'.opensOnEntry[k']?).bind id = (b'.opensOnEntry[j']?).bind id := by
  intro ids next g rest hm hfr fn' j' k' b' hg hn hb' ha'
  have hm' : Mode.joining ids0 [] n = Mode.joining ids [] next := hmode'.symm.trans hm
  have hnext : n = next := (Mode.joining.inj hm').2.2
  have hh := List.cons.inj (hfr'.symm.trans hfr)
  rw [← hh.1] at hg
  rw [← hnext] at hn
  have e3 : (fn, j) = (fn', j') := Option.some.inj (h1.symm.trans hg)
  have e4 : (fn, k) = (fn', k') := Option.some.inj (hk.symm.trans hn)
  have efn : fn = fn' := (Prod.mk.inj e3).1
  rw [← efn] at hb'
  have eb : b = b' := Option.some.inj (hb.symm.trans hb')
  rw [← eb] at ha' ⊢
  rw [← (Prod.mk.inj e3).2, ← (Prod.mk.inj e4).2]
  exact hlab ha'

/-! ## Controls that move the head frame -/

theorem mem_scope_pending {st : Strand P} {rs : List (Place × (Owned → List ObjId))} {it : Pending}
    (h : it ∈ (rs.map fun (p, w) => (st.reached p, w)).map fun (p, w) => Pending.release p w) :
    ∃ pw ∈ rs, it = Pending.release (st.reached pw.1) pw.2 := by
  obtain ⟨⟨q1, w1⟩, h1, h2⟩ := List.mem_map.mp h
  obtain ⟨⟨p0, w0⟩, h3, h4⟩ := List.mem_map.mp h1
  have h2' : Pending.release q1 w1 = it := h2
  have h4' : (st.reached p0, w0) = (q1, w1) := h4
  obtain ⟨e1, e2⟩ := Prod.mk.inj h4'
  exact ⟨(p0, w0), h3, by rw [← h2']; subst e1; subst e2; rfl⟩

section Controls

variable {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store} {M1 m₂ : Machine P}
  {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env} {accs : List Access} {eff e : List Effect}

omit [Code C P] [DecidableEq Ty] in
theorem goto_inv {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.goto n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.goto n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := goto_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = .run ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq ((goto_store hss).trans S.hM1))
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  have hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ x, q.root = .binding f.act x → x ∉ b.atomicBinders :=
    fun it hit => Or.inl (by rw [hp'] at hit; exact hit)
  exact run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode' hpend same

theorem scopeExit_out {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (h : applyControl env M1 st f callers (.scopeExit es rs n) accs eff = .next m₂ e) :
    m₂.strands = setL M1.strands
      { st with frames := { f with point := n } :: callers,
                pending := st.pending ++ (rs.map fun (p, w) => (st.reached p, w)).map
                  fun (p, w) => Pending.release p w } := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; first | rfl | (simp only [setStrand_strands, Machine.emit_strands] <;> rfl))

theorem scopeExit_inv {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    {s : StrandId} {es' : List RowEvent} {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (run : R.Running m s st f)
    (res : R.result m st f = .ok u es' (.scopeExit es rs n))
    (S : RowStep R m st f callers u (.scopeExit es rs n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.scopeExit es rs n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := scopeExit_out hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hh', hpe, hmode'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.holding = st.holding ∧
      st'.pending = st.pending ++ ((rs.map fun (p, w) => ((st.reached p), w)).map
        fun (p, w) => Pending.release p w) ∧ st'.mode = .run :=
    ⟨_, h2, rfl, rfl, rfl, rfl, S.hmode⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq ((scopeExit_store hss).trans S.hM1))
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  obtain ⟨fn', j', b', hn', hb', hown⟩ := ScopeOwn.scope_places_own reach run res rfl
  have e3 : (fn, j) = (fn', j') := Option.some.inj (S.rf.point.symm.trans hn')
  have efn : fn = fn' := (Prod.mk.inj e3).1
  rw [← efn] at hb'
  have eb : b = b' := Option.some.inj (S.rf.body.symm.trans hb')
  refine run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode' ?_ same
  intro it hit
  rw [hpe] at hit
  rcases List.mem_append.mp hit with hold | hnew
  · exact Or.inl hold
  · right
    intro q w hq x hroot
    obtain ⟨pw, hpw, hpweq⟩ := mem_scope_pending hnew
    obtain ⟨x', hx', hx'n⟩ := hown pw hpw
    have hq'' : q = pw.1 := by
      rw [(Pending.release.inj (hq.symm.trans hpweq)).1]
      exact Strand.reached_nil S.hred pw.1
    rw [hq''] at hroot
    obtain ⟨_, e2⟩ := Root.binding.inj (hroot.symm.trans hx')
    rw [eb, e2]
    exact hx'n

omit [Code C P] [DecidableEq Ty] in
theorem create_inv {kind : ObjKind} {w : Owned → List ObjId} {v : Owned} {dest : Place} {n : P}
    (hinv : HoldInv R m) (S : RowStep R m st f callers u (.create kind w v dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.create kind w v dest n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := ctlCreate_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = .run ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    obtain ⟨o, ho⟩ := pr_ref hinv hp
    refine (S.roots a x hp).1.trans ?_
    have hr : M1.store.root? (.binding a x) = some (.ref ⟨.state o, []⟩) := by
      rw [S.hM1]
      exact Eq.trans (show u.root? (.binding a x) = m.store.root? (.binding a x) from
        (S.roots a x hp).1) ho
    have hc := create_ctl_same hss (by cases kind <;> simp [ObjKind.root]) S.hred
      (.under hr ((S.roots a x hp).2 dest (by simp [Control.pendingDest])))
    rw [S.hM1] at hc
    exact hc
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  exact run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode'
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same

omit [Code C P] [DecidableEq Ty] in
theorem share_inv {o : ObjId} {dest : Place} {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.share o dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.share o dest n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := ctlShare_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = .run ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    obtain ⟨o', ho⟩ := pr_ref hinv hp
    refine (S.roots a x hp).1.trans ?_
    have hr : M1.store.root? (.binding a x) = some (.ref ⟨.state o', []⟩) := by
      rw [S.hM1]
      exact Eq.trans (show u.root? (.binding a x) = m.store.root? (.binding a x) from
        (S.roots a x hp).1) ho
    have hc := share_ctl_same hss S.hred
      (.under hr ((S.roots a x hp).2 dest (by simp [Control.pendingDest])))
    rw [S.hM1] at hc
    exact hc
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  exact run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode'
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same

/-- The root an open or awaited statement binds is a binder of the body, and a
close's handle is not. -/
theorem close_inv {handle dest : Place} {n : P} {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (hinv : HoldInv R m) (S : RowStep R m st f callers u (.close handle dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.close handle dest n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨m', pend, closed, _, h2⟩ := ctlClose_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = .run ∧
      st'.holding = st.holding ∧ st'.pending = pend ++ st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  obtain ⟨y, place, binder⟩ := S.rf.closes _ _ _ rfl
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    refine (S.roots a x hp).1.trans ?_
    have hc := close_ctl_same (r := .binding a x) hss S.hred (.other fun root => by
      rw [place] at root
      obtain ⟨e1, e2⟩ := Root.binding.inj root
      have top : f ∈ st.frames := by rw [S.hfr]; exact List.mem_cons_self
      obtain ⟨fn', j', b', hn', hb', hx'⟩ : ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧
          R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
        rcases pr_frame reach hp S.hmem top e1 with ho | ⟨_, rest, _, hbg⟩
        · exact ho.binder
        · exact hbg.binder
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (S.rf.point.symm.trans hn'))
      obtain rfl := Option.some.inj (S.rf.body.symm.trans hb')
      exact binder (e2 ▸ hx'))
    rw [S.hM1] at hc
    exact hc
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  refine run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode' ?_ same
  intro it hit
  rw [hp'] at hit
  rcases List.mem_append.mp hit with new | old
  · right
    intro q w eq
    rcases ExitHistory.close_owes closed with rfl | ⟨_, _, rfl, _⟩
    · cases new
    · rw [List.mem_singleton.mp new] at eq
      cases eq
  · exact .inl old

omit [Code C P] [DecidableEq Ty] in
theorem input_inv {dest : Place} {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.input dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.input dest n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := ctlInput_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = .run ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    obtain ⟨o', ho⟩ := pr_ref hinv hp
    refine (S.roots a x hp).1.trans ?_
    have hr : M1.store.root? (.binding a x) = some (.ref ⟨.state o', []⟩) := by
      rw [S.hM1]
      exact Eq.trans (show u.root? (.binding a x) = m.store.root? (.binding a x) from
        (S.roots a x hp).1) ho
    have hc := input_ctl_same hss S.hred
      (.under hr ((S.roots a x hp).2 dest (by simp [Control.pendingDest])))
    rw [S.hM1] at hc
    exact hc
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  exact run_head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) hmode'
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same

omit [Code C P] [DecidableEq Ty] in
/-- A call to the host moves the head frame to where the call resumes, and
one that waits leaves the strand waiting there; none of the places it names
is the binding of an open or awaited statement. -/
theorem host_inv {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.host name args waits dest writes n) M1 fn j b node)
    (avoid : ∀ a x, Pr R m a x → ∀ q ∈ dest :: writes, q.path = [] → q.root ≠ .binding a x)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.host name args waits dest writes n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨mode, h2, modes⟩ := ctlHost_strands hss
  rw [S.hM1s] at h2
  have plain : mode = .run ∨ ∃ k, mode = .host k dest writes n none := by
    rcases modes with ⟨_, eq⟩ | ⟨_, eq⟩
    · exact .inl (eq.trans S.hmode)
    · exact .inr ⟨_, eq⟩
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.mode = mode ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    obtain ⟨o', ho⟩ := pr_ref hinv hp
    refine (S.roots a x hp).1.trans ?_
    have hr : M1.store.root? (.binding a x) = some (.ref ⟨.state o', []⟩) := by
      rw [S.hM1]
      exact Eq.trans (show u.root? (.binding a x) = m.store.root? (.binding a x) from
        (S.roots a x hp).1) ho
    have hc := host_ctl_same hss S.hred (fun q hq => .under hr (avoid a x hp q hq))
    rw [S.hM1] at hc
    exact hc
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  refine head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point hk S.rf.body
    (lab_edge hinv S.hmem S.hfr S.rf lp hedge) ?_ ?_
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same
  · intro o hd seen next h
    rw [hmode'] at h
    rcases plain with eq | ⟨_, eq⟩ <;> rw [eq] at h <;> cases h
  · intro ids next g rest h
    rw [hmode'] at h
    rcases plain with eq | ⟨_, eq⟩ <;> rw [eq] at h <;> cases h

omit [Code C P] [DecidableEq Ty] in
/-- The end of the execution moves no strand and writes no place. -/
theorem end_inv {name : String} {args : List Owned} {status : Held} {dest : Option Place} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.endExecution name args status dest) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.endExecution name args status dest) accs eff = .next m₂ e) : HoldInv R m₂ :=
  store_inv hinv ((ctlEnd_strands hss).trans S.hM1s) fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq ((StackOrder.end_store hss).trans S.hM1))

omit [Code C P] [DecidableEq Ty] in
theorem join_inv {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.join n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.join n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := join_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with children := [] } :: callers ∧
      st'.mode = .joining f.children [] n ∧ st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq ((join_store hss).trans S.hM1))
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  have hlab := lab_edge hinv S.hmem S.hfr S.rf lp hedge
  exact head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point S.rf.point S.rf.body
    (fun _ => rfl) (fun o hd seen next h => by rw [hmode'] at h; cases h)
    (wl_join hmode' hfr' S.rf.point hk S.rf.body hlab)
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same

omit [Code C P] [DecidableEq Ty] in
theorem joinOne_inv {dest : Place} {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.joinOne dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.joinOne dest n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨i, y, hi, hy, hyr, h2⟩ := joinOne_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with children := f.children.filter (· != i) } :: callers ∧
      st'.mode = .joining [i] [] n ∧ st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq ((joinOne_store hss).trans S.hM1))
  obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
  have hlab := lab_edge hinv S.hmem S.hfr S.rf lp hedge
  exact head_inv hinv S.hmem hs hid S.hfr hfr' rfl rfl hh' S.rf.point S.rf.point S.rf.body
    (fun _ => rfl) (fun o hd seen next h => by rw [hmode'] at h; cases h)
    (wl_join hmode' hfr' S.rf.point hk S.rf.body hlab)
    (fun it hit => Or.inl (by rw [hp'] at hit; exact hit)) same

theorem atomicBegin_inv {o : ObjId} {hd : Atomic} {n : P} {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.atomicBegin o hd n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.atomicBegin o hd n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = f :: callers ∧ st'.mode = .atomic o hd [] n ∧
      st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩
  have hst : m₂.store = u := (atomicBegin_store hss).trans S.hM1
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq hst)
  obtain ⟨⟨k, hk, hedge⟩, _⟩ := S.rf.edge
  obtain ⟨xb, hb0, gd, hlast, named⟩ := S.rf.opens o hd n rfl
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have ha : b.hasAtomic = true := hasAtomic_of_begin S.rf.hn hlast
  obtain ⟨l, hl⟩ := label_of_sh sh0 S.rf.point S.rf.body ha
  have hbl := begin_labels S.rf.closed S.rf.edges ha S.rf.hn hl S.rf.steps hlast hedge
  have hsame : st'.frames = st.frames := hfr'.trans S.hfr.symm
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hsame, hh']
    refine sh_congr (store := m.store) st.frames st.holding ?_ (hinv.sh st S.hmem)
    intro g hg x ho
    exact same g.act x ⟨st, S.hmem, g, hg, rfl, Or.inl ho⟩
  have wr' : WRs R m₂.store st' := by
    intro o' hd' seen next g rest hm hfr2
    have hm2 : Mode.atomic o hd [] n = Mode.atomic o' hd' seen next := hmode'.symm.trans hm
    have hh2 := List.cons.inj (hfr'.symm.trans hfr2)
    rw [← (Mode.atomic.inj hm2).1, ← (Mode.atomic.inj hm2).2.1, ← hh2.1, hst]
    refine ⟨fun x hB => ?_, fun x hB => named.each x (beginAt_mem S.rf.point S.rf.body S.rf.hn hlast hB), fun i mem => ?_⟩
    rotate_left
    · obtain ⟨x, bound, root⟩ := named.all i mem
      exact ⟨x, ⟨fn, j, b, node, S.rf.point, S.rf.body, S.rf.hn, _, hlast, bound⟩, root⟩
    · obtain ⟨o'', first, root⟩ := named.target
      obtain rfl : o = o'' := Option.some.inj first
      rw [beginTarget_eq S.rf.point S.rf.body S.rf.hn hlast hB]
      exact root
  have wl' : WLs R st' := by
    refine ⟨?_, ?_⟩
    · intro ids next g rest hm
      rw [hmode'] at hm
      cases hm
    · intro o' hd' seen next g rest hm hfr2 fn2 j2 k2 b2 x hg hn hb2 ha2 hB
      have hm2 : Mode.atomic o hd [] n = Mode.atomic o' hd' seen next := hmode'.symm.trans hm
      have hnn : n = next := (Mode.atomic.inj hm2).2.2.2
      have hh2 := List.cons.inj (hfr'.symm.trans hfr2)
      rw [← hh2.1] at hg hB
      rw [← hnn] at hn
      have e3 : (fn, j) = (fn2, j2) := Option.some.inj (S.rf.point.symm.trans hg)
      have e4 : (fn, k) = (fn2, k2) := Option.some.inj (hk.symm.trans hn)
      have efn : fn = fn2 := (Prod.mk.inj e3).1
      rw [← efn] at hb2
      have eb : b = b2 := Option.some.inj (S.rf.body.symm.trans hb2)
      have hx2 : x = xb := beginTarget_eq S.rf.point S.rf.body S.rf.hn hlast hB
      rw [← eb, ← (Prod.mk.inj e3).2, ← (Prod.mk.inj e4).2, hx2, hl, hbl.1]
      exact ⟨rfl, hbl.2⟩
  have pn' : PNs R st' := pn_nil (by rw [hp']; exact S.hpend0)
  have hnew := pr_set_head (R := R) S.hmem S.hfr hs hfr'
  have hdest : ∀ y ∈ m₂.strands, ∀ f2 ∈ y.frames, ∀ d ∈ f2.dests,
      ∃ y0 ∈ m.strands, ∃ f0 ∈ y0.frames, d ∈ f0.dests := by
    intro y hy f2 hf2 d hd2
    have hy2 : y ∈ setL m.strands st' := by rw [← hs]; exact hy
    rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
    · rw [hyx, hsame] at hf2
      exact ⟨st, S.hmem, f2, hf2, hd2⟩
    · exact ⟨y, hy', f2, hf2, hd2⟩
  have hs' : m₂.strands = setL (m.strands ++ []) st' := by
    rw [List.append_nil]
    exact hs
  exact set_inv_da (extra := []) hinv S.hmem hs' hid same sh' wr' wl' pn'
    (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy)
    (fun y hy => by cases hy) (da_new reach hinv S.hmem S.hfr hnew hdest)

end Controls

end Hold
end Kernel
