module

public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.OpenBelow
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.RowEdits
public import Whitefoot.OwnProofs.StackCalls
public import Whitefoot.OwnProofs.StackLocal
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.Waiting
public import Whitefoot.OwnProofs.WriteSource

/-!
# The writes of the frame above, seen from the frames that wait

A write of the running row lies, at each frame that waits, under a place the
frame above it may write, or in a root no frame from there down names
(`Apart`). A place under a structural entry of the row lies so under a place
the frame above may write by its structural entries. Both hold below the
running frame of a place its row's entries select (`entry_writes`), and pass
down one frame by the waiting condition (`Apart.down`): what the frame above
writes lies in the waiting frame's own activation, in the state of a
statement the frame has open, or under a place the frame may write itself. No
frame below names a binding of its activation, and none reads a state while
its statement is open.

The roots a frame names are its bindings and those of the frames below it, the
named constants, and the states of the statements they have open (`Foot`).
-/

@[expose] public section


namespace Kernel
namespace WaitingWrites

open ExitFacts ExitHistory StateRuns StateHeld

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f g above : Frame P} {rest callers gs : List (Frame P)} {p : Place}

/-! ## The roots frames name -/

/-- A root the frames `gs` name: a binding of an activation of theirs or an
older one, a named constant, a state while one of them has a statement open,
or a frozen object's value, which a handle in any of the others leads to and
nothing writes. -/
def Foot (R : SeqRun C P Ty) (gs : List (Frame P)) : Root → Prop
  | .binding a _ => ∃ g ∈ gs, R.order.home a.1 = R.order.home g.act.1 ∧ R.order.rank a ≤ R.order.rank g.act
  | .state _ => ∃ g ∈ gs, Opened R g
  | .constant _ | .frozen _ => True
  | .word _ => False

omit [Code C P] [DecidableEq Ty] in
/-- More frames name more roots. -/
theorem Foot.mono {xs ys : List (Frame P)} (sub : ∀ x ∈ xs, x ∈ ys) {r : Root} (h : Foot R xs r) : Foot R ys r := by
  cases r with
  | binding a x =>
    obtain ⟨y, hy, k⟩ := h
    exact ⟨y, sub y hy, k⟩
  | state o =>
    obtain ⟨y, hy, k⟩ := h
    exact ⟨y, sub y hy, k⟩
  | constant c => exact True.intro
  | frozen o => exact True.intro
  | word o => exact (show False from h).elim

omit [Code C P] [DecidableEq Ty] in
theorem Foot.up {r : Root} (h : Foot R rest r) : Foot R (g :: rest) r :=
  h.mono fun _ mem => List.mem_cons_of_mem _ mem

omit [Code C P] [DecidableEq Ty] in
theorem Foot.own (n : String) : Foot R (g :: rest) (.binding g.act n) :=
  ⟨g, List.mem_cons_self, rfl, Nat.le_refl _⟩

omit [Code C P] [DecidableEq Ty] in
theorem Foot.accessible {r : Root} (h : ExitFacts.accessible R.order g.act r)
    (state : ∀ o, r = .state o → ∃ x ∈ g :: rest, Opened R x) : Foot R (g :: rest) r := by
  cases r with
  | binding a x => exact ⟨g, List.mem_cons_self, h.1, h.le⟩
  | state o => exact state o rfl
  | constant c => exact True.intro
  | frozen o => exact True.intro
  | word o => exact (show False from h).elim

/-! ## The order of a stack -/

/-- Down a stack the activations are older, and below a frame with a
statement open no frame has one. -/
structure Order (R : SeqRun C P Ty) (gs : List (Frame P)) : Prop where
  acts : gs.Pairwise fun f g => R.order.home g.act.1 = R.order.home f.act.1 ∧ R.order.rank g.act < R.order.rank f.act
  opened : gs.Pairwise fun f g => Opened R f → ¬ Opened R g

omit [Code C P] [DecidableEq Ty] in
theorem Order.tail (h : Order R (g :: rest)) : Order R rest :=
  ⟨(List.pairwise_cons.mp h.acts).2, (List.pairwise_cons.mp h.opened).2⟩

omit [Code C P] [DecidableEq Ty] in
private theorem opened_below {store : Store} : ∀ (fs : List (Frame P)) (objs : List ObjId),
    stackHolding R store fs objs → fs.Pairwise fun f g => Opened R f → ¬ Opened R g
  | [], _, _ => List.Pairwise.nil
  | f :: fs, objs, h => by
    rcases HoldingChanges.stackHolding_cons h with ⟨absent, tail⟩ | ⟨fn, j, b, point, body, c⟩
    · refine List.pairwise_cons.mpr ⟨fun _ _ o => ?_, opened_below fs _ tail⟩
      obtain ⟨_, _, _, _, point, _⟩ := o
      exact nomatch absent.symm.trans point
    have shut : (∀ x, labelAt b j ≠ some (some x)) → ¬ Opened R f := by
      rintro none ⟨fn', j', b', x, point', body', label⟩
      rw [point] at point'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
      rw [body] at body'
      obtain rfl := Option.some.inj body'
      exact none x label
    rcases c with ⟨plain, tail⟩ | ⟨_, label, tail⟩ | ⟨_, _, _, _, tail⟩
    · exact List.pairwise_cons.mpr ⟨fun _ _ o => (shut (label_closed plain j) o).elim, opened_below fs _ tail⟩
    · refine List.pairwise_cons.mpr ⟨fun _ _ o => (shut (fun x eq => ?_) o).elim, opened_below fs _ tail⟩
      have eq' := label.symm.trans eq
      cases eq'
    · exact List.pairwise_cons.mpr ⟨fun y hy _ => closed_opened (closed_stack fs tail y hy), opened_below fs _ tail⟩

theorem order_of (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st) :
    Order R st.frames :=
  ⟨StackOrder.activationOrder reach (List.mem_of_find?_eq_some hs),
    opened_below _ _ (atomicStackHolds C P Ty R m s st reach live hs).1⟩

/-! ## A frame that waits -/

/-- The places the entries `view` keeps of frame `a`'s row select, read at
the frame's own point: with `id` those it may write. -/
def Writes (R : SeqRun C P Ty) (m : Machine P) (view : Body Ty → Body Ty) (a : Frame P) (w : Place) : Prop :=
  ∃ fn b, R.nodeOf.functionAt a.point = some fn ∧ R.prog[fn]? = some b ∧ w ∈ writeEntryPlaces m.store (view b) a.act

/-- The structural entries of a body's row. -/
abbrev parts (R : SeqRun C P Ty) (b : Body Ty) : Body Ty := b.structuralRow R.tc

/-- What `waitsHeld` says of frame `g`, at node `r` of body `b`, below the
frame `above`: its view allows each place `above` may write, and each its
structural entries select besides. -/
structure Waits (R : SeqRun C P Ty) (m : Machine P) (g above : Frame P) (fn r : Nat) (b : Body Ty)
    (a : AState Ty) : Prop where
  point : R.nodeOf g.point = some (fn, r)
  body : R.prog[fn]? = some b
  inside : r < b.nodes.length
  state : R.stateAt fn r = some a
  allows : ∀ w, Writes R m id above w →
    coverHeld g.act (b.openBinder r).isSome (writeEntryPlaces m.store b g.act) w = true ∧
      liveHeld g.act a.live w = true ∧ apartFromDest (protectedDest R.tc b g.act above.dests) w = true
  structural : ∀ w, Writes R m (parts R) above w →
    coverHeld g.act (b.openBinder r).isSome (writeEntryPlaces m.store (parts R b) g.act) w = true ∧
      protectHeld (waitingRefs m.store a g.act) w = true

theorem waits_of {edge : Option WaitEdge} (reach : R.Reached m) (h : R.WaitsHeldAt m g above edge) : ∃ fn r b a, Waits R m g above fn r b a := by
  obtain ⟨fn, r, fa, point, pointA, held⟩ := h
  unfold waitsHeld at held
  cases hb : R.prog[fn]? with
  | none => simp [hb] at held
  | some b =>
    cases hba : R.prog[fa]? with
    | none => simp [hb, hba] at held
    | some ba =>
      simp only [hb, hba, Bool.and_eq_true] at held
      obtain ⟨calls, view⟩ := held
      have inside : r < b.nodes.length := by
        obtain ⟨j, _, call⟩ := List.any_eq_true.mp calls
        cases hn : b.nodes[j]? with
        | none => simp [hn] at call
        | some node =>
          simp only [hn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at call
          exact ExitHistory.edge_lt (R := R) reach.1.2.1 hb hn (call.1.imp List.contains_iff_mem.mp id)
      cases ha : ((analyzeBody R.tc (R.pr fn) b).pass.ins[r]?).bind id with
      | none => simp [ha] at view
      | some a =>
        simp only [ha, Bool.and_eq_true] at view
        obtain ⟨view, structural⟩ := view
        refine ⟨fn, r, b, a, point, hb, inside, ?_, ?_, ?_⟩
        · simp [Realized.stateAt, Realized.analysis, hb, ha]
        · rintro w ⟨fa', ba', pointA', body', hw⟩
          rw [pointA] at pointA'
          obtain rfl := Option.some.inj pointA'
          rw [hba] at body'
          obtain rfl := Option.some.inj body'
          exact WaitingView.parts (List.all_eq_true.mp view w hw)
        · rintro w ⟨fa', ba', pointA', body', hw⟩
          rw [pointA] at pointA'
          obtain rfl := Option.some.inj pointA'
          rw [hba] at body'
          obtain rfl := Option.some.inj body'
          exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp structural w hw)

/-- The place `p` is under one the entries `view` keeps of the row of the
frame `above` select, or in a root no frame of `gs` names. -/
def Apart (R : SeqRun C P Ty) (m : Machine P) (view : Body Ty → Body Ty) (above : Frame P) (gs : List (Frame P))
    (p : Place) : Prop :=
  (∃ w, Writes R m view above w ∧ w.covers p = true) ∨ ¬ Foot R gs p.root

omit [DecidableEq Ty] in
/-- A node inside a statement is labelled with the statement's binding. -/
theorem label_of_binder {b : Body Ty} {j : Nat} (h : (b.openBinder j).isSome = true) :
    ∃ x, labelAt b j = some (some x) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  refine ⟨x, ?_⟩
  unfold Body.openBinder at hx
  unfold labelAt
  cases hl : b.opensOnEntry[j]? with
  | none => simp [hl] at hx
  | some o =>
    cases o with
    | none => simp [hl] at hx
    | some y => cases y <;> simp_all

omit [Code C P] in
/-- The waiting condition passes the separation down one frame, of all the
entries and of the structural ones alike. -/
theorem Apart.down {fn r : Nat} {b : Body Ty} {a : AState Ty} {view : Body Ty → Body Ty}
    (waits : Waits R m g above fn r b a)
    (cover : ∀ w, Writes R m view above w →
      coverHeld g.act (b.openBinder r).isSome (writeEntryPlaces m.store (view b) g.act) w = true)
    (order : Order R (g :: rest)) (h : Apart R m view above (g :: rest) p) :
    Apart R m view g rest p := by
  rcases h with ⟨w, hw, over⟩ | off
  · have cov := cover w hw
    have root : p.root = w.root := (ov_covers_iff.mp over).1
    unfold coverHeld at cov
    rcases Bool.or_eq_true_iff.mp cov with own | covered
    · right
      intro foot
      cases hr : w.root with
      | binding act x =>
        rw [root, hr] at foot
        simp only [hr, beq_iff_eq] at own
        obtain ⟨y, hy, _, le⟩ := foot
        have lt := ((List.pairwise_cons.mp order.acts).1 y hy).2
        rw [own] at le
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le lt)
      | state o =>
        rw [root, hr] at foot
        simp only [hr] at own
        obtain ⟨y, hy, opened⟩ := foot
        obtain ⟨x, label⟩ := label_of_binder own
        exact (List.pairwise_cons.mp order.opened).1 y hy ⟨fn, r, b, x, waits.point, waits.body, label⟩ opened
      | constant c => simp [hr] at own
      | frozen o => simp [hr] at own
      | word o => rw [root, hr] at foot; exact foot
    · obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp covered
      exact .inl ⟨q, ⟨fn, b, (by simp [NodeMap.functionAt, waits.point]), waits.body, hq⟩, ov_covers_trans hc over⟩
  · exact .inr fun foot => off foot.up

/-- Each frame of a stack whose frames wait does so below the frame above it,
and what the first one may write is under what the frame above may write, or in
a root the frames below do not name. -/
theorem stack_below (reach : R.Reached m) {frames : List (Frame P)} : ∀ (callers : List (Frame P)) (holes : List Place)
    (f : Frame P), R.SuspendedAgree m frames holes f callers → Order R (f :: callers) → Apart R m id f callers p →
      ∀ {above g : Frame P} {rest : List (Frame P)}, (above :: g :: rest) <:+ (f :: callers) →
        (∃ fn r b a, Waits R m g above fn r b a) ∧ Apart R m id above (g :: rest) p
  | [], _, _, _, _, _, _, _, _, suf => by
    have len := suf.length_le
    simp at len
  | x :: callers, _, f, agree, order, place, _, _, _, suf => by
    simp only [SeqRun.SuspendedAgree] at agree
    obtain ⟨_, held, _, tail⟩ := agree
    obtain ⟨fn, r, b, a, waits⟩ := waits_of reach held
    rcases List.suffix_cons_iff.mp suf with eq | suf
    · obtain ⟨head, more⟩ := List.cons.inj eq
      obtain ⟨next, last⟩ := List.cons.inj more
      subst head next last
      exact ⟨⟨fn, r, b, a, waits⟩, place⟩
    · exact stack_below reach callers _ x tail order.tail
        (place.down waits (fun w hw => (waits.allows w hw).1) order.tail) suf

/-- A root the callers name is no binding of the running activation and the
state of no statement it holds a binding of. -/
theorem foot_outside (d : RowDone C P Ty) (stack : d.st.frames = d.f :: callers) {r : Root}
    (foot : Foot d.R callers r) : RowEdits.Outside d r where
  own y root := by
    rw [root] at foot
    obtain ⟨x, hx, _, le⟩ := foot
    have order := StackOrder.activationOrder d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
    rw [stack] at order
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le ((List.pairwise_cons.mp order).1 x hx).2)
  word o root := by
    rw [root] at foot
    exact foot
  statement y binder o ks bound root := by
    rw [root] at foot
    obtain ⟨x, hx, opened⟩ := foot
    exact OpenBelow.callers_closed d.reached d.running stack d.point d.body binder
      ⟨_, [⟨.state o, []⟩], bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ x hx opened

/-- A place under one that entries of the running row select is under one
those entries of the running frame select. -/
theorem entry_writes {d : RowDone C P Ty} {view : Body Ty → Body Ty}
    (entry : RowEdits.EntryIn d (view d.b).row p) : ∃ w, Writes d.R d.m view d.f w ∧ w.covers p = true := by
  obtain ⟨e, mem, writes, q, selected, cover⟩ := entry
  exact ⟨q, ⟨d.fn, d.b, (by simp [NodeMap.functionAt, d.point]), d.body, WriteSource.entry_place mem writes selected⟩, cover⟩

/-- No place under an entry of the running row is rooted at a named constant,
where the frames below agree and wait (`writesNotConstant`) [CONST-2]. -/
theorem entry_not_constant (d : RowDone C P Ty) (stack : d.st.frames = d.f :: callers)
    (old : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) :
    ∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c := by
  intro p entry c root
  obtain ⟨e, mem, write, w, selected, cover⟩ := entry
  have writes : w ∈ writeEntryPlaces d.m.store d.b d.f.act := WriteSource.entry_place mem write selected
  have calls := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack] at calls
  exact writesNotConstant callers [] d.f _ old calls d.fn d.j d.b d.point d.body w writes c
    ((ov_covers_iff.mp cover).1.symm.trans root)

/-! ## What a frame that waits names -/

private theorem stack_at {K : Machine P → Prop} {T : FrameSteps.Tracking R K} {u : Store} {t : History} {h : List ObjId} {i : StrandId} :
    ∀ {fs : List (Frame P)}, FrameSteps.Stack T u t h i fs → (g :: rest) <:+ fs → T.At u t h g rest
  | [], _, suf => by simp at suf
  | y :: fs, k, suf => by
    simp only [FrameSteps.Stack] at k
    rcases List.suffix_cons_iff.mp suf with eq | suf
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact k.1.2.2
    · exact stack_at k.2 suf

/-- A frame that names a state has a frame with an open statement below it. -/
theorem named_open_at (reach : R.Reached m) (live : m.ended = none)
    (found : m.strand? s = some st) (mode : st.mode = .run)
    (suf : (g :: rest) <:+ st.frames) {o : ObjId} (named : Names m.trace g o) : ∃ x ∈ rest, Opened R x := by
  have ready := FrameSteps.ready (heldTracking atomicStackHolds R) reach live
    (List.mem_of_find?_eq_some found)
  have held : NamesHeld R m.trace st.holding g rest := stack_at (ready.running mode) suf
  exact (held o named).2

theorem named_open (reach : R.Reached m) (run : R.Running m s st f)
    (suf : (g :: rest) <:+ st.frames) {o : ObjId} (named : Names m.trace g o) : ∃ x ∈ rest, Opened R x :=
  named_open_at reach run.2.1 run.2.2.1 run.2.2.2.2.1 suf named

/-- A binding of the frame that holds a reference is a reference variable or an
entry copy. -/
theorem reference_name {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (run : R.Running m s st f)
    (suf : (g :: rest) <:+ st.frames) {fn j : Nat} {b : Body Ty} (point : R.nodeOf g.point = some (fn, j))
    (body : R.prog[fn]? = some b) {x : String} {v : Held} {ts : List Place}
    (root : m.store.root? (.binding g.act x) = some v) (ht : v.targets = some ts) :
    ReferenceNames.MayHoldRef b x := by
  have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach run.2.1
    (List.mem_of_find?_eq_some run.2.2.1)
  have names : ReferenceNames.NamesAt R m.store g := stack_at (ready.running run.2.2.2.2.1) suf
  obtain ⟨r, sel⟩ := ReferenceNames.selects_some ht
  exact names fn j b point body x r ⟨v, ts, root, ht, .inl sel⟩

/-- The entry target of a parameter lies in a root the frame names. -/
theorem entry_foot (reach : R.Reached m) (run : R.Running m s st f)
    (suf : (g :: rest) <:+ st.frames) {x : String} {v : Held} {ts : List Place}
    (root : m.store.root? (.binding g.act (entryName x)) = some v) (ht : v.targets = some ts) {q : Place}
    (hq : q ∈ ts) : Foot R (g :: rest) q.root := by
  refine Foot.accessible ((StackOrder.targetsAt reach root ht).1 q hq) fun o eq => ?_
  obtain ⟨k, _, last, _⟩ := recordedAt reach _ v ts root ht
  obtain ⟨y, hy, opened⟩ := named_open reach run suf (o := o)
    (.inl ⟨x, k, ts, v.support, last, .inl (.inl ⟨q, hq, eq⟩)⟩)
  exact ⟨y, List.mem_cons_of_mem _ hy, opened⟩

/-- What a reference the frame's state holds valid selects, and each key set it
depends on [PRE-1], lies in a root the frame names. -/
theorem holder_foot (reach : R.Reached m) (run : R.Running m s st f)
    (suf : (g :: rest) <:+ st.frames) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    {h : Holder Ty} (mem : h ∈ a.holders) (valid : h.invalid = none) {v : Held} {ts : List Place}
    (root : m.store.root? (.binding g.act h.name) = some v) (ht : v.targets = some ts) {r : Root}
    (sel : ExitHistory.Selects ts v.base r ∨ ∃ q ∈ v.selectors, q.root = r) : Foot R (g :: rest) r := by
  have acc := StackOrder.targetsAt reach root ht
  refine Foot.accessible ?_ fun o eq => ?_
  · rcases sel with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact acc.1 q hq
    · exact acc.2 q (by simp [RefSupport.places, Held.support, hq])
    · exact acc.2 q (by simp [RefSupport.places, Held.support, hq])
  subst eq
  have here : g ∈ st.frames := suf.subset List.mem_cons_self
  rcases frameStateOrigins atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1 g here fn j b a
      point body state o ⟨h, mem, valid, v, ts, root, ht, sel⟩ with ⟨x, label, _⟩ | ⟨x, k, ts', base, last, sel'⟩
  · exact ⟨g, List.mem_cons_self, fn, j, b, x, point, body, label⟩
  · obtain ⟨y, hy, opened⟩ := named_open reach run suf (o := o) (.inl ⟨x, k, ts', base, last, sel'⟩)
    exact ⟨y, List.mem_cons_of_mem _ hy, opened⟩

/-- A place the frame above saves for its return, typed in the frames below
it, lies in a root they name. -/
theorem dest_foot_at (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (mode : st.mode = .run)
    (suf : (above :: g :: rest) <:+ st.frames) {d : Place} (hd : d ∈ above.dests) (nf : d.root.isFrozen = false) {u : Store} {t : Ty}
    (typed : typedAt R.tc u (R.rootTy (g :: rest) u) t d = true) : Foot R (g :: rest) d.root := by
  rcases StrandLocal.typedAt_stack_root (prog := R.prog) (nodeOf := R.nodeOf) (frames := g :: rest) nf typed with
    ⟨y, hy, n, root⟩ | ⟨c, root⟩ | ⟨o, root⟩ | ⟨n, root⟩
  · rw [root]
    exact ⟨y, hy, rfl, Nat.le_refl _⟩
  · rw [root]
    exact True.intro
  · rw [root]
    exact named_open_at reach live found mode suf (.inr ⟨d, hd, root⟩)
  · have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
    have ids := ExitHistory.frame_ids reach live mem
    have here := suf.subset (List.mem_cons_self (a := above))
    have next := suf.subset (List.mem_cons_of_mem above (List.mem_cons_self (a := g) (l := rest)))
    have near := (StackOrder.destsBelow reach mem above here d hd).1
    rw [root] at near ⊢
    exact ⟨g, List.mem_cons_self, near.1.trans ((ids above here).trans (ids g next).symm), R.order.first _⟩

theorem dest_foot (reach : R.Reached m) (run : R.Running m s st f)
    (suf : (above :: g :: rest) <:+ st.frames) {d : Place} (hd : d ∈ above.dests) (nf : d.root.isFrozen = false) {u : Store} {t : Ty}
    (typed : typedAt R.tc u (R.rootTy (g :: rest) u) t d = true) : Foot R (g :: rest) d.root :=
  dest_foot_at reach run.2.1 run.2.2.1 run.2.2.2.2.1 suf hd nf typed

end WaitingWrites
end Kernel
