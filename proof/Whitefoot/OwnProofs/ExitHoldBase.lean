module

public import Whitefoot.OwnProofs.ExitPr
public import Whitefoot.OwnProofs.ExitActs
public import Whitefoot.OwnProofs.ExitExclusive
public import Whitefoot.OwnProofs.ExitControls

/-!
# The invariant of atomic statements' holding (#1584)

`HoldInv R m` collects what the proof of `AtomicStackHolds` keeps along a run:

* `sh`: every strand's frames hold what `stackHolding` reads, in the store now;
* `wr`: the bindings of the statement a strand waits to take effect for already
  reference the statement's objects;
* `wl`: the labels at the nodes a waiting strand goes on at;
* `pn`: no place a strand owes a release of is the binding of an atomic statement;
* `da`: no destination a frame saves is the binding of an open or awaited statement.

This file also proves the lemmas that every step shares: the roots of open and
awaited statements hold references (`Pr.ref`), a replaced strand leaves the
others' facts (`inv_set`), and an edge out of a node that begins and ends no
statement keeps the label (`label_edge`).
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The invariant -/

/-- The binding `x` of activation `a` is open in a frame of the strand, or awaited. -/
def PrS (R : SeqRun C P Ty) (y : Strand P) (a : ActId) (x : String) : Prop :=
  ∃ g ∈ y.frames, g.act = a ∧ (OpenAt R g x ∨ Wt R y g x)

omit [Code C P] [DecidableEq Ty] in
theorem pr_iff {a : ActId} {x : String} : Pr R m a x ↔ ∃ y ∈ m.strands, PrS R y a x := Iff.rfl

/-- A strand waiting at a statement's begin: the statement's bindings already
reference its objects, the target's its target, and each of its objects is
one's. -/
def WRs (R : SeqRun C P Ty) (store : Store) (y : Strand P) : Prop :=
  ∀ o hd seen next g rest, y.mode = .atomic o hd seen next → y.frames = g :: rest →
    (∀ x, BeginTarget R g x → store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩)) ∧
    (∀ x, BeginAt R g x → ∃ i ∈ hd.held o, store.root? (.binding g.act x) = some (.ref ⟨.state i, []⟩)) ∧
    ∀ i ∈ hd.held o, ∃ x, BeginAt R g x ∧ store.root? (.binding g.act x) = some (.ref ⟨.state i, []⟩)

/-- The labels at the nodes a waiting strand goes on at: a join keeps the label of
its node, and the begin of a statement leaves a node closed on entry and goes on
at a node where the statement is open. -/
def WLs (R : SeqRun C P Ty) (y : Strand P) : Prop :=
  (∀ ids next g rest, y.mode = .joining ids [] next → y.frames = g :: rest →
    ∀ fn j k b, R.nodeOf g.point = some (fn, j) → R.nodeOf next = some (fn, k) → R.prog[fn]? = some b →
      b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id) ∧
  (∀ o hd seen next g rest, y.mode = .atomic o hd seen next → y.frames = g :: rest →
    ∀ fn j k b x, R.nodeOf g.point = some (fn, j) → R.nodeOf next = some (fn, k) → R.prog[fn]? = some b →
      b.hasAtomic = true → BeginTarget R g x →
      (b.opensOnEntry[j]?).bind id = some none ∧ (b.opensOnEntry[k]?).bind id = some (some x))

/-- A release a strand owes is no release of a binding of the frame's body that an
atomic statement binds. -/
def PNs (R : SeqRun C P Ty) (y : Strand P) : Prop :=
  ∀ g rest, y.frames = g :: rest → ∀ p w, Pending.release p w ∈ y.pending →
    ∀ x, p.root = .binding g.act x → ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      x ∉ b.atomicBinders

omit [Code C P] [DecidableEq Ty] in
/-- Where the bindings of the statement awaited hold what they held, a waiting
strand's still reference its objects. -/
theorem WRs.congr {store store' : Store} {y y' : Strand P} (h : WRs R store y) (hf : y'.frames = y.frames)
    (hm : ∀ o hd seen next, y'.mode = .atomic o hd seen next → ∃ seen₀, y.mode = .atomic o hd seen₀ next)
    (same : ∀ g x, Wt R y g x → store'.root? (.binding g.act x) = store.root? (.binding g.act x)) :
    WRs R store' y' := by
  intro o hd seen next g rest mode frames
  obtain ⟨seen₀, mode₀⟩ := hm o hd seen next mode
  have frames₀ : y.frames = g :: rest := hf.symm.trans frames
  have at_ : ∀ x, BeginAt R g x → store'.root? (.binding g.act x) = store.root? (.binding g.act x) :=
    fun x begins => same g x ⟨⟨o, hd, seen₀, next, mode₀⟩, rest, frames₀, begins⟩
  obtain ⟨target, names, named⟩ := h o hd seen₀ next g rest mode₀ frames₀
  refine ⟨fun x begins => (at_ x begins.begins).trans (target x begins), fun x begins => ?_, fun i mem => ?_⟩
  · obtain ⟨i, mem, root⟩ := names x begins
    exact ⟨i, mem, (at_ x begins).trans root⟩
  · obtain ⟨x, begins, root⟩ := named i mem
    exact ⟨x, begins, (at_ x begins).trans root⟩

structure HoldInv (R : SeqRun C P Ty) (m : Machine P) : Prop where
  sh : ∀ y ∈ m.strands, stackHolding R m.store y.frames y.holding
  wr : ∀ y ∈ m.strands, WRs R m.store y
  wl : ∀ y ∈ m.strands, WLs R y
  pn : ∀ y ∈ m.strands, PNs R y
  da : ∀ y ∈ m.strands, ∀ f ∈ y.frames, ∀ d ∈ f.dests, d.path = [] →
    ∀ a x, Pr R m a x → d.root ≠ .binding a x

/-! ## The stack of a strand -/

omit [Code C P] [DecidableEq Ty] in
/-- The roots of the statements open in a stack's frames reference held objects. -/
theorem sh_open_root {store : Store} :
    ∀ (fs : List (Frame P)) (objs : List ObjId), stackHolding R store fs objs →
      ∀ g ∈ fs, ∀ x, OpenAt R g x →
        ∃ o, store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩)
  | [], _, _, g, hg, _, _ => by cases hg
  | f :: rest, objs, h, g, hg, x, hopen => by
    rcases sh_node h with absent | ⟨fn, j, b, h1, h2⟩
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact (hopen.not_library absent).elim
      · exact sh_open_root rest objs ((sh_cons_library absent).mp h) g hg' x hopen
    rcases List.mem_cons.mp hg with hgf | hg'
    · subst hgf
      obtain ⟨fn', j', b', h1', h2', ha, t, hl, mem⟩ := hopen
      rw [h1] at h1'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
      rw [h2] at h2'
      obtain rfl := Option.some.inj h2'
      obtain ⟨o, _, hroot⟩ := ((sh_cons_open h1 h2 ha hl).mp h).1.each x mem
      exact ⟨o, hroot⟩
    · cases ha : b.hasAtomic with
      | false => exact sh_open_root rest objs ((sh_cons_plain h1 h2 ha).mp h) g hg' x hopen
      | true =>
        cases hl : (b.opensOnEntry[j]?).bind id with
        | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
        | some l =>
          cases l with
          | none => exact sh_open_root rest objs ((sh_cons_closed h1 h2 ha hl).mp h) g hg' x hopen
          | some y =>
            exact sh_open_root rest [] ((sh_cons_open h1 h2 ha hl).mp h).2 g hg' x hopen

omit [Code C P] [DecidableEq Ty] in
/-- A binding open or awaited at a machine of the invariant references an object's state. -/
theorem pr_ref (hinv : HoldInv R m) {a : ActId} {x : String} (h : Pr R m a x) :
    ∃ o, m.store.root? (.binding a x) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨y, hy, g, hg, rfl, hp⟩ := h
  rcases hp with ho | ⟨⟨o, hd, seen, next, hm⟩, rest, hfr, hb⟩
  · exact sh_open_root y.frames y.holding (hinv.sh y hy) g hg x ho
  · obtain ⟨i, _, root⟩ := (hinv.wr y hy o hd seen next g rest hm hfr).2.1 x hb
    exact ⟨i, root⟩

/-- The frame of an open or awaited binding is the frame of its activation. -/
theorem pr_frame {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {a : ActId} {x : String} (h : Pr R m a x) {y : Strand P}
    (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) (hact : g.act = a) :
    OpenAt R g x ∨ Wt R y g x := by
  obtain ⟨y0, hy0, g0, hg0, rfl, hp⟩ := h
  obtain ⟨e1, e2⟩ := ExitActs.frames_unique reach hy0 hy hg0 hg hact.symm
  subst e1
  subst e2
  exact hp

/-! ## Labels along an edge -/

theorem closed_of_form {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.atomicsClosed = true := by
  have fm := Guards.atomicsFormed_of_form hf hb
  simp only [Body.atomicsFormed, Bool.and_eq_true] at fm
  exact fm.1.2

theorem edges_of_form {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.edgesFormed = true := by
  simp only [programFormed, Bool.and_eq_true] at hf
  exact List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)

/-- The events of a formed node whose last event neither begins nor ends a statement
begin or end none. -/
theorem plain_of_formed {c : Ctx Ty} {a0 : AState Ty} {node : Node Ty}
    (formed : nodeFormed c a0 node.evs = true) (lp : LastPlain node) :
    (∀ e ∈ node.evs, ∀ x h g, e ≠ Ev.atomicBegin x h g) ∧ ∀ e ∈ node.evs, ∀ x, e ≠ Ev.atomicEnd x := by
  have steps := Guards.steps_of_formed formed
  rcases Guards.split_last node.evs with hnil | ⟨pre, l, hl⟩
  · rw [hnil]
    exact ⟨fun e he => (by cases he), fun e he => (by cases he)⟩
  · rw [hl] at steps
    rw [Guards.dropLast_snoc] at steps
    have hlast : node.evs.getLast? = some l := by rw [hl]; simp
    refine ⟨fun e he x h g heq => ?_, fun e he x heq => ?_⟩
    · rw [hl] at he
      rcases List.mem_append.mp he with hp | hl2
      · exact (Guards.plain_of_not_ends (steps e hp)).1 x h g heq
      · have hel : e = l := List.mem_singleton.mp hl2
        exact lp.1 x h g (by rw [hlast, ← hel, heq])
    · rw [hl] at he
      rcases List.mem_append.mp he with hp | hl2
      · exact (Guards.plain_of_not_ends (steps e hp)).2 x heq
      · have hel : e = l := List.mem_singleton.mp hl2
        exact lp.2 x (by rw [hlast, ← hel, heq])

omit [DecidableEq Ty] in
/-- An edge out of a node that begins and ends no statement keeps its label. -/
theorem label_edge {b : Body Ty} {j k : Nat} {node : Node Ty} {o : Option String}
    (closed : b.atomicsClosed = true) (formed : b.edgesFormed = true) (atomic : b.hasAtomic = true)
    (hn : b.nodes[j]? = some node) (hl : (b.opensOnEntry[j]?).bind id = some o)
    (hb : ∀ e ∈ node.evs, ∀ x h g, e ≠ Ev.atomicBegin x h g) (he : ∀ e ∈ node.evs, ∀ x, e ≠ Ev.atomicEnd x)
    (edge : (node.succ.contains k || node.back == some k) = true) :
    (b.opensOnEntry[k]?).bind id = some o := by
  simp only [Bool.or_eq_true, beq_iff_eq] at edge
  rcases edge with hs | hback
  · obtain ⟨out, hout, hk⟩ := Body.label_forward closed formed hn hl hs
    rw [Node.openAfter_plain hb he hout] at hk
    exact hk
  · obtain ⟨out, hout, hk⟩ := Body.openAfter_backedge closed atomic hn hl hback
    rw [Node.openAfter_plain hb he hout] at hk
    exact hk

/-! ## Replacing one strand -/

omit [Code C P] [DecidableEq Ty] in
theorem prS_setL {xs : List (Strand P)} {st' : Strand P} {a : ActId} {x : String}
    (h : ∃ y ∈ setL xs st', PrS R y a x) :
    PrS R st' a x ∨ ∃ y ∈ xs, y.id ≠ st'.id ∧ PrS R y a x := by
  obtain ⟨y, hy, hp⟩ := h
  rcases mem_setL hy with ⟨hyx, _⟩ | ⟨hy', hne⟩
  · left
    rw [hyx] at hp
    exact hp
  · right
    exact ⟨y, hy', hne, hp⟩

omit [Code C P] [DecidableEq Ty] in
/-- Replacing a strand, and perhaps adding strands, where the roots of open and awaited
bindings keep what they hold, keeps what `HoldInv` says of the stacks, begin roots,
labels and releases of the others, and takes what the new strands' own facts say. -/
theorem inv_set {m' : Machine P} {st st' : Strand P} {extra : List (Strand P)}
    (hinv : HoldInv R m) (hs : m'.strands = setL (m.strands ++ extra) st') (hid : st'.id = st.id)
    (_hst : st ∈ m.strands)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m'.store)
    (sh' : stackHolding R m'.store st'.frames st'.holding) (wr' : WRs R m'.store st')
    (wl' : WLs R st') (pn' : PNs R st')
    (xsh : ∀ y ∈ extra, stackHolding R m'.store y.frames y.holding)
    (xwr : ∀ y ∈ extra, WRs R m'.store y) (xwl : ∀ y ∈ extra, WLs R y)
    (xpn : ∀ y ∈ extra, PNs R y) :
    (∀ y ∈ m'.strands, stackHolding R m'.store y.frames y.holding) ∧
    (∀ y ∈ m'.strands, WRs R m'.store y) ∧ (∀ y ∈ m'.strands, WLs R y) ∧
    (∀ y ∈ m'.strands, PNs R y) := by
  have old : ∀ y ∈ m'.strands, y = st' ∨ y ∈ m.strands ∨ y ∈ extra := by
    intro y hy
    rw [hs] at hy
    rcases mem_setL hy with ⟨hyx, _⟩ | ⟨hy', _⟩
    · exact .inl hyx
    · rcases List.mem_append.mp hy' with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases old y hy with rfl | hy' | hy'
    · exact sh'
    · refine sh_congr (store := m.store) y.frames y.holding ?_ (hinv.sh y hy')
      intro g hg x ho
      exact same g.act x ⟨y, hy', g, hg, rfl, Or.inl ho⟩
    · exact xsh y hy'
  · intro y hy
    rcases old y hy with rfl | hy' | hy'
    · exact wr'
    · refine (hinv.wr y hy').congr rfl (fun _ _ seen _ h => ⟨seen, h⟩) fun g x waits => ?_
      obtain ⟨_, rest, hfr, _⟩ := id waits
      exact same g.act x ⟨y, hy', g, by rw [hfr]; exact List.mem_cons_self, rfl, Or.inr waits⟩
    · exact xwr y hy'
  · intro y hy
    rcases old y hy with rfl | hy' | hy'
    · exact wl'
    · exact hinv.wl y hy'
    · exact xwl y hy'
  · intro y hy
    rcases old y hy with rfl | hy' | hy'
    · exact pn'
    · exact hinv.pn y hy'
    · exact xpn y hy'

/-! ## Replacing one strand, keeping the roots of statements -/

theorem mem_strands_set {m' : Machine P} {st' : Strand P} {extra : List (Strand P)}
    (hs : m'.strands = setL (m.strands ++ extra) st') :
    ∀ y ∈ m'.strands, y = st' ∨ y ∈ m.strands ∨ y ∈ extra := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨hyx, _⟩ | ⟨hy', _⟩
  · exact .inl hyx
  · rcases List.mem_append.mp hy' with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem strand_eq_of_id {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y z : Strand P} (hy : y ∈ m.strands)
    (hz : z ∈ m.strands) (e : y.id = z.id) : y = z := by
  have ids := (reached_inv1 reach.1 reach.2.2.1).1.1
  have h1 := strand?_of_nodup ids hy
  have h2 := strand?_of_nodup ids hz
  rw [e] at h1
  exact Option.some.inj (h1.symm.trans h2)

omit [Code C P] [DecidableEq Ty] in
/-- A strand of the same frames whose mode, if it waits at a statement, did so before. -/
theorem prS_of_same {st st' : Strand P} (hf : st'.frames = st.frames)
    (hmA : ∀ o hd seen next, st'.mode = .atomic o hd seen next →
      ∃ seen₀, st.mode = .atomic o hd seen₀ next)
    {a : ActId} {x : String} : PrS R st' a x → PrS R st a x := by
  intro h
  obtain ⟨g, hg, hact, hp⟩ := h
  refine ⟨g, by rw [← hf]; exact hg, hact, ?_⟩
  rcases hp with ho | ⟨⟨o, hd, seen, next, hm'⟩, rest, hfr, hb⟩
  · exact .inl ho
  · obtain ⟨seen₀, hm₀⟩ := hmA o hd seen next hm'
    exact .inr ⟨⟨o, hd, seen₀, next, hm₀⟩, rest, hf.symm.trans hfr, hb⟩

omit [Code C P] [DecidableEq Ty] in
/-- Replacing a strand, and perhaps adding strands, where the roots of open and awaited
bindings keep what they hold, with the new strands' facts and no destination a frame saves
being the root of an open or awaited binding, keeps the invariant. -/
theorem set_inv_da {m₂ : Machine P} {st st' : Strand P} {extra : List (Strand P)}
    (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (hid : st'.id = st.id)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store)
    (sh' : stackHolding R m₂.store st'.frames st'.holding) (wr' : WRs R m₂.store st')
    (wl' : WLs R st') (pn' : PNs R st')
    (xsh : ∀ y ∈ extra, stackHolding R m₂.store y.frames y.holding)
    (xwr : ∀ y ∈ extra, WRs R m₂.store y) (xwl : ∀ y ∈ extra, WLs R y)
    (xpn : ∀ y ∈ extra, PNs R y)
    (da : ∀ y ∈ m₂.strands, ∀ f ∈ y.frames, ∀ d ∈ f.dests, d.path = [] →
      ∀ a x, Pr R m₂ a x → d.root ≠ .binding a x) : HoldInv R m₂ := by
  obtain ⟨hsh, hwr, hwl, hpn⟩ := inv_set hinv hs hid hmem same sh' wr' wl' pn' xsh xwr xwl xpn
  exact ⟨hsh, hwr, hwl, hpn, da⟩

omit [Code C P] [DecidableEq Ty] in
/-- Replacing a strand by one that adds no open or awaited binding and saves no new
destination, where the roots of open and awaited bindings keep what they hold, with the
stack, begin-root, label and release facts of the new strand, keeps the invariant. -/
theorem set_inv {m₂ : Machine P} {st st' : Strand P} (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (hid : st'.id = st.id)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store)
    (hprS : ∀ a x, PrS R st' a x → Pr R m a x)
    (hda : ∀ f ∈ st'.frames, ∀ d ∈ f.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests)
    (sh' : stackHolding R m₂.store st'.frames st'.holding) (wr' : WRs R m₂.store st')
    (wl' : WLs R st') (pn' : PNs R st') : HoldInv R m₂ := by
  have hs' : m₂.strands = setL (m.strands ++ []) st' := by
    rw [List.append_nil]
    exact hs
  have hpr : ∀ a x, Pr R m₂ a x → Pr R m a x := by
    intro a x h
    obtain ⟨y, hy, hp⟩ := h
    rcases mem_strands_set hs' y hy with hy1 | hy' | hy'
    · rw [hy1] at hp
      exact hprS a x hp
    · exact ⟨y, hy', hp⟩
    · cases hy'
  refine set_inv_da (extra := []) hinv hmem hs' hid same sh' wr' wl' pn'
    (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy)
    (fun y hy => by cases hy) ?_
  intro y hy f hf' d hd hpath a x hpx
  rcases mem_strands_set hs' y hy with hy1 | hy' | hy'
  · rw [hy1] at hf'
    obtain ⟨f0, hf0, hd0⟩ := hda f hf' d hd
    exact hinv.da st hmem f0 hf0 d hd0 hpath a x (hpr a x hpx)
  · exact hinv.da y hy' f hf' d hd hpath a x (hpr a x hpx)
  · cases hy'

omit [Code C P] [DecidableEq Ty] in
/-- A step that keeps the strands, where the roots of open and awaited bindings keep what
they hold, keeps the invariant. -/
theorem store_inv {m₂ : Machine P} (hinv : HoldInv R m) (hs : m₂.strands = m.strands)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store) : HoldInv R m₂ := by
  have hpr : ∀ a x, Pr R m₂ a x → Pr R m a x := by
    intro a x h
    obtain ⟨y, hy, hp⟩ := h
    exact ⟨y, by rw [← hs]; exact hy, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hs] at hy
    refine sh_congr (store := m.store) y.frames y.holding ?_ (hinv.sh y hy)
    intro g hg x ho
    exact same g.act x ⟨y, hy, g, hg, rfl, Or.inl ho⟩
  · intro y hy
    rw [hs] at hy
    refine (hinv.wr y hy).congr rfl (fun _ _ seen _ h => ⟨seen, h⟩) fun g x waits => ?_
    obtain ⟨_, rest, hfr, _⟩ := id waits
    exact same g.act x ⟨y, hy, g, by rw [hfr]; exact List.mem_cons_self, rfl, Or.inr waits⟩
  · intro y hy
    rw [hs] at hy
    exact hinv.wl y hy
  · intro y hy
    rw [hs] at hy
    exact hinv.pn y hy
  · intro y hy f hf d hd hpath a x hpx
    rw [hs] at hy
    exact hinv.da y hy f hf d hd hpath a x (hpr a x hpx)

omit [Code C P] [DecidableEq Ty] in
/-- A strand that keeps its frames and what it holds, whose mode is only a statement's
guard read again, and whose queue adds no release of a statement's binding, keeps the
invariant where the roots of open and awaited bindings keep what they hold. -/
theorem keep_inv {m₂ : Machine P} {st st' : Strand P} (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (hid : st'.id = st.id) (hf : st'.frames = st.frames)
    (hh : st'.holding = st.holding)
    (hmA : ∀ o hd seen next, st'.mode = .atomic o hd seen next →
      ∃ seen₀, st.mode = .atomic o hd seen₀ next)
    (hmJ : ∀ ids next, st'.mode = .joining ids [] next → st.mode = .joining ids [] next)
    (hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ a x, q.root ≠ .binding a x)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store) :
    HoldInv R m₂ := by
  have hprS : ∀ a x, PrS R st' a x → Pr R m a x := fun a x h => ⟨st, hmem, prS_of_same hf hmA h⟩
  have hda : ∀ f ∈ st'.frames, ∀ d ∈ f.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests :=
    fun f hf' d hd => ⟨f, by rw [← hf]; exact hf', hd⟩
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hf, hh]
    refine sh_congr (store := m.store) st.frames st.holding ?_ (hinv.sh st hmem)
    intro g hg x ho
    exact same g.act x ⟨st, hmem, g, hg, rfl, Or.inl ho⟩
  have wr' : WRs R m₂.store st' := by
    refine (hinv.wr st hmem).congr hf hmA fun g x waits => ?_
    obtain ⟨_, rest, hfr', _⟩ := id waits
    exact same g.act x ⟨st, hmem, g, by rw [hfr']; exact List.mem_cons_self, rfl, Or.inr waits⟩
  have wl' : WLs R st' := by
    obtain ⟨w1, w2⟩ := hinv.wl st hmem
    refine ⟨fun ids next g rest hmode hfr => w1 ids next g rest (hmJ ids next hmode) (hf.symm.trans hfr), ?_⟩
    intro o hd seen next g rest hmode hfr
    obtain ⟨seen₀, hm'⟩ := hmA o hd seen next hmode
    exact w2 o hd seen₀ next g rest hm' (hf.symm.trans hfr)
  have pn' : PNs R st' := by
    intro g rest hfr p w hit x hroot fn j b hn hb
    rcases hpend _ hit with hold | hnew
    · exact hinv.pn st hmem g rest (hf.symm.trans hfr) p w hold x hroot fn j b hn hb
    · exact absurd hroot (hnew p w rfl g.act x)
  exact set_inv hinv hmem hs hid same hprS hda sh' wr' wl' pn'

/-- A frame moved to another point of the same activation saves the destinations it saved. -/
theorem da_repoint {g : Frame P} {pt : P} {rest : List (Frame P)} {st st' : Strand P}
    (hfr : st.frames = g :: rest) (hfr' : st'.frames = { g with point := pt } :: rest) :
    ∀ f ∈ st'.frames, ∀ d ∈ f.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests := by
  intro f hf d hd
  rw [hfr'] at hf
  rcases List.mem_cons.mp hf with hf1 | hr
  · rw [hf1] at hd
    exact ⟨g, by rw [hfr]; exact List.mem_cons_self, hd⟩
  · exact ⟨f, by rw [hfr]; exact List.mem_cons_of_mem _ hr, hd⟩

/-- A head frame replaced by one saving the same destinations saves no new destination. -/
theorem da_head {g g' : Frame P} {rest : List (Frame P)} {st st' : Strand P}
    (hfr : st.frames = g :: rest) (hfr' : st'.frames = g' :: rest) (hd : g'.dests = g.dests) :
    ∀ f ∈ st'.frames, ∀ d ∈ f.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests := by
  intro f hf d hdd
  rw [hfr'] at hf
  rcases List.mem_cons.mp hf with hf1 | hr
  · rw [hf1, hd] at hdd
    exact ⟨g, by rw [hfr]; exact List.mem_cons_self, hdd⟩
  · exact ⟨f, by rw [hfr]; exact List.mem_cons_of_mem _ hr, hdd⟩

omit [DecidableEq Ty] in
/-- A node whose last event begins a statement is in a body with atomic events. -/
theorem hasAtomic_of_begin {b : Body Ty} {j : Nat} {node : Node Ty} {x : String} {h : RPlace Ty}
    {gd : AtomicHead Ty} (hn : b.nodes[j]? = some node)
    (hl : node.evs.getLast? = some (Ev.atomicBegin x h gd)) : b.hasAtomic = true := by
  unfold Body.hasAtomic
  exact List.any_eq_true.mpr ⟨node, List.mem_of_getElem? hn,
    List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? hl, rfl⟩⟩

/-- A strand that redirects nothing reaches no redirection. -/
theorem reach_redirect_nil (st : Strand P) (h : st.redirect = []) : st.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact h

end Hold
end Kernel
