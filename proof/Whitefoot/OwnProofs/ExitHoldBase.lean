import Whitefoot.OwnProofs.ExitPr
import Whitefoot.OwnProofs.ExitActs
import Whitefoot.OwnProofs.ExitExclusive
import Whitefoot.OwnProofs.ExitControls

/-!
# The invariant of atomic statements' holding (#1584)

`HoldInv R m` collects what the proof of `AtomicStackHolds` keeps along a run:

* `sh`: every strand's frames hold what `stackHolding` reads, in the store now;
* `wr`: the binding of the statement a strand waits to take effect for already
  references the statement's object;
* `wl`: the labels at the nodes a waiting strand goes on at;
* `pn`: no place a strand owes a release of is the binding of an atomic statement;
* `da`: no destination a frame saves is the binding of an open or awaited statement.

This file also proves the lemmas that every step shares: the roots of open and
awaited statements hold references (`Pr.ref`), a replaced strand leaves the
others' facts (`inv_set`), and an edge out of a node that begins and ends no
statement keeps the label (`label_edge`).
-/

namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-! ## The invariant -/

/-- The binding `x` of activation `a` is open in a frame of the strand, or awaited. -/
def PrS (R : Realized C P Ty) (y : Strand P) (a : ActId) (x : String) : Prop :=
  ∃ g ∈ y.frames, g.act = a ∧ (OpenAt R g x ∨ Wt R y g x)

theorem pr_iff {a : ActId} {x : String} : Pr R m a x ↔ ∃ y ∈ m.strands, PrS R y a x := Iff.rfl

/-- A strand waiting at a statement's begin: the binding already references the object. -/
def WRs (R : Realized C P Ty) (store : Store) (y : Strand P) : Prop :=
  ∀ o hd seen next g rest, y.mode = .atomic o hd seen next → y.frames = g :: rest →
    ∀ x, BeginAt R g x → store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩)

/-- The labels at the nodes a waiting strand goes on at: a join keeps the label of
its node, and the begin of a statement leaves a node closed on entry and goes on
at a node where the statement is open. -/
def WLs (R : Realized C P Ty) (y : Strand P) : Prop :=
  (∀ ids next g rest, y.mode = .joining ids [] next → y.frames = g :: rest →
    ∀ fn j k b, R.nodeOf g.point = some (fn, j) → R.nodeOf next = some (fn, k) → R.prog[fn]? = some b →
      b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id) ∧
  (∀ o hd seen next g rest, y.mode = .atomic o hd seen next → y.frames = g :: rest →
    ∀ fn j k b x, R.nodeOf g.point = some (fn, j) → R.nodeOf next = some (fn, k) → R.prog[fn]? = some b →
      b.hasAtomic = true → BeginAt R g x →
      (b.opensOnEntry[j]?).bind id = some none ∧ (b.opensOnEntry[k]?).bind id = some (some x))

/-- A release a strand owes is no release of a binding of the frame's body that an
atomic statement binds. -/
def PNs (R : Realized C P Ty) (y : Strand P) : Prop :=
  ∀ g rest, y.frames = g :: rest → ∀ p w, Pending.release p w ∈ y.pending →
    ∀ x, p.root = .binding g.act x → ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      x ∉ b.atomicBinders

structure HoldInv (R : Realized C P Ty) (m : Machine P) : Prop where
  sh : ∀ y ∈ m.strands, stackHolding R m.store y.frames y.holding
  wr : ∀ y ∈ m.strands, WRs R m.store y
  wl : ∀ y ∈ m.strands, WLs R y
  pn : ∀ y ∈ m.strands, PNs R y
  da : ∀ y ∈ m.strands, ∀ f ∈ y.frames, ∀ d ∈ f.dests, d.path = [] →
    ∀ a x, Pr R m a x → d.root ≠ .binding a x

/-! ## The stack of a strand -/

/-- The roots of the statements open in a stack's frames reference the held object. -/
theorem sh_open_root {store : Store} :
    ∀ (fs : List (Frame P)) (objs : List ObjId), stackHolding R store fs objs →
      ∀ g ∈ fs, ∀ x, OpenAt R g x →
        ∃ o, store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩)
  | [], _, _, g, hg, _, _ => by cases hg
  | f :: rest, objs, h, g, hg, x, hopen => by
    obtain ⟨fn, j, b, h1, h2⟩ := sh_node h
    rcases List.mem_cons.mp hg with hgf | hg'
    · subst hgf
      obtain ⟨fn', j', b', h1', h2', ha, hl⟩ := hopen
      rw [h1] at h1'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
      rw [h2] at h2'
      obtain rfl := Option.some.inj h2'
      obtain ⟨o, _, hroot, _⟩ := (sh_cons_open h1 h2 ha hl).mp h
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
            obtain ⟨o, _, _, hrest⟩ := (sh_cons_open h1 h2 ha hl).mp h
            exact sh_open_root rest [] hrest g hg' x hopen

/-- A binding open or awaited at a machine of the invariant references an object's state. -/
theorem pr_ref (hinv : HoldInv R m) {a : ActId} {x : String} (h : Pr R m a x) :
    ∃ o, m.store.root? (.binding a x) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨y, hy, g, hg, rfl, hp⟩ := h
  rcases hp with ho | ⟨⟨o, hd, seen, next, hm⟩, rest, hfr, hb⟩
  · exact sh_open_root y.frames y.holding (hinv.sh y hy) g hg x ho
  · exact ⟨o, hinv.wr y hy o hd seen next g rest hm hfr x hb⟩

/-- The frame of an open or awaited binding is the frame of its activation. -/
theorem pr_frame (reach : R.Reached m) {a : ActId} {x : String} (h : Pr R m a x) {y : Strand P}
    (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) (hact : g.act = a) :
    OpenAt R g x ∨ Wt R y g x := by
  obtain ⟨y0, hy0, g0, hg0, rfl, hp⟩ := h
  obtain ⟨e1, e2⟩ := ExitActs.frames_unique reach hy0 hy hg0 hg hact.symm
  subst e1
  subst e2
  exact hp

/-! ## Labels along an edge -/

theorem closed_of_form {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.atomicsClosed = true := by
  have fm := Guards.atomicsFormed_of_form hf hb
  simp only [Body.atomicsFormed, Bool.and_eq_true] at fm
  exact fm.1.2

theorem edges_of_form {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty}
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

/-- Replacing a strand, and perhaps adding strands, where the roots of open and awaited
bindings keep what they hold, keeps what `HoldInv` says of the stacks, begin roots,
labels and releases of the others, and takes what the new strands' own facts say. -/
theorem inv_set {m' : Machine P} {st st' : Strand P} {extra : List (Strand P)}
    (hinv : HoldInv R m) (hs : m'.strands = setL (m.strands ++ extra) st') (hid : st'.id = st.id)
    (hst : st ∈ m.strands)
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
    · intro o hd seen next g rest hm hfr x hb
      have pr : Pr R m g.act x :=
        ⟨y, hy', g, by rw [hfr]; exact List.mem_cons_self, rfl, Or.inr ⟨⟨o, hd, seen, next, hm⟩, rest, hfr, hb⟩⟩
      exact Eq.trans (same g.act x pr : m'.store.root? (.binding g.act x) = m.store.root? (.binding g.act x))
        (hinv.wr y hy' o hd seen next g rest hm hfr x hb)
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

end Hold
end Kernel
