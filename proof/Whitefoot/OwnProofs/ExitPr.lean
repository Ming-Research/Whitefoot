module

public import Whitefoot.OwnProofs.ExitBinderSet
public import Whitefoot.OwnProofs.ExitControls
public import Whitefoot.OwnProofs.ExitGuards

/-!
# The roots of atomic statements' bindings that hold references (#1584)

A frame is *open at* a binding `x` when the label of its node names a statement open
on entry that `x` is a binding of; a strand waits *at the begin of* the statement
that binds `x` while its frame is at a node whose last event begins it and its
mode is atomic. In both cases the binding of the frame's activation holds a
reference to an object of the statement (`Pr`). This file defines these and the
combinators over `stackHolding` the proof reads: the label a frame has is what
`stackHolding` reads, and a frame moved along an edge with the same label, a
frame pushed at the entry of a function, a frame popped and the beginning
and end of a statement move `stackHolding` the way they move the stack.
-/

@[expose] public section


namespace Kernel
namespace Pr

open BinderSet ExitFacts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-! ## Where a frame is -/

/-- The frame is at a node of a body with atomic events whose label names the open
statement, which has the binding `x`. -/
def OpenAt (R : SeqRun C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.hasAtomic = true ∧
    ∃ t, (b.opensOnEntry[j]?).bind id = some (some t) ∧ x ∈ b.statementBinders t

/-- The frame is at a node whose last event begins the statement that binds `x`. -/
def BeginAt (R : SeqRun C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b node, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    ∃ e, node.evs.getLast? = some e ∧ x ∈ e.begun

/-- The frame is at a node whose last event begins the statement whose target `x` binds. -/
def BeginTarget (R : SeqRun C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b node, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    ∃ (h : RPlace Ty) (gd : AtomicHead Ty), node.evs.getLast? = some (Ev.atomicBegin x h gd)

/-- The strand waits at the begin of the statement that binds `x`, with its frame `g`. -/
def Wt (R : SeqRun C P Ty) (y : Strand P) (g : Frame P) (x : String) : Prop :=
  (∃ o h seen next, y.mode = .atomic o h seen next) ∧ ∃ rest, y.frames = g :: rest ∧ BeginAt R g x

/-- The binding `x` of activation `a` is open in a frame of a strand, or its statement
is awaited by one. -/
def Pr (R : SeqRun C P Ty) (m : Machine P) (a : ActId) (x : String) : Prop :=
  ∃ y ∈ m.strands, ∃ g ∈ y.frames, g.act = a ∧ (OpenAt R g x ∨ Wt R y g x)

omit [DecidableEq Ty] in
theorem label_lt {b : Body Ty} {j : Nat} {l : Option String}
    (h : (b.opensOnEntry[j]?).bind id = some l) : j < b.nodes.length := by
  by_cases hj : j < b.nodes.length
  · exact hj
  · have hlen : b.opensOnEntry.length = b.nodes.length := by
      rw [Body.opensOnEntry_eq]
      exact Body.labelsUpTo_length b _
    have hn : b.opensOnEntry[j]? = none := List.getElem?_eq_none (by omega)
    rw [hn] at h
    simp at h

omit [DecidableEq Ty] in
theorem hasAtomic_pos {b : Body Ty} (h : b.hasAtomic = true) : 0 < b.nodes.length := by
  unfold Body.hasAtomic at h
  obtain ⟨n, hn, _⟩ := List.any_eq_true.mp h
  exact List.length_pos_of_mem hn

omit [Code C P] [DecidableEq Ty] in
theorem BeginTarget.begins {g : Frame P} {x : String} (h : BeginTarget R g x) : BeginAt R g x := by
  obtain ⟨fn, j, b, node, h1, h2, h3, p, gd, last⟩ := h
  exact ⟨fn, j, b, node, h1, h2, h3, _, last, Ev.target_begun x p gd⟩

omit [Code C P] [DecidableEq Ty] in
/-- A binding of the statement a frame at a node begins is one the node's last
event names. -/
theorem beginAt_mem {g : Frame P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {x' : String} {e : Ev Ty}
    (hg : R.nodeOf g.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hlast : node.evs.getLast? = some e) (hB : BeginAt R g x') : x' ∈ e.begun := by
  obtain ⟨fn2, j2, b2, node2, hn2, hb2, hnd2, e2, hl2, mem⟩ := hB
  have e3 : (fn, j) = (fn2, j2) := Option.some.inj (hg.symm.trans hn2)
  have efn : fn = fn2 := (Prod.mk.inj e3).1
  have ej : j = j2 := (Prod.mk.inj e3).2
  rw [← efn] at hb2
  have eb : b = b2 := Option.some.inj (hb.symm.trans hb2)
  rw [← eb, ← ej] at hnd2
  have en : node = node2 := Option.some.inj (hn.symm.trans hnd2)
  rw [← en] at hl2
  rw [Option.some.inj (hlast.symm.trans hl2)]
  exact mem

omit [Code C P] [DecidableEq Ty] in
/-- The binding a frame is open at is a binder of its body. -/
theorem OpenAt.binder {g : Frame P} {x : String} (h : OpenAt R g x) :
    ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
  obtain ⟨fn, j, b, h1, h2, _, t, h4, mem⟩ := h
  exact ⟨fn, j, b, h1, h2, Body.statementBinders_atomic (label_binder j (label_lt h4) t h4) mem⟩

omit [Code C P] [DecidableEq Ty] in
theorem BeginAt.binder {g : Frame P} {x : String} (h : BeginAt R g x) :
    ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
  obtain ⟨fn, j, b, node, h1, h2, h3, e, hl, mem⟩ := h
  exact ⟨fn, j, b, h1, h2, Body.mem_atomicBinders.mpr
    ⟨node, List.mem_of_getElem? h3, e, Ev.mem_of_getLast? hl, mem⟩⟩

omit [Code C P] [DecidableEq Ty] in
/-- A protected binding's root is the root of an atomic statement's binding. -/
theorem Pr.br {m : Machine P} {a : ActId} {x : String} (h : Pr R m a x) :
    BR R m (Root.binding a x) := by
  obtain ⟨y, hy, g, hg, rfl, hp⟩ := h
  rcases hp with ho | ⟨_, rest, hfr, hb⟩
  · obtain ⟨fn, j, b, h1, h2, h3⟩ := ho.binder
    exact ⟨g, b, x, ⟨y, hy, hg, fn, j, h1, h2, h3⟩, rfl⟩
  · obtain ⟨fn, j, b, h1, h2, h3⟩ := hb.binder
    exact ⟨g, b, x, ⟨y, hy, hg, fn, j, h1, h2, h3⟩, rfl⟩

/-! ## What `stackHolding` reads of a frame -/

omit [Code C P] [DecidableEq Ty] in
/-- A frame of a stack is at a point of a library body, which has no node, or
at a node of a body. -/
theorem sh_node {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    (h : stackHolding R store (f :: rest) objs) :
    R.nodeOf f.point = none ∨ ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b := by
  simp only [stackHolding] at h
  rcases h with ⟨absent, _⟩ | ⟨fn, j, b, h1, h2, _⟩
  · exact .inl absent
  · exact .inr ⟨fn, j, b, h1, h2⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame of a library body passes what is held down. -/
theorem sh_cons_library {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    (absent : R.nodeOf f.point = none) :
    stackHolding R store (f :: rest) objs ↔ stackHolding R store rest objs := by
  simp only [stackHolding]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, _, h1, _⟩)
    · exact h
    · exact nomatch absent.symm.trans h1
  · exact fun h => .inl ⟨absent, h⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame of a library body is open at no statement. -/
theorem OpenAt.not_library {g : Frame P} {x : String} (h : OpenAt R g x) : R.nodeOf g.point ≠ none := by
  obtain ⟨_, _, _, point, _⟩ := h
  intro absent
  exact nomatch absent.symm.trans point

omit [Code C P] [DecidableEq Ty] in
/-- Nor does it begin one. -/
theorem BeginAt.not_library {g : Frame P} {x : String} (h : BeginAt R g x) : R.nodeOf g.point ≠ none := by
  obtain ⟨_, _, _, _, point, _⟩ := h
  intro absent
  exact nomatch absent.symm.trans point

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body without atomic events passes what is held down. -/
theorem sh_cons_plain {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b)
    (ha : b.hasAtomic = false) :
    stackHolding R store (f :: rest) objs ↔ stackHolding R store rest objs := by
  simp only [stackHolding]
  constructor
  · rintro (⟨absent, _⟩ | ⟨fn', j', b', h1', h2', h3⟩)
    · exact nomatch absent.symm.trans h1
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    simpa [ha] using h3
  · intro h
    exact .inr ⟨fn, j, b, h1, h2, by simpa [ha] using h⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body with atomic events that no statement is open at passes what is
held down. -/
theorem sh_cons_closed {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b)
    (ha : b.hasAtomic = true) (hl : (b.opensOnEntry[j]?).bind id = some none) :
    stackHolding R store (f :: rest) objs ↔ stackHolding R store rest objs := by
  simp only [stackHolding]
  constructor
  · rintro (⟨absent, _⟩ | ⟨fn', j', b', h1', h2', h3⟩)
    · exact nomatch absent.symm.trans h1
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    rw [ite_eq_left ha, hl] at h3
    exact h3
  · intro h
    refine .inr ⟨fn, j, b, h1, h2, ?_⟩
    rw [ite_eq_left ha, hl]
    exact h

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body with atomic events at a node a statement is open at holds the
statement's objects, which its bindings reference. -/
theorem sh_cons_open {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} {x : String} (h1 : R.nodeOf f.point = some (fn, j))
    (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hl : (b.opensOnEntry[j]?).bind id = some (some x)) :
    stackHolding R store (f :: rest) objs ↔
      NamesAll store f.act x (b.statementBinders x) objs ∧ stackHolding R store rest [] := by
  simp only [stackHolding]
  constructor
  · rintro (⟨absent, _⟩ | ⟨fn', j', b', h1', h2', h3⟩)
    · exact nomatch absent.symm.trans h1
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    rw [ite_eq_left ha, hl] at h3
    exact h3
  · intro h
    refine .inr ⟨fn, j, b, h1, h2, ?_⟩
    rw [ite_eq_left ha, hl]
    exact h

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body with atomic events at a node with no label holds nothing true. -/
theorem sh_cons_unlabelled {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b)
    (ha : b.hasAtomic = true) (hl : (b.opensOnEntry[j]?).bind id = none) :
    ¬ stackHolding R store (f :: rest) objs := by
  intro h
  simp only [stackHolding] at h
  rcases h with ⟨absent, _⟩ | ⟨fn', j', b', h1', h2', h3⟩
  · exact nomatch absent.symm.trans h1
  rw [h1] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
  rw [h2] at h2'
  obtain rfl := Option.some.inj h2'
  rw [ite_eq_left ha, hl] at h3
  exact h3

/-- Bindings that hold what they held name what they named. -/
theorem _root_.Kernel.ExitFacts.NamesAll.congr {store store' : Store} {act : ActId} {x : String} {ys : List String}
    {objs : List ObjId} (h : NamesAll store act x ys objs) (here : x ∈ ys)
    (same : ∀ y ∈ ys, store'.root? (.binding act y) = store.root? (.binding act y)) :
    NamesAll store' act x ys objs := by
  refine ⟨?_, fun y hy => ?_, fun o ho => ?_⟩
  · obtain ⟨o, first, root⟩ := h.target
    exact ⟨o, first, (same x here).trans root⟩
  · obtain ⟨o, ho, root⟩ := h.each y hy
    exact ⟨o, ho, (same y hy).trans root⟩
  · obtain ⟨y, hy, root⟩ := h.all o ho
    exact ⟨y, hy, (same y hy).trans root⟩

omit [Code C P] [DecidableEq Ty] in
/-- The root a statement's binding holds does not matter to the frames below. -/
theorem sh_congr {store store' : Store} :
    ∀ (fs : List (Frame P)) (objs : List ObjId),
      (∀ g ∈ fs, ∀ x, OpenAt R g x →
        store'.root? (Root.binding g.act x) = store.root? (Root.binding g.act x)) →
      stackHolding R store fs objs → stackHolding R store' fs objs
  | [], objs, _, h => h
  | f :: rest, objs, hs, h => by
    have hrest : ∀ g ∈ rest, ∀ x, OpenAt R g x →
        store'.root? (Root.binding g.act x) = store.root? (Root.binding g.act x) :=
      fun g hg => hs g (List.mem_cons_of_mem _ hg)
    rcases sh_node h with absent | ⟨fn, j, b, h1, h2⟩
    · exact (sh_cons_library absent).mpr (sh_congr rest objs hrest ((sh_cons_library absent).mp h))
    cases ha : b.hasAtomic with
    | false =>
      rw [sh_cons_plain h1 h2 ha] at h ⊢
      exact sh_congr rest objs hrest h
    | true =>
      cases hl : (b.opensOnEntry[j]?).bind id with
      | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
      | some l =>
        cases l with
        | none =>
          rw [sh_cons_closed h1 h2 ha hl] at h ⊢
          exact sh_congr rest objs hrest h
        | some x =>
          rw [sh_cons_open h1 h2 ha hl] at h ⊢
          exact ⟨h.1.congr (b.target_binder x) fun y hy => hs f List.mem_cons_self y ⟨fn, j, b, h1, h2, ha, x, hl, hy⟩,
            sh_congr rest [] hrest h.2⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame moved along an edge to a node with the same label keeps its
place in the stack. -/
theorem sh_repoint {store : Store} {f f' : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (h2 : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (hact : f'.act = f.act)
    (h : stackHolding R store (f :: rest) objs) : stackHolding R store (f' :: rest) objs := by
  cases ha : b.hasAtomic with
  | false =>
    rw [sh_cons_plain h1 h2 ha] at h
    rw [sh_cons_plain h1' h2 ha]
    exact h
  | true =>
    cases hl : (b.opensOnEntry[j]?).bind id with
    | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
    | some l =>
      have hl' : (b.opensOnEntry[k]?).bind id = some l := (hlab ha).trans hl
      cases l with
      | none =>
        rw [sh_cons_closed h1 h2 ha hl] at h
        rw [sh_cons_closed h1' h2 ha hl']
        exact h
      | some x =>
        rw [sh_cons_open h1 h2 ha hl] at h
        rw [sh_cons_open h1' h2 ha hl', hact]
        exact h

omit [Code C P] [DecidableEq Ty] in
/-- A frame that is open at no statement passes what is held down. -/
theorem sh_pop {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    (h : stackHolding R store (f :: rest) objs) (hno : ∀ x, ¬ OpenAt R f x) :
    stackHolding R store rest objs := by
  rcases sh_node h with absent | ⟨fn, j, b, h1, h2⟩
  · exact (sh_cons_library absent).mp h
  cases ha : b.hasAtomic with
  | false => exact (sh_cons_plain h1 h2 ha).mp h
  | true =>
    cases hl : (b.opensOnEntry[j]?).bind id with
    | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
    | some l =>
      cases l with
      | none => exact (sh_cons_closed h1 h2 ha hl).mp h
      | some x => exact absurd ⟨fn, j, b, h1, h2, ha, x, hl, b.target_binder x⟩ (hno x)

omit [Code C P] [DecidableEq Ty] in
/-- A frame pushed at the first node of a function closes no statement and holds none. -/
theorem sh_enter {store : Store} {c : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn : Nat} {b : Body Ty} (hc : R.nodeOf c.point = some (fn, 0)) (hb : R.prog[fn]? = some b)
    (h : stackHolding R store rest objs) : stackHolding R store (c :: rest) objs := by
  cases ha : b.hasAtomic with
  | false =>
    rw [sh_cons_plain hc hb ha]
    exact h
  | true =>
    exact (sh_cons_closed hc hb ha (Body.label_zero b (hasAtomic_pos ha))).mpr h

omit [Code C P] [DecidableEq Ty] in
/-- The end of a statement leaves the strand holding nothing and the frame at
a node that is open at none. -/
theorem sh_end {store : Store} {f f' : Frame P} {rest : List (Frame P)} {objs : List ObjId} {x : String}
    {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hlab : (b.opensOnEntry[j]?).bind id = some (some x))
    (hlab' : (b.opensOnEntry[k]?).bind id = some none)
    (h : stackHolding R store (f :: rest) objs) : stackHolding R store (f' :: rest) [] :=
  (sh_cons_closed h1' h2 ha hlab').mpr ((sh_cons_open h1 h2 ha hlab).mp h).2

omit [Code C P] [DecidableEq Ty] in
/-- The statement takes effect: the frame moves to a node open at the statement and the
strand holds its objects. -/
theorem sh_take {store : Store} {f f' : Frame P} {rest : List (Frame P)} {objs : List ObjId} {x : String}
    {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hlab : (b.opensOnEntry[j]?).bind id = some none)
    (hlab' : (b.opensOnEntry[k]?).bind id = some (some x)) (hact : f'.act = f.act)
    (named : NamesAll store f.act x (b.statementBinders x) objs)
    (h : stackHolding R store (f :: rest) []) : stackHolding R store (f' :: rest) objs :=
  (sh_cons_open h1' h2 ha hlab').mpr ⟨by rw [hact]; exact named, (sh_cons_closed h1 h2 ha hlab).mp h⟩

end Pr
end Kernel
