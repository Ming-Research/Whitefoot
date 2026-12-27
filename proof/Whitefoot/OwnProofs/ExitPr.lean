import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.ExitControls
import Whitefoot.OwnProofs.ExitGuards

/-!
# The roots of atomic statements' bindings that hold references (#1584)

A frame is *open at* a binding `x` when the label of its node names `x` as the
statement open on entry; a strand waits *at the begin of* the statement
that binds `x` while its frame is at a node whose last event begins it and its
mode is atomic. In both cases the binding of the frame's activation holds a
reference to the statement's object (`Pr`). This file defines these and the
combinators over `stackHolding` the proof reads: the label a frame has is what
`stackHolding` reads, and a frame moved along an edge with the same label, a
frame pushed at the entry of a function, a frame popped and the beginning
and end of a statement move `stackHolding` the way they move the stack.
-/

namespace Kernel
namespace Pr

open BinderSet ExitFacts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-! ## Where a frame is -/

/-- The frame is at a node of a body with atomic events whose label names the open
statement. -/
def OpenAt (R : Realized C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.hasAtomic = true ∧
    (b.opensOnEntry[j]?).bind id = some (some x)

/-- The frame is at a node whose last event begins the statement that binds `x`. -/
def BeginAt (R : Realized C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b node, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    ∃ (h : RPlace Ty) (gd : List (RPlace Ty)), node.evs.getLast? = some (Ev.atomicBegin x h gd)

/-- The strand waits at the begin of the statement that binds `x`, with its frame `g`. -/
def Wt (R : Realized C P Ty) (y : Strand P) (g : Frame P) (x : String) : Prop :=
  (∃ o h seen next, y.mode = .atomic o h seen next) ∧ ∃ rest, y.frames = g :: rest ∧ BeginAt R g x

/-- The binding `x` of activation `a` is open in a frame of a strand, or its statement
is awaited by one. -/
def Pr (R : Realized C P Ty) (m : Machine P) (a : ActId) (x : String) : Prop :=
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
/-- The binding a frame is open at is a binder of its body. -/
theorem OpenAt.binder {g : Frame P} {x : String} (h : OpenAt R g x) :
    ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
  obtain ⟨fn, j, b, h1, h2, _, h4⟩ := h
  exact ⟨fn, j, b, h1, h2, label_binder j (label_lt h4) x h4⟩

omit [Code C P] [DecidableEq Ty] in
theorem BeginAt.binder {g : Frame P} {x : String} (h : BeginAt R g x) :
    ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
  obtain ⟨fn, j, b, node, h1, h2, h3, hh, gd, hl⟩ := h
  refine ⟨fn, j, b, h1, h2, ?_⟩
  unfold Body.atomicBinders
  exact List.mem_flatMap.mpr ⟨node, List.mem_of_getElem? h3,
    List.mem_filterMap.mpr ⟨Ev.atomicBegin x hh gd, Ev.mem_of_getLast? hl, rfl⟩⟩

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
theorem sh_node {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    (h : stackHolding R store (f :: rest) objs) :
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b := by
  simp only [stackHolding] at h
  obtain ⟨fn, j, b, h1, h2, _⟩ := h
  exact ⟨fn, j, b, h1, h2⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body without atomic events passes what is held down. -/
theorem sh_cons_plain {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b)
    (ha : b.hasAtomic = false) :
    stackHolding R store (f :: rest) objs ↔ stackHolding R store rest objs := by
  simp only [stackHolding]
  constructor
  · rintro ⟨fn', j', b', h1', h2', h3⟩
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    simpa [ha] using h3
  · intro h
    exact ⟨fn, j, b, h1, h2, by simpa [ha] using h⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body with atomic events that no statement is open at passes what is
held down. -/
theorem sh_cons_closed {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b)
    (ha : b.hasAtomic = true) (hl : (b.opensOnEntry[j]?).bind id = some none) :
    stackHolding R store (f :: rest) objs ↔ stackHolding R store rest objs := by
  simp only [stackHolding]
  constructor
  · rintro ⟨fn', j', b', h1', h2', h3⟩
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    rw [ite_eq_left ha, hl] at h3
    exact h3
  · intro h
    refine ⟨fn, j, b, h1, h2, ?_⟩
    rw [ite_eq_left ha, hl]
    exact h

omit [Code C P] [DecidableEq Ty] in
/-- A frame in a body with atomic events at a node a statement is open at holds the
statement's object, which its binding references. -/
theorem sh_cons_open {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} {x : String} (h1 : R.nodeOf f.point = some (fn, j))
    (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hl : (b.opensOnEntry[j]?).bind id = some (some x)) :
    stackHolding R store (f :: rest) objs ↔ ∃ o, objs = [o] ∧
      store.root? (.binding f.act x) = some (.ref ⟨.state o, []⟩) ∧ stackHolding R store rest [] := by
  simp only [stackHolding]
  constructor
  · rintro ⟨fn', j', b', h1', h2', h3⟩
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    rw [ite_eq_left ha, hl] at h3
    exact h3
  · intro h
    refine ⟨fn, j, b, h1, h2, ?_⟩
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
  obtain ⟨fn', j', b', h1', h2', h3⟩ := h
  rw [h1] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
  rw [h2] at h2'
  obtain rfl := Option.some.inj h2'
  rw [ite_eq_left ha, hl] at h3
  exact h3

omit [Code C P] [DecidableEq Ty] in
/-- The root a statement's binding holds does not matter to the frames below. -/
theorem sh_congr {store store' : Store} :
    ∀ (fs : List (Frame P)) (objs : List ObjId),
      (∀ g ∈ fs, ∀ x, OpenAt R g x →
        store'.root? (Root.binding g.act x) = store.root? (Root.binding g.act x)) →
      stackHolding R store fs objs → stackHolding R store' fs objs
  | [], objs, _, h => h
  | f :: rest, objs, hs, h => by
    obtain ⟨fn, j, b, h1, h2⟩ := sh_node h
    have hrest : ∀ g ∈ rest, ∀ x, OpenAt R g x →
        store'.root? (Root.binding g.act x) = store.root? (Root.binding g.act x) :=
      fun g hg => hs g (List.mem_cons_of_mem _ hg)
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
          obtain ⟨o, hobj, hroot, hrest'⟩ := h
          refine ⟨o, hobj, ?_, sh_congr rest [] hrest hrest'⟩
          rw [hs f List.mem_cons_self x ⟨fn, j, b, h1, h2, ha, hl⟩]
          exact hroot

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
  obtain ⟨fn, j, b, h1, h2⟩ := sh_node h
  cases ha : b.hasAtomic with
  | false => exact (sh_cons_plain h1 h2 ha).mp h
  | true =>
    cases hl : (b.opensOnEntry[j]?).bind id with
    | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
    | some l =>
      cases l with
      | none => exact (sh_cons_closed h1 h2 ha hl).mp h
      | some x => exact absurd ⟨fn, j, b, h1, h2, ha, hl⟩ (hno x)

omit [Code C P] [DecidableEq Ty] in
/-- A frame pushed at the first node of a function closes no statement and holds none. -/
theorem sh_push {store : Store} {c f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn : Nat} {b : Body Ty} (hc : R.nodeOf c.point = some (fn, 0)) (hb : R.prog[fn]? = some b)
    (h : stackHolding R store (f :: rest) objs) : stackHolding R store (c :: f :: rest) objs := by
  cases ha : b.hasAtomic with
  | false =>
    rw [sh_cons_plain hc hb ha]
    exact h
  | true =>
    exact (sh_cons_closed hc hb ha (Body.label_zero b (hasAtomic_pos ha))).mpr h

omit [Code C P] [DecidableEq Ty] in
/-- The end of a statement leaves the strand holding nothing and the frame at
a node that is open at none. -/
theorem sh_end {store : Store} {f f' : Frame P} {rest : List (Frame P)} {o : ObjId} {x : String}
    {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hlab : (b.opensOnEntry[j]?).bind id = some (some x))
    (hlab' : (b.opensOnEntry[k]?).bind id = some none)
    (h : stackHolding R store (f :: rest) [o]) : stackHolding R store (f' :: rest) [] := by
  obtain ⟨o', _, _, hrest⟩ := (sh_cons_open h1 h2 ha hlab).mp h
  exact (sh_cons_closed h1' h2 ha hlab').mpr hrest

omit [Code C P] [DecidableEq Ty] in
/-- The statement takes effect: the frame moves to a node open at the statement and the
strand holds its object. -/
theorem sh_take {store : Store} {f f' : Frame P} {rest : List (Frame P)} {o : ObjId} {x : String}
    {fn j k : Nat} {b : Body Ty} (h1 : R.nodeOf f.point = some (fn, j))
    (h1' : R.nodeOf f'.point = some (fn, k)) (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true)
    (hlab : (b.opensOnEntry[j]?).bind id = some none)
    (hlab' : (b.opensOnEntry[k]?).bind id = some (some x)) (hact : f'.act = f.act)
    (hroot : store.root? (.binding f.act x) = some (.ref ⟨.state o, []⟩))
    (h : stackHolding R store (f :: rest) []) : stackHolding R store (f' :: rest) [o] := by
  have h' := (sh_cons_closed h1 h2 ha hlab).mp h
  refine (sh_cons_open h1' h2 ha hlab').mpr ⟨o, rfl, ?_, h'⟩
  rw [hact]
  exact hroot

end Pr
end Kernel
