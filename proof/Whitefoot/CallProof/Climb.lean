module

public import Whitefoot.CallProof.Named
public import Whitefoot.CallProof.Standing
public import Whitefoot.CallProof.RowApart

/-!
# No code begun from an activation names what its arguments step through [EFF-5]

The path passed for a reference argument steps through storages that the
parameter refers strictly inside of (`Passing`). A storage of a binding that
it steps through is of an activation the caller could name, so of one that was
there before the call (`held_old`): no activation begun from the callee
owns it. A write of such an activation that names the storage is under a
reference parameter, so its caller shows a write that names it too, and so on
up to the callee itself, whose covers are apart (`Setting.spared`).
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Joins RowComparison
open StrandLocal (covers_root)

variable {T K C P : Type}

/-! ## Where the storages a reference reaches lie -/

theorem reach_root {x : Sel} {ok : Root → Prop} (h : x.RootsIn ok) {z : Place} (hz : z ∈ x.reach) : ok z.root := by
  cases x with
  | one p => exact h.1 z hz
  | elems b es =>
    simp only [Sel.reach] at hz
    split at hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact h.1 z hz
      · rw [List.mem_singleton.mp hz]
        exact h.2 b rfl
    · exact h.1 z hz

/-- The root of a storage is one of those of what lies strictly inside it. -/
theorem inside_root {u : Sel} {w : Place} (h : Inside u w) {ok : Root → Prop} (r : u.RootsIn ok) : ok w.root := by
  cases u with
  | one q =>
    have same := covers_root (h.1 q List.mem_cons_self).1
    rw [← same]
    exact r.1 q List.mem_cons_self
  | elems b es =>
    have same : b.root = w.root := covers_root h.2
    rw [← same]
    exact r.2 b rfl

section
variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

/-- What a location selects outside frozen storage lies under the roots of what its known prefix
starts at. -/
theorem select_roots {l : Loc T} {x : Sel} (held : l.heldAt tc val st act targets = true)
    (target : l.targetHeld tc val st act targets = true) (sel : l.select tc val st act targets = some x) :
    ∃ v, rootSel st act l.known.root = some v ∧ ∀ ok : Root → Prop, v.RootsIn ok →
      x.RootsIn (fun R => R.isFrozen = false → ok R) := by
  obtain ⟨y, sy, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel 0)
  obtain ⟨_, v, hv, steps⟩ := steps_of_stands sy
  have same : v = y := Option.some.inj steps
  subst same
  exact ⟨v, hv, fun _ r => roots_under enc (roots_imp r fun _ h _ => h) (fun _ h => by cases h)⟩

/-- A path that reaches a storage starts at a root that selects places of the
storage's root. -/
theorem reaches_root {o : OverlapAt T} {a : CodePath} {w : Place}
    (nf : w.root.isFrozen = false) (rooted : ∀ l, o.resolve a = some l → l.known.root = a.root) (h : o.ReachesStorage val st act targets a w) :
    ∃ v, rootSel st act a.root = some v ∧ ∀ ok : Root → Prop, v.RootsIn ok → ok w.root := by
  obtain ⟨l, u, held, target, sel, how⟩ := h
  obtain ⟨v, hv, roots⟩ := select_roots held target sel
  rcases how with ⟨res, there⟩ | ⟨t, p, _, res, rfl⟩
  · rw [rooted l res] at hv
    refine ⟨v, hv, fun ok r => ?_⟩
    obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
    rw [covers_root cov]
    exact cell_root (roots ok r) hq ((ov_frozen_covers cov).symm.trans nf)
  · have same : (l.extend [.part t p]).known.root = l.known.root := by
      cases l <;> rfl
    rw [← same, rooted _ res] at hv
    exact ⟨v, hv, fun ok r => (roots ok r).1 w List.mem_cons_self nf⟩

end

/-- What a parameter refers to is what the binding that keeps it holds. -/
theorem referent_held {st : Store} {a : ActId} {x : String} {v : Sel} (h : rootSel st a (.refParam x) = some v) :
    ∃ held, st.root? (.binding a (entryName x)) = some held ∧
      ∀ ok : Root → Prop, (∀ p ∈ held.places, ok p.root) → v.RootsIn ok := by
  simp only [rootSel] at h
  split at h
  · rename_i p ks e
    cases h
    refine ⟨_, e, fun ok all => ⟨fun q hq => ?_, fun b hb => by cases hb⟩⟩
    obtain rfl := List.mem_singleton.mp hq
    exact all _ (List.mem_append_left _ List.mem_cons_self)
  · rename_i b es ks e
    cases h
    refine ⟨_, e, fun ok all => ⟨fun q hq => all q (List.mem_append_left _ hq), fun b' hb => ?_⟩⟩
    cases hb
    exact all b (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
  · cases h

theorem referent_congr {s t : Store} {a : ActId} {x : String}
    (h : t.root? (.binding a (entryName x)) = s.root? (.binding a (entryName x))) :
    rootSel t a (.refParam x) = rootSel s a (.refParam x) := by
  simp only [rootSel, h]

/-! ## What had a number before an activation began -/

section
variable [Code C P] {c : C} {env : Env} {m : Machine P} {ms : Nat → Machine P} {p : Nat} {act : ActId}

theorem head_framed {st : Strand P} {f : Frame P} {rest : List (Frame P)} (frames : st.frames = f :: rest) :
    f.act ∈ framed st :=
  mem_framed.mpr ⟨f, by rw [frames]; exact List.mem_cons_self, rfl⟩

theorem running_allocated {s : StrandId} {st : Strand P} {f : Frame P} (run : RunningFrame c env m s st f) :
    FrameStep.Allocated m f.act := by
  obtain ⟨reach, _, look, _, _, rest, frames⟩ := run
  exact frame_allocated reach (List.mem_of_find?_eq_some look) (head_framed frames)

theorem running_mem {s : StrandId} {st : Strand P} {fr : Frame P} (run : RunningFrame c env m s st fr) :
    st ∈ m.strands ∧ fr ∈ st.frames := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := run
  exact ⟨List.mem_of_find?_eq_some look, by rw [frames]; exact List.mem_cons_self⟩

theorem running_has {s : StrandId} {st : Strand P} {f : Frame P} (run : RunningFrame c env m s st f) :
    m.hasFrame f.act := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := run
  exact ⟨st, List.mem_of_find?_eq_some look, f, by rw [frames]; exact List.mem_cons_self, rfl⟩

/-- The activation a chain of beginnings starts at had a number where the one
it ends in had. -/
theorem begun_allocated (run : RunTo c env ms p) {a b : ActId} (h : BegunFrom c env ms p a b)
    (al : FrameStep.Allocated (ms p) b) : FrameStep.Allocated (ms p) a := by
  induction h with
  | self => exact al
  | step _ begins lt ih =>
    exact ih (allocated_along begins.running.1 (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _))
      (running_allocated begins.running))

/-- A chain that ends in an activation with a number at an earlier turn was
there then. -/
theorem begun_at (run : RunTo c env ms p) {t : Nat} (le : t ≤ p) {a b : ActId} (h : BegunFrom c env ms p a b)
    (al : FrameStep.Allocated (ms t) b) : BegunFrom c env ms t a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih =>
    have less : t ≤ t + k := Nat.le_add_right _ _
    exact ih (run.before (Nat.le_succ _)) less (begun_back run h
      (allocated_along (run.started (Nat.le_succ_of_le less)) (run.reaches less (Nat.le_succ _)) al))

/-- Nothing begun from an activation had a number before the step that began
it. -/
theorem begun_after (run : RunTo c env ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {b : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (h : BegunFrom c env ms p act b) :
    ¬ FrameStep.Allocated (ms j) b := fun al =>
  (begun_fresh begins).1 (begun_allocated (run.before (Nat.le_of_lt lt)) (begun_at run (Nat.le_of_lt lt) h al) al)

theorem begun_later (run : RunTo c env ms p) {j t : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {b : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (h : BegunFrom c env ms p act b)
    (le : t ≤ p) (al : FrameStep.Allocated (ms t) b) : j < t := by
  refine Nat.lt_of_not_le fun back => begun_after run begins lt h ?_
  exact allocated_along (run.started le) (run.reaches back (Nat.le_of_lt lt)) al

/-- What a reference that a binding of a frame holds selects is of activations
with a number. -/
theorem held_old (reach : Reaches c env (Machine.start c) m) (rows : RowsStayLocalIn c env m) {y : Strand P}
    (hy : y ∈ m.strands) {a : ActId} (ha : a ∈ framed y) {i : String} {held : Held}
    (root : m.store.root? (.binding a i) = some held) {q : Place} (hq : q ∈ held.places) {d : ActId} {i' : String}
    (eq : q.root = .binding d i') : FrameStep.Allocated m d := by
  have w := FrameReach.struct_reaches reach
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  obtain ⟨before, after, split⟩ := List.append_of_mem hk
  have suf : (k.1, k.2) :: after <:+ FrameReach.keys y := ⟨before, split.symm⟩
  rcases (FrameReach.refs_reaches rows reach).bind y.id y k.1 k.2 after _ held (strand?_of_nodup w.nd hy) suf root q hq
    d i' eq with gone | rfl | ⟨v', j, always⟩ | ⟨z, hz, _, owes⟩
  · rcases gone with lent | old
    · exact (FrameReach.lends_reaches reach lent).1
    · exact old.1
  · exact frame_allocated reach hy (List.mem_map.mpr ⟨k, hk, rfl⟩)
  · obtain ⟨z, ks, A, hz, suf', _⟩ := always m (.refl _)
    exact frame_allocated reach (List.mem_of_find?_eq_some hz)
      (List.mem_map.mpr ⟨(d, ks), suf'.subset List.mem_cons_self, rfl⟩)
  · exact w.allocated (List.mem_of_find?_eq_some hz) (List.mem_append_right _ owes)

/-- What a reference parameter refers to as an execution starts lies in
bindings of the entry's caller alone. -/
theorem start_lends {a : ActId} {x : String} {u : Sel}
    (h : rootSel (Machine.start c : Machine P).store a (.refParam x) = some u) :
    u.RootsIn fun R => ∀ d i, R = .binding d i → FrameReach.Lends (P := P) c d := by
  obtain ⟨held, root, roots⟩ := referent_held h
  refine roots _ fun q hq d i eq => ?_
  obtain ⟨_, _, _, admits⟩ := Machine.start_selects (EntryStart.mem_of_lookup root) hq
  rw [eq] at admits
  obtain ⟨rfl, mem⟩ : d = ([], 0) ∧ i ∈ (Code.entryStart (P := P) c).caller.map (fun z : String × Owned => z.1) :=
    admits
  refine ⟨rfl, fun none' => ?_⟩
  rw [none'] at mem
  simp at mem

/-- What a path of a frame starts at is of activations with a number. -/
theorem start_old (reach : Reaches c env (Machine.start c) m) (rows : RowsStayLocalIn c env m) {y : Strand P}
    (hy : y ∈ m.strands) {a : ActId} (ha : a ∈ framed y) {R : SRoot} {v : Sel} (hv : rootSel m.store a R = some v) :
    v.RootsIn fun R => ∀ d i, R = .binding d i → FrameStep.Allocated m d := by
  cases R with
  | binding x =>
    obtain rfl : Sel.one (Place.binding a x) = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, _⟩ := Root.binding.inj (show Root.binding a x = .binding d i from eq)
    exact frame_allocated reach hy ha
  | refParam x =>
    obtain ⟨held, root, roots⟩ := referent_held hv
    exact roots _ fun q hq d i eq => held_old reach rows hy ha root hq eq
  | constant k =>
    obtain rfl : Sel.one ⟨.constant k, []⟩ = v := Option.some.inj hv
    refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
    obtain rfl := List.mem_singleton.mp hq
    exact absurd (show Root.constant k = .binding d i from eq) fun h => by cases h
  | state x =>
    simp only [rootSel] at hv
    split at hv
    · rename_i o _ _
      obtain rfl := Option.some.inj hv
      refine ⟨fun q hq d i eq => ?_, fun b hb => by cases hb⟩
      obtain rfl := List.mem_singleton.mp hq
      exact absurd (show Root.state o = .binding d i from eq) fun h => by cases h
    · cases hv

end

/-! ## The climb -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- How an activation began: as the execution did, at a call node, or at
another. -/
theorem BeganWith.how {target : P → CallSite → String} {n : Nat} {act : ActId} {fn : String} (h : BeganWith target prog r c env ms n act fn) :
    act = (startFrame (P := P) c).act ∨
    (∃ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String) (k : Nat) (gf : Fn T K) (gb : BodyView T)
      (site : CallSite), BeginsAt c env (ms j) s st g (ms (j + 1)) act ∧ AtNode prog r g.point gn k gf gb ∧
      k ∈ reachableVertices gb ∧ (gb.node k).callSite? = some site ∧ j < n ∧ fn = target g.point site) ∨
    ∃ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (k : Nat) (gf : Fn T K) (gb : BodyView T),
      BeginsAt c env (ms j) s st g (ms (j + 1)) act ∧ AtNode prog r g.point fn k gf gb ∧
      k ∈ reachableVertices gb ∧ (gb.node k).callSite? = none ∧ j < n := by
  cases h with
  | start _ => exact .inl rfl
  | call _ begins at₀ reached node lt => exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, begins, at₀, reached, node, lt, rfl⟩)
  | member _ begins at₀ reached node lt => exact .inr (.inr ⟨_, _, _, _, _, _, _, begins, at₀, reached, node, lt⟩)

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem _root_.Kernel.AtNode.same {pt : P} {gn gn' : String} {k k' : Nat} {g g' : Fn T K} {b b' : BodyView T}
    (h : AtNode prog r pt gn k g b) (h' : AtNode prog r pt gn' k' g' b') : gn = gn' ∧ k = k' ∧ g = g' ∧ b = b' := by
  obtain ⟨site, fn, body⟩ := h
  obtain ⟨site', fn', body'⟩ := h'
  cases Option.some.inj (site.symm.trans site')
  cases Option.some.inj (fn.symm.trans fn')
  exact ⟨rfl, rfl, rfl, Option.some.inj (body.symm.trans body')⟩

theorem start_allocated (run : RunTo c env ms p) {j : Nat} (le : j ≤ p) :
    FrameStep.Allocated (ms j) (startFrame (P := P) c).act := by
  refine allocated_along (.refl _) (run.started le) (frame_allocated (env := env) (.refl _) ?_
    (y := { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] }) ?_)
  · exact List.mem_singleton.mpr rfl
  · exact List.mem_cons_self

/-- An activation a step began is not the execution's first. -/
theorem begun_not_first (run : RunTo c env ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) : act ≠ (startFrame (P := P) c).act := by
  rintro rfl
  exact (begun_fresh begins).1 (start_allocated run (Nat.le_of_lt lt))

/-- The activation of the entry's caller is not one the execution began. -/
theorem lends_not_begun {d : ActId} (lent : FrameReach.Lends (P := P) c d)
    (h : BegunFrom c env ms p (startFrame (P := P) c).act d) : False := by
  cases h with
  | self => exact lent.act_ne rfl
  | step _ begins _ => exact (begun_fresh begins).1 (FrameReach.lends_reaches begins.running.1 lent).1

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The entry's activation is of the entry. -/
theorem Began.entry (run : RunTo c env ms p) {n : Nat} {act : ActId} {fn : String}
    (began : Began prog r c env ms n act fn) (first : act = (startFrame (P := P) c).act) (le : n ≤ p) :
    ∃ f b, AtNode prog r (Code.entry c : P) fn b.entry f b := by
  cases began with
  | start at₀ => exact ⟨_, _, at₀⟩
  | call _ begins _ _ _ lt => exact absurd first (begun_not_first run begins (Nat.lt_of_lt_of_le lt le))
  | member _ begins _ _ _ lt => exact absurd first (begun_not_first run begins (Nat.lt_of_lt_of_le lt le))

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Each activation was begun from the entry's. -/
theorem Began.from_entry {n : Nat} {act : ActId} {fn : String} (began : Began prog r c env ms n act fn) :
    BegunFrom c env ms n (startFrame (P := P) c).act act := by
  induction began with
  | start _ => exact .self
  | call _ begins _ _ _ lt ih => exact .step (ih.mono (Nat.le_of_lt lt)) begins lt
  | member _ begins _ _ _ lt ih => exact .step (ih.mono (Nat.le_of_lt lt)) begins lt

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An activation a call node began is of the function the node calls. -/
theorem BeganWith.callee {target : P → CallSite → String} (run : RunTo c env ms p) {j n : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    {gn fn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (at₁ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) (le : n ≤ p) (began : BeganWith target prog r c env ms n act fn) :
    fn = target g.point site := by
  rcases began.how with first | ⟨_, _, _, _, _, _, _, _, _, begins', at₀, _, node', lt', eq⟩ |
      ⟨_, _, _, _, _, _, _, begins', at₀, _, node', lt'⟩
  · exact absurd first (begun_not_first run begins lt)
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
    obtain ⟨_, rfl, _, rfl⟩ := at₁.same at₀
    rw [eq, Option.some.inj (node.symm.trans node')]
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
    obtain ⟨_, rfl, _, rfl⟩ := at₁.same at₀
    rw [node] at node'
    cases node'

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem Began.callee (run : RunTo c env ms p) {j n : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    {gn fn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {site : CallSite}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (at₁ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) (le : n ≤ p) (began : Began prog r c env ms n act fn) :
    fn = site.callee :=
  BeganWith.callee run begins lt at₁ node le began

/-- Activation `act` of function `f`, whose cover `cv` starts at parameter `x`,
has a frame at turn `j`, before which nothing begun from it has a number. What
was passed for the parameter lies strictly inside the storage at `w`, which is
of no activation begun from it. The parameter's argument is
kept up to turn `n` (`ParamKept`). -/
structure Passing (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n j : Nat)
    (act : ActId) (f : Fn T K) (x : String) (u : Sel) (w : Place) : Prop where
  le : j ≤ n
  has : (ms j).hasFrame act
  known : ∀ t fn, t ≤ n → Began prog r c env ms t act fn → prog.fn? fn = some f
  after : ∀ t b, t ≤ n → BegunFrom c env ms n act b → FrameStep.Allocated (ms t) b → j ≤ t
  cover : ∃ v cv, (v, cv) ∈ comparedCovers f.boundary ∧ cv.root = .refParam x
  kept : ParamKept (ms n) f.boundary x
  referent : rootSel (ms j).store act (.refParam x) = some u
  inside : Inside u w
  old : ∀ d i, w.root = .binding d i → ¬ BegunFrom c env ms n act d
  const : ∀ k, w.root ≠ .constant k

omit [DecidableEq T] in
/-- The activation a step at a call node at turn `j` began, where the storage
is of an activation that had a number by then. -/
theorem Passing.called {n j : Nat} (run : RunTo c env ms n) {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    {gn : String} {k : Nat} {gf f : Fn T K} {gb : BodyView T} {site : CallSite} {x : String} {u : Sel} {w : Place}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < n) (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) (callee : prog.fn? site.callee = some f)
    (cover : ∃ v cv, (v, cv) ∈ comparedCovers f.boundary ∧ cv.root = .refParam x)
    (kept : ParamKept (ms n) f.boundary x) (referent : rootSel (ms (j + 1)).store act (.refParam x) = some u)
    (inside : Inside u w)
    (old : ∀ d i, w.root = .binding d i → FrameStep.Allocated (ms j) d) (const : ∀ k, w.root ≠ .constant k) :
    Passing prog r c env ms n (j + 1) act f x u w where
  le := lt
  has := begins.begun
  known _ _ le began := by
    rw [began.callee run begins lt at₀ node le]
    exact callee
  after _ _ le from_ al := begun_later run begins lt from_ le al
  cover := cover
  kept := kept
  referent := referent
  inside := inside
  old d i root from_ := begun_after run begins lt from_ (old d i root)
  const := const

section
variable {e : EntryCall T} {n j : Nat} {act : ActId} {f : Fn T K} {x : String} {u : Sel} {w : Place}

/-- How the activation of a running frame began, and that its body reaches the
frame's node. -/
theorem Setting.known (H : Setting prog c r env e ms n) {t : Nat} {s : StrandId} {st : Strand P} {fr : Frame P}
    {fn : String} {i : Nat} {fd : Fn T K} {bd : BodyView T} (le : t ≤ n) (run : RunningFrame c env (ms t) s st fr)
    (at' : AtNode prog r fr.point fn i fd bd) : Began prog r c env ms t fr.act fn ∧ i ∈ reachableVertices bd := by
  obtain ⟨began, _, _, there, reached⟩ := H.laid.began H.paths.selfTail (H.run.before le) run at'.site
  obtain ⟨_, _, _, rfl⟩ := at'.same there
  exact ⟨began, reached⟩

/-- No written cover of a running frame of `a` names the storage, at any turn
so far. -/
def Spared (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat) (w : Place)
    (a : ActId) : Prop :=
  ∀ (t : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (fd : Fn T K) (bd : BodyView T),
    t ≤ n → RunningFrame c env (ms t) s st fr → fr.act = a → AtNode prog r fr.point fn i fd bd →
    ¬ CoverNames fd.boundary (r.states fn i) (r.val (ms t) fr) ((ms t).store.recall (ms n).store a) a w

/-- A write at a node of a frame begun from the activation does not name the
storage, where no cover of the frame's function does. -/
theorem Setting.unnamed (H : Setting prog c r env e ms n) (states : ∀ q, q ≤ n → PassedStatesHeldAt c env r ms q)
    (P' : Passing prog r c env ms n j act f x u w) {t : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {a : PathAccess}
    (from_ : BegunFrom c env ms n act g.act) (spared : Spared prog r c env ms n w g.act) (le : t ≤ n)
    (run : RunningFrame c env (ms t) s st g) (at₀ : AtNode prog r g.point gn k gf gb) (bound : k < gb.nodes.length)
    (mem : a ∈ nodeContributes prog gb k) (write : a.write = true)
    (opened : ∀ o, a.path.root = .state o → (r.states gn k).openedNames.contains o = true) :
    ¬ (r.states gn k).ReachesStorage (r.val (ms t) g) ((ms t).store.recall (ms n).store g.act) g.act
      (r.targets (ms t) g) a.path w := by
  intro reaches
  have reached := (H.known le run at₀).2
  have after : j ≤ t := P'.after t _ le from_ (running_allocated run)
  obtain ⟨v, hv, roots⟩ := reaches_root P'.inside.ordinary (H.paths.rooted gn k a.path) reaches
  rw [rootSel_recall] at hv
  cases root : a.path.root with
  | binding y =>
    rw [root] at hv
    obtain rfl : Sel.one (Place.binding g.act y) = v := Option.some.inj hv
    have own := roots (fun R => R = .binding g.act y)
      ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩
    exact P'.old _ _ own from_
  | constant k' =>
    rw [root] at hv
    obtain rfl : Sel.one ⟨.constant k', []⟩ = v := Option.some.inj hv
    exact P'.const k' (roots (fun R => R = .constant k')
      ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩)
  | state o =>
    rw [root] at hv
    have mem' := List.mem_of_find?_eq_some run.2.2.1
    obtain ⟨rest, frames⟩ := run.2.2.2.2.2
    have apart := (states t le j act x u after P'.has P'.referent st mem' g
      (by rw [frames]; exact List.mem_cons_self) (begun_at H.run le from_ (running_allocated run))).2 s gn k o v run
      at₀.site (opened o root) hv
    have away := inside_root P'.inside apart
    exact roots (fun R => w.root ≠ R) away rfl
  | refParam y =>
    refine spared t s st g gn k gf gb le run rfl at₀ (cover_of_write (accepted_row H.laid.accepted at₀.fn at₀.body) bound
      mem write root (H.paths.cut gn k) (fun cv l hc rt res => ?_)
      (H.paths.projection gn gf gb k at₀.fn at₀.body (ms t) g at₀.site a mem y root) P'.inside.ordinary reaches)
    obtain ⟨ts, eq, _⟩ := H.paths.own gn gf gb k true cv y l at₀.fn at₀.body reached hc rt res
    exact ⟨ts, eq⟩

/-- No written cover of an activation begun from the callee names a storage
that an argument's path steps through. -/
theorem Setting.spared (H : Setting prog c r env e ms n) (refs : ReferencesKept c env prog r ms n)
    (states : ∀ q, q ≤ n → PassedStatesHeldAt c env r ms q)
    (written : ∀ g ∈ prog, g.boundary.NamesNoSummary) (P' : Passing prog r c env ms n j act f x u w) {a : ActId}
    (h : BegunFrom c env ms n act a) : InUse c env ms n a → Spared prog r c env ms n w a := by
  induction h with
  | self =>
    intro used t s st fr fn i fd bd le run same at' names
    subst same
    obtain ⟨began, reached⟩ := H.known le run at'
    have after : j ≤ t := P'.after t _ le .self (running_allocated run)
    obtain rfl : fd = f := Option.some.inj (at'.fn.symm.trans (P'.known t fn le began))
    have apart := H.apart began le used s st fr i fd bd run rfl at' reached
    obtain ⟨v, cv, cover, root⟩ := P'.cover
    obtain ⟨l, hl⟩ := H.paths.covers _ fd bd i v cv at'.fn at'.body reached cover
      (cover_noSummary (written fd (List.mem_of_find?_eq_some at'.fn)) cover)
    obtain ⟨ts, rfl, _⟩ := H.paths.own _ fd bd i v cv x l at'.fn at'.body reached cover root hl
    refine apart.spares (fun w hw => .inl ⟨w, hw, rfl⟩) P'.kept ⟨cv, cover, root, hl⟩ (u := u) ?_ P'.inside names
    rw [rootSel_recall, referent_congr (refs.entries j t fr.act x after le P'.has (running_has run))]
    exact P'.referent
  | @step j' s' st' g next before begins lt ih =>
    intro used t s st fr fn i fd bd le run same at' names
    subst same
    have below := ih (InUse.before used begins lt)
    obtain ⟨began, reached⟩ := H.known le run at'
    rcases began.how with first | ⟨_, _, st₀, _, gn, k, gf, gb, site, begins', at₀, reached₀, node, lt', rfl⟩ |
        ⟨_, _, st₀, _, k, gf, gb, begins', at₀, _, node, lt'⟩
    · exact begun_not_first H.run begins lt first
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
      obtain ⟨_, ch, linked⟩ := H.linked begins' at₀ reached₀ node lt' le used run at' reached
      obtain ⟨e', he, write, ⟨y, paths, arg, start⟩, reaches⟩ := linked.names
        (fun w hw => .inl ⟨w, hw, rfl⟩)
        (fun en hen paths arg l l' res res' => H.paths.called gn gf gb k site fd bd i paths (ch en.root) en l l' at₀.fn
          at₀.body reached₀ node at'.fn at'.body reached hen arg (linked.chosen en.root paths arg) res res') names
      refine H.unnamed states P' before below (Nat.le_of_lt lt) begins'.running at₀ (call_bound node)
        (call_contributes node (boundary_of at'.fn) he) write (fun o root => ?_) reaches
      exact H.paths.opened gn gf gb k site paths (ch y) o at₀.fn at₀.body reached₀ node (argument_mem arg)
        (linked.chosen y paths arg) (start.symm.trans root)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins lt begins' (Nat.lt_of_lt_of_le lt' le)
      obtain rfl : gf = fd := Option.some.inj (at₀.fn.symm.trans at'.fn)
      obtain rfl : gb = bd := Option.some.inj (at₀.body.symm.trans at'.body)
      obtain ⟨_, reached₀⟩ := H.known (Nat.le_of_lt lt) begins'.running at₀
      refine below j' s' st₀ g fn k gf gb (Nat.le_of_lt lt) begins'.running rfl at₀
        (names_transfer (fun _ => (recall_other rfl).trans (recall_other rfl).symm) names (H.paths.cells _ _ _ _) ?_ (same_referents
          ((H.passed.called _ used t s st fr fn i gf gb le run rfl at').2.1 j' s' st₀ g k begins' lt' at₀ node)))
      intro v cv y ts mem root res
      obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached reached₀ mem root res
      exact ⟨us, res', shapes, ((H.kept _ le).1 s st fr fn i gf gb run at').2.1 _ s' st₀
        g _ k v cv y ts us begins' ⟨j', lt', rfl, rfl⟩ at₀ node mem res res'⟩

end

end

end CallProof
end Kernel
