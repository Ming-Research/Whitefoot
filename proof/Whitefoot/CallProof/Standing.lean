module

public import Whitefoot.ArgumentStatements
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.ConcurrencyProof.StrandOrder

/-!
# Where a strand that steps stands beside an activation in use

Each frame of an execution's strands began by a chain of steps of its own
strand from the strand's first activation, which a frame of another strand
began that is still there (`Placed`, `placed`). So an activation in use has a
frame, its own or one begun from it, on the strand it began on (`home`), and
above such a frame every frame was begun from the activation (`head_begun`).

`standing` is what follows for a step while an activation is in use: the frame
at the head of the strand that steps was begun from the activation, or that
strand and the activation's are under two members of one taken run, or a
started context contains one of the two and not the other. A strand above the
activation's waits to join a member and does not step.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Lineage StrandOrder StrandTrace HeldLive

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {ms : Nat → Machine P} {p : Nat}
  {act : ActId}

/-! ## Activations are begun once -/

/-- The activations of a strand's frames, the running one first. -/
def framed (x : Strand P) : List ActId := (FrameReach.keys x).map (·.1)

omit [Code C P] in
theorem mem_framed {x : Strand P} {a : ActId} : a ∈ framed x ↔ ∃ h ∈ x.frames, h.act = a := by
  constructor
  · intro mem
    obtain ⟨k, hk, e⟩ := List.mem_map.mp mem
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hk
    exact ⟨h, hh, e⟩
  · rintro ⟨h, hh, e⟩
    exact List.mem_map.mpr ⟨FrameReach.key h, List.mem_map.mpr ⟨h, hh, rfl⟩, e⟩

theorem frame_allocated (reach : Reaches c env (Machine.start c) m) {y : Strand P} {a : ActId}
    (hy : y ∈ m.strands) (ha : a ∈ framed y) : FrameStep.Allocated m a :=
  (FrameReach.struct_reaches reach).allocated hy (List.mem_append_left _ ha)

theorem allocated_along (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) {a : ActId}
    (h : FrameStep.Allocated m a) : FrameStep.Allocated n a := by
  induction path with
  | refl => exact h
  | step m m' n src step _ ih =>
    exact ih (reach.tail step) (FrameReach.allocated_grows (FrameReach.struct_reaches reach).inv step h)

/-- An activation a step leaves on a strand that no strand had before has a
number the step gave it. -/
theorem turn_new {x X : Strand P} {new gone : List ActId} {B : List (Strand P)} {a : ActId}
    (turn : FrameReach.Turn m x X new gone B) (ha : a ∈ framed X) (none_ : a ∉ framed x) :
    ¬ FrameStep.Allocated m a := by
  unfold framed at ha none_
  cases turn with
  | same hk _ _ =>
    rw [hk] at ha
    exact absurd ha none_
  | drop hk _ _ =>
    rw [hk] at ha
    exact absurd ha none_
  | joined _ hk _ _ _ _ =>
    rw [hk] at ha
    exact absurd ha none_
  | push _ _ hk hK _ _ fr _ _ =>
    rw [hK, List.map_append] at ha
    rcases List.mem_append.mp ha with here | below
    · obtain ⟨k, hk', e⟩ := List.mem_map.mp here
      rw [← e]
      exact (fr k hk').1
    · rw [← hk] at below
      exact absurd below none_
  | pop _ _ hk hK _ _ _ =>
    rw [hK] at ha
    rw [hk, List.map_cons] at none_
    exact absurd (List.mem_cons_of_mem _ ha) none_
  | discard _ _ _ hK _ _ =>
    rw [hK] at ha
    cases ha
  | tail _ _ hk hK _ al _ _ =>
    rw [hK, List.map_cons] at ha
    rw [hk, List.map_cons] at none_
    rcases List.mem_cons.mp ha with e | below
    · rw [e]
      exact al
    · exact absurd (List.mem_cons_of_mem _ below) none_
  | link _ _ hk hK _ _ _ _ _ _ =>
    rw [hK, List.map_cons] at ha
    rw [hk, List.map_cons] at none_
    exact absurd ha none_

/-- The activation a step begins had no number before it, and is of the strand
that steps or the first of a strand the step started. -/
theorem begun_fresh {s : StrandId} {st : Strand P} {g : Frame P} {a : ActId}
    (b : BeginsAt c env m s st g n a) :
    ¬ FrameStep.Allocated m a ∧ ∃ y ∈ n.strands, a ∈ framed y ∧
      (y.id = s ∨ m.strand? y.id = none ∧ a = (y.id, 0)) := by
  have w := FrameReach.struct_reaches b.running.1
  obtain ⟨y, hy, h, hh, e⟩ := b.begun
  have here : a ∈ framed y := mem_framed.mpr ⟨h, hh, e⟩
  have old : ∀ z ∈ m.strands, a ∉ framed z := fun z hz mem => by
    obtain ⟨f, hf, ef⟩ := mem_framed.mp mem
    exact b.fresh z hz f hf ef
  have step : stepAt c env m (.strand s) = some n := b.step
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · rw [same] at hy
    exact absurd here (old y hy)
  · have look : m.strand? s = some x := look
    rcases moved.strands y hy with eq | ⟨was, _⟩ | born
    · refine ⟨turn_new moved.turn (eq ▸ here) (old x (List.mem_of_find?_eq_some look)), y, hy, here, .inl ?_⟩
      rw [eq, moved.id]
      exact foundId look
    · exact absurd here (old y was)
    · have bn := FrameReach.Struct.moved_born moved y born
      have first : a = (y.id, 0) := by
        have here := here
        unfold framed at here
        rw [bn.keys] at here
        exact List.mem_singleton.mp here
      refine ⟨fun al => bn.fresh ?_, y, hy, here, .inr ⟨?_, first⟩⟩
      · rw [first] at al
        exact al.2
      · cases found : m.strand? y.id with
        | none => rfl
        | some z =>
          have res := w.inv.ids z (List.mem_of_find?_eq_some found)
          rw [foundId found] at res
          exact absurd res bn.fresh

/-- An activation is begun by one step, of one frame. -/
theorem begins_once (run : RunTo c env ms p) {j j' : Nat} {s s' : StrandId} {st st' : Strand P} {g g' : Frame P}
    {a : ActId} (b : BeginsAt c env (ms j) s st g (ms (j + 1)) a) (lt : j < p)
    (b' : BeginsAt c env (ms j') s' st' g' (ms (j' + 1)) a) (lt' : j' < p) : j = j' ∧ s = s' ∧ g = g' := by
  have later : ∀ {i i' : Nat} {s s' : StrandId} {st st' : Strand P} {g g' : Frame P},
      BeginsAt c env (ms i) s st g (ms (i + 1)) a → BeginsAt c env (ms i') s' st' g' (ms (i' + 1)) a →
      i' < p → ¬ i < i' := by
    intro i i' s s' st st' g g' b b' lt' less
    obtain ⟨y, hy, h, hh, e⟩ := b.begun
    refine (begun_fresh b').1 (allocated_along (run.started (Nat.le_trans less (Nat.le_of_lt lt')))
      (run.reaches less (Nat.le_of_lt lt')) (frame_allocated (run.started ?_) hy (mem_framed.mpr ⟨h, hh, e⟩)))
    exact Nat.le_trans less (Nat.le_of_lt lt')
  obtain rfl : j = j' := by
    rcases Nat.lt_trichotomy j j' with less | eq | more
    · exact absurd less (later b b' lt')
    · exact eq
    · exact absurd more (later b' b lt)
  have reach := b.running.1
  have reach' : Reaches c env (Machine.start c) (ms (j + 1)) := run.started lt
  have w := FrameReach.struct_reaches reach'
  obtain ⟨_, y, hy, ha, side⟩ := begun_fresh b
  obtain ⟨_, y', hy', ha', side'⟩ := begun_fresh b'
  have same : y.id = y'.id :=
    (w.apart y hy y' hy' a (List.mem_append_left _ ha)).1 a (List.mem_append_left _ ha') rfl
  have here := b.running.2.2.1
  have here' := b'.running.2.2.1
  have strands : s = s' := by
    rcases side with own | ⟨absent, _⟩ <;> rcases side' with own' | ⟨absent', _⟩
    · exact own.symm.trans (same.trans own')
    · rw [← same, own, here] at absent'
      cases absent'
    · rw [same, own', here'] at absent
      cases absent
    · have found := strand?_of_nodup w.nd hy
      have found' := strand?_of_nodup w.nd hy'
      have ne : y.id ≠ s := fun e => by
        rw [e, here] at absent
        cases absent
      have ne' : y'.id ≠ s' := fun e => by
        rw [e, here'] at absent'
        cases absent'
      obtain ⟨i, child⟩ := StrandOrigins.started (src := .strand s) reach b.step (fun h => by cases h) ne absent
        found
      obtain ⟨i', child'⟩ := StrandOrigins.started (src := .strand s') reach b'.step (fun h => by cases h) ne'
        absent' found'
      exact StrandOrigins.runningApart reach here here'
        (sameEdge (child.symm.trans (same.trans child'))).1
  subst strands
  refine ⟨rfl, rfl, ?_⟩
  obtain rfl := Option.some.inj (here.symm.trans here')
  obtain ⟨_, frames⟩ := b.running.2.2.2.2.2
  obtain ⟨_, frames'⟩ := b'.running.2.2.2.2.2
  exact (List.cons.inj (frames.symm.trans frames')).1

theorem _root_.Kernel.BegunFrom.mono {q : Nat} {a b : ActId} (h : BegunFrom c env ms q a b) (le : q ≤ p) :
    BegunFrom c env ms p a b := by
  induction h with
  | self => exact .self
  | step _ begins lt ih => exact .step ih begins (Nat.lt_of_lt_of_le lt le)

theorem _root_.Kernel.BegunFrom.trans {a b d : ActId} (h : BegunFrom c env ms p a b)
    (k : BegunFrom c env ms p b d) : BegunFrom c env ms p a d := by
  induction k with
  | self => exact h
  | step _ begins lt ih => exact .step ih begins lt

/-- What an activation was begun from it is, or its beginner was. -/
theorem begun_pred (run : RunTo c env ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {a b : ActId}
    (h : BegunFrom c env ms p a b) (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) b) (lt : j < p) :
    b = a ∨ BegunFrom c env ms p a g.act := by
  cases h with
  | self => exact .inl rfl
  | step before begins' lt' =>
    obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
    exact .inr before

/-- A chain of beginnings that ends in an activation with a number at turn `p`
has its steps before that turn. -/
theorem begun_back (run : RunTo c env ms (p + 1)) {a b : ActId} (h : BegunFrom c env ms (p + 1) a b)
    (al : FrameStep.Allocated (ms p) b) : BegunFrom c env ms p a b := by
  induction h with
  | self => exact .self
  | @step j s st g next before begins lt ih =>
    have less : j < p := by
      refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) fun e => ?_
      subst e
      exact (begun_fresh begins).1 al
    obtain ⟨rest, frames⟩ := begins.running.2.2.2.2.2
    refine .step (ih (allocated_along begins.running.1 (run.reaches (Nat.le_of_lt less) (Nat.le_succ _))
      (frame_allocated begins.running.1 (List.mem_of_find?_eq_some begins.running.2.2.1)
        (mem_framed.mpr ⟨g, by rw [frames]; exact List.mem_cons_self, rfl⟩)))) begins less

/-- Frames cannot reappear once their activation has been allocated. -/
theorem framed_back_step {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) {y : Strand P} (hy : y ∈ n.strands)
    (ha : act ∈ framed y) (al : FrameStep.Allocated m act) :
    ∃ z ∈ m.strands, act ∈ framed z := by
  apply Classical.byContradiction
  intro was
  have w := FrameReach.struct_reaches reach
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · rw [same] at hy
    exact was ⟨y, hy, ha⟩
  · rcases moved.strands y hy with eq | ⟨old, _⟩ | born
    · exact turn_new moved.turn (eq ▸ ha) (fun mem => was ⟨x, List.mem_of_find?_eq_some look, mem⟩) al
    · exact was ⟨y, old, ha⟩
    · have bn := FrameReach.Struct.moved_born moved y born
      unfold framed at ha
      rw [bn.keys] at ha
      rw [List.mem_singleton.mp ha] at al
      exact bn.fresh al.2

theorem framed_back (run : RunTo c env ms (p + 1)) {y : Strand P} (hy : y ∈ (ms (p + 1)).strands)
    (ha : act ∈ framed y) (al : FrameStep.Allocated (ms p) act) :
    ∃ z ∈ (ms p).strands, act ∈ framed z := by
  obtain ⟨src, step⟩ := run.2 p (Nat.lt_succ_self p)
  exact framed_back_step (run.started (Nat.le_succ p)) step hy ha al

/-- Backwards survival for the ordinary, monotonically numbered machine. -/
theorem framed_back_path (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) (al : FrameStep.Allocated m act)
    (last : n.hasFrame act) : m.hasFrame act := by
  induction path with
  | refl => exact last
  | step m m' n src step _ ih =>
    have next := FrameReach.allocated_grows (FrameReach.struct_reaches reach).inv step al
    obtain ⟨y, hy, mem⟩ := ih (reach.tail step) next last
    obtain ⟨z, hz, kept⟩ := framed_back_step reach step hy (mem_framed.mpr mem) al
    exact ⟨z, hz, mem_framed.mp kept⟩

theorem frame_between (run : RunTo c env ms p) {e i q : Nat} (lo : e ≤ i) (hi : i ≤ q) (upto : q ≤ p)
    (first : (ms e).hasFrame act) (last : (ms q).hasFrame act) : (ms i).hasFrame act := by
  obtain ⟨x, hx, f, hf, eq⟩ := first
  induction hi with
  | refl => exact last
  | @step q le ih =>
    have bound : q ≤ p := Nat.le_of_succ_le upto
    have early := Nat.le_trans lo (show i ≤ q from le)
    have start := run.started (Nat.le_trans early bound)
    have al := allocated_along start (run.reaches early bound)
      (frame_allocated start hx (mem_framed.mpr ⟨f, hf, eq⟩))
    obtain ⟨y, hy, h, hh, same⟩ := last
    obtain ⟨z, hz, mem⟩ := framed_back (run.before upto) hy (mem_framed.mpr ⟨h, hh, same⟩) al
    exact ih bound ⟨z, hz, mem_framed.mp mem⟩

/-- An activation with a number, in use after a step, was in use before it. -/
theorem used_back (run : RunTo c env ms (p + 1)) (used : InUse c env ms (p + 1) act)
    (al : FrameStep.Allocated (ms p) act) : InUse c env ms p act := by
  obtain ⟨y, hy, h, hh, from_⟩ := used
  have ha : h.act ∈ framed y := mem_framed.mpr ⟨h, hh, rfl⟩
  have reach := run.started (Nat.le_succ p)
  by_cases was : ∃ z ∈ (ms p).strands, h.act ∈ framed z
  · obtain ⟨z, hz, mem⟩ := was
    obtain ⟨f, hf, e⟩ := mem_framed.mp mem
    refine ⟨z, hz, f, hf, ?_⟩
    rw [e]
    exact begun_back run from_ (frame_allocated reach hz mem)
  · generalize last : h.act = b at from_ ha was
    cases from_ with
    | self =>
      exact (was (framed_back run hy ha al)).elim
    | @step j s st g _ before begins lt =>
      by_cases eq : j = p
      · subst eq
        obtain ⟨rest, frames⟩ := begins.running.2.2.2.2.2
        have mem := List.mem_of_find?_eq_some begins.running.2.2.1
        have hg : g ∈ st.frames := by rw [frames]; exact List.mem_cons_self
        exact ⟨st, mem, g, hg, begun_back run before (frame_allocated reach mem (mem_framed.mpr ⟨g, hg, rfl⟩))⟩
      · have less : j < p := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq
        -- It had a number, and so a frame.
        exfalso
        have al' : FrameStep.Allocated (ms p) b := by
          obtain ⟨z, hz, f, hf, e⟩ := begins.begun
          exact allocated_along (run.started (Nat.le_succ_of_le less)) (run.reaches less (Nat.le_succ _))
            (frame_allocated (run.started (Nat.le_succ_of_le less)) hz (mem_framed.mpr ⟨f, hf, e⟩))
        exact was (framed_back run hy ha al')

/-! ## The strand of each activation -/

/-- The first activation of a strand: the entry's on the strand an execution
starts with, and number 0 on one a step started. Number 0 of the first strand
is the caller's where the entry borrows storage of it. -/
def firstAct (c : C) (t : StrandId) : ActId := if t = [] then (Code.entryStart (P := P) c).act else (t, 0)

theorem firstAct_root : firstAct (P := P) c [] = (Code.entryStart (P := P) c).act := ite_eq_left rfl

theorem firstAct_of_ne {t : StrandId} (ne : t ≠ []) : firstAct (P := P) c t = (t, 0) := ite_eq_right ne

theorem firstAct_fst (t : StrandId) : (firstAct (P := P) c t).1 = t := by
  unfold firstAct
  split
  · rename_i e
    exact e.symm
  · rfl

theorem entry_allocated (reach : Reaches c env (Machine.start c) m) :
    FrameStep.Allocated m (Code.entryStart (P := P) c).act :=
  allocated_along (.refl _) reach (frame_allocated (env := env) (.refl _)
    (y := { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] })
    (List.mem_singleton.mpr rfl) List.mem_cons_self)

/-- A strand a step started is not the one the execution starts with. -/
theorem started_ne_root {s : StrandId} {st : Strand P} {g : Frame P} {t : StrandId}
    (begins : BeginsAt c env m s st g n (t, 0)) : t ≠ [] := by
  rintro rfl
  have h := entry_allocated begins.running.1
  exact (begun_fresh begins).1 ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h.1, h.2⟩

/-- Activation `a` is the first of strand `t`, or began on it by a step of the
strand from one that did. -/
inductive Ran (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (t : StrandId) : ActId → Prop
  | first : Ran c env ms p t (firstAct (P := P) c t)
  | step {j : Nat} {st : Strand P} {g : Frame P} {a : ActId} {y : Strand P} :
      Ran c env ms p t g.act → BeginsAt c env (ms j) t st g (ms (j + 1)) a → j < p →
      y ∈ (ms (j + 1)).strands → y.id = t → a ∈ framed y → Ran c env ms p t a

theorem Ran.mono {q : Nat} {t : StrandId} {a : ActId} (h : Ran c env ms q t a) (le : q ≤ p) :
    Ran c env ms p t a := by
  induction h with
  | first => exact .first
  | step _ begins lt hy id ha ih => exact .step ih begins (Nat.lt_of_lt_of_le lt le) hy id ha

theorem Ran.begun {t : StrandId} {a : ActId} (h : Ran c env ms p t a) :
    BegunFrom c env ms p (firstAct (P := P) c t) a := by
  induction h with
  | first => exact .self
  | step _ begins lt _ _ _ ih => exact .step ih begins lt

/-- The strand owns the origin of each activation that ran on it. -/
theorem Ran.owner (run : RunTo c env ms p) {t : StrandId} {a : ActId} (h : Ran c env ms p t a)
    (here : Present (ms p) t) : Owner (ms p) t a.1 := by
  cases h with
  | first =>
    rw [firstAct_fst]
    obtain ⟨x, look⟩ := here
    have w := FrameReach.struct_reaches (run.started (Nat.le_refl p))
    have res := w.inv.ids x (List.mem_of_find?_eq_some look)
    rw [foundId look] at res
    exact ⟨res, Lineage.self _, fun _ _ pre => pre⟩
  | @step j st g _ y _ begins lt hy id ha =>
    have reach := run.started (c := c) (env := env) lt
    have w := FrameReach.struct_reaches reach
    obtain ⟨h, hh, e⟩ := mem_framed.mp ha
    have own := StrandOrigins.frameOwner reach (strand?_of_nodup w.nd hy) hh
    rw [← w.org y hy h hh, e, id] at own
    exact (StrandTrace.growth reach (run.reaches lt (Nat.le_refl _))).owner own

/-- A step began activation `a` and another on the strand it began `a` on:
the first activations of an overlapped run's members, in order on one
strand. -/
def Twin (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (g : Frame P) (a : ActId) : Prop :=
  ∃ (j : Nat) (s : StrandId) (st : Strand P) (y : Strand P) (b : ActId), j < p ∧
    BeginsAt c env (ms j) s st g (ms (j + 1)) a ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) b ∧
    y ∈ (ms (j + 1)).strands ∧ a ∈ framed y ∧ b ∈ framed y ∧ a ≠ b

/-- Activation `b`, above `a` on a strand, was begun from `a`, or from what
began `a` and another with it. -/
def Above (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (a b : ActId) : Prop :=
  BegunFrom c env ms p a b ∨ ∃ g, Twin c env ms p g a ∧ BegunFrom c env ms p g.act b

theorem Above.mono {q : Nat} {a b : ActId} (h : Above c env ms q a b) (le : q ≤ p) : Above c env ms p a b := by
  rcases h with h | ⟨g, ⟨j, s, st, y, d, lt, rest⟩, k⟩
  · exact .inl (h.mono le)
  · exact .inr ⟨g, ⟨j, s, st, y, d, Nat.lt_of_lt_of_le lt le, rest⟩, k.mono le⟩

theorem Above.trans {a b d : ActId} (h : Above c env ms p a b) (k : BegunFrom c env ms p b d) :
    Above c env ms p a d := by
  rcases h with h | ⟨g, twin, h⟩
  · exact .inl (h.trans k)
  · exact .inr ⟨g, twin, h.trans k⟩

/-- What the steps up to turn `p` make of strand `y` there: each frame ran on
it; each was begun from those below it (`Above`); a frame that is still there
began its first activation; and while a member has not completed, that is its
starter's running frame. -/
structure Placed (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (y : Strand P) : Prop where
  ran : ∀ a ∈ framed y, Ran c env ms p y.id a
  nest : (framed y).Pairwise fun b a => Above c env ms p a b
  born : y.id ≠ [] → y.frames ≠ [] → ∃ j s st g k, j < p ∧
    BeginsAt c env (ms j) s st g (ms (j + 1)) (y.id, 0) ∧ FrameReach.Kid (ms p) s k g.act y.id
  member : y.member = true → y.completed = false → ∃ q f rest j s st g, (ms p).strand? y.starter = some q ∧
    q.frames = f :: rest ∧ j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) (y.id, 0) ∧ g.act = f.act

/-- Two frames of one act list, the step's own begun from the running one. -/
theorem nest_push {a : ActId} {new old : List ActId} (nodup : new.Nodup)
    (twins : ∀ b ∈ new, ∀ d ∈ new, b ≠ d → Above c env ms p d b)
    (up : ∀ b ∈ new, BegunFrom c env ms p a b)
    (nest : (a :: old).Pairwise fun b d => Above c env ms p d b) :
    (new ++ a :: old).Pairwise fun b d => Above c env ms p d b := by
  refine List.pairwise_append.mpr ⟨?_, nest, fun b hb d hd => ?_⟩
  · exact List.Pairwise.imp_of_mem (fun hb hd ne => twins _ hb _ hd ne) nodup
  · rcases List.mem_cons.mp hd with rfl | below
    · exact .inl (up b hb)
    · exact ((List.pairwise_cons.mp nest).1 d below).trans (up b hb)

/-- A step that begins an activation is one of the running frame. -/
theorem begins_head {src : StepSource} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) {x : Strand P} (look : m.strand? src.concerns = some x) {a a' : ActId}
    {ks : List StrandId} {A : List FrameReach.Key} (mode : x.mode = .run) (pending : x.pending = [])
    (hk : FrameReach.keys x = (a, ks) :: A) (fresh : ¬ FrameStep.Allocated m a') (z : Strand P) (hz : z ∈ n.strands)
    (ha : a' ∈ framed z) : ∃ f, f.act = a ∧ BeginsAt c env m src.concerns x f n a' := by
  have took : stepBy c env m src.concerns = some n := by
    cases src with
    | strand s => exact step
    | host s =>
      exfalso
      obtain ⟨x₀, _, _, _, _, _, _, _, here, _, _, _, _, _, _, _, _, host⟩ := StepQueue.host_shape step
      obtain rfl := Option.some.inj (look.symm.trans here)
      rw [mode] at host
      cases host
    | terminate => exact absurd rfl live
  obtain ⟨_, _, raw⟩ := stepBy_next took
  obtain ⟨going, _, _⟩ := stepStrand_next_shape raw
  cases frames : x.frames with
  | nil =>
    unfold FrameReach.keys at hk
    rw [frames] at hk
    cases hk
  | cons f fs =>
    refine ⟨f, ?_, ⟨reach, going, look, pending, mode, fs, frames⟩, took, fun u hu h hh e => fresh ?_, ?_⟩
    · unfold FrameReach.keys at hk
      rw [frames] at hk
      exact congrArg Prod.fst (List.cons.inj hk).1
    · exact frame_allocated reach hu (mem_framed.mpr ⟨h, hh, e⟩)
    · obtain ⟨h, hh, e⟩ := mem_framed.mp ha
      exact ⟨z, hz, h, hh, e⟩

theorem placed (run : RunTo c env ms p) : ∀ n, n ≤ p → ∀ y ∈ (ms n).strands, Placed c env ms n y := by
  intro n
  induction n with
  | zero =>
    intro _ y mem
    rw [run.1] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun a ha => ?_, List.pairwise_singleton _ _, fun ne => absurd rfl ne, fun is => by cases is⟩
    obtain rfl := List.mem_singleton.mp ha
    have ran : Ran c env ms 0 [] (firstAct (P := P) c []) := .first
    rw [firstAct_root] at ran
    exact ran
  | succ n ih =>
    intro upto y mem
    have less : n < p := upto
    have reach := run.started (Nat.le_of_lt less)
    have old := ih (Nat.le_of_lt less)
    have w := FrameReach.struct_reaches reach
    have reach' := run.started upto
    have w' := FrameReach.struct_reaches reach'
    obtain ⟨src, step⟩ := run.2 n less
    have le : n ≤ n + 1 := Nat.le_succ n
    -- What a strand with the same id before the step gives of its beginning.
    have borns : ∀ x ∈ (ms n).strands, x.id = y.id → (y.frames ≠ [] → x.frames ≠ []) → y.id ≠ [] →
        y.frames ≠ [] → ∃ j s st g k, j < n + 1 ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) (y.id, 0) ∧
          FrameReach.Kid (ms (n + 1)) s k g.act y.id := by
      intro x hx id live ne has
      obtain ⟨j, s, st, g, k, lt, begins, kid⟩ := (old x hx).born (by rw [id]; exact ne) (live has)
      rw [id] at begins kid
      refine ⟨j, s, st, g, k, Nat.lt_succ_of_lt lt, begins, kid.step reach step fun z hz => ?_⟩
      have found := strand?_of_nodup w.nd hx
      rw [id] at found
      obtain rfl := Option.some.inj (found.symm.trans hz)
      exact List.length_pos_iff.mpr (live has)
    have members : ∀ x ∈ (ms n).strands, x.id = y.id → y.member = x.member → y.starter = x.starter →
        (y.completed = false → x.completed = false) → y.member = true → y.completed = false →
        ∃ q f rest j s st g, (ms (n + 1)).strand? y.starter = some q ∧ q.frames = f :: rest ∧ j < n + 1 ∧
          BeginsAt c env (ms j) s st g (ms (j + 1)) (y.id, 0) ∧ g.act = f.act := by
      intro x hx id mem' starter active is live
      have is' : x.member = true := mem' ▸ is
      obtain ⟨q, f, rest, j, s, st, g, look, frames, lt, begins, same⟩ := (old x hx).member is' (active live)
      obtain ⟨q', link⟩ := (Invariants.Tree.reached reach x hx).2 is' (active live)
      obtain rfl := Option.some.inj (look.symm.trans link.look)
      refine ⟨q, f, rest, j, s, st, g, ?_, frames, Nat.lt_succ_of_lt lt, id ▸ begins, same⟩
      rw [starter]
      exact Invariants.starterKept w.inv step (strand?_of_nodup w.nd hx) (active live) link.look link.pending
        link.joins
    have stays : y ∈ (ms n).strands → Placed c env ms (n + 1) y := fun was =>
      ⟨fun a ha => ((old y was).ran a ha).mono le, (old y was).nest.imp fun h => h.mono le,
        borns y was rfl fun h => h, members y was rfl rfl rfl fun h => h⟩
    by_cases live : src = .terminate
    · subst live
      rw [terminateStrands step] at mem
      exact stays mem
    rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · rw [same] at mem
      exact stays mem
    obtain ⟨x', X', mv⟩ := StrandTrace.moves reach step live
    have hx : x ∈ (ms n).strands := List.mem_of_find?_eq_some look
    have idx : x.id = src.concerns := foundId look
    obtain rfl : x = x' := Option.some.inj (look.symm.trans mv.before)
    obtain rfl : X = X' := by
      have found := strand?_of_nodup w'.nd moved.has
      rw [moved.id, idx] at found
      exact Option.some.inj (found.symm.trans mv.here)
    have was := old x hx
    have begins : ∀ {a a' : ActId} {ks : List StrandId} {A : List FrameReach.Key}, x.mode = .run →
        x.pending = [] → FrameReach.keys x = (a, ks) :: A → ¬ FrameStep.Allocated (ms n) a' →
        ∀ z ∈ (ms (n + 1)).strands, a' ∈ framed z →
        ∃ f, f.act = a ∧ BeginsAt c env (ms n) src.concerns x f (ms (n + 1)) a' := begins_head reach step live look
    rcases moved.strands y mem with eq | ⟨was', _⟩ | born
    · -- The strand that steps.
      have id : y.id = x.id := by rw [eq, moved.id]
      have hy : framed y = framed X := by rw [eq]
      have live' : y.frames ≠ [] → x.frames ≠ [] := by
        intro has none'
        have empty : FrameReach.keys x = [] := by simp [FrameReach.keys, none']
        have some' : FrameReach.keys X ≠ [] := by
          rw [← eq]
          simpa [FrameReach.keys] using has
        cases moved.turn with
        | same hk _ _ => exact some' (hk.trans empty)
        | drop hk _ _ => exact some' (hk.trans empty)
        | joined _ hk _ _ _ _ => exact some' (hk.trans empty)
        | push _ _ hk _ _ _ _ _ _ => rw [hk] at empty; cases empty
        | pop _ _ hk _ _ _ _ => rw [hk] at empty; cases empty
        | discard _ _ hk _ _ _ => rw [hk] at empty; cases empty
        | tail _ _ hk _ _ _ _ _ => rw [hk] at empty; cases empty
        | link _ _ hk _ _ _ _ _ _ _ => rw [hk] at empty; cases empty
      have ran' : ∀ a ∈ framed x, Ran c env ms (n + 1) y.id a := fun a ha => id ▸ (was.ran a ha).mono le
      have nest' : (framed x).Pairwise fun b a => Above c env ms (n + 1) a b := was.nest.imp fun h => h.mono le
      suffices both : (∀ a ∈ framed X, Ran c env ms (n + 1) y.id a) ∧
          (framed X).Pairwise fun b a => Above c env ms (n + 1) a b from
        ⟨by rw [hy]; exact both.1, by rw [hy]; exact both.2, borns x hx id.symm live',
          members x hx id.symm (by rw [eq]; exact mv.same.member) (by rw [eq]; exact mv.same.starter)
            fun _ => moved.live⟩
      -- One begun on this strand from its running frame.
      have next : ∀ {a a' : ActId} {ks : List StrandId} {A : List FrameReach.Key}, x.mode = .run →
          x.pending = [] → FrameReach.keys x = (a, ks) :: A → ¬ FrameStep.Allocated (ms n) a' → a' ∈ framed X →
          Ran c env ms (n + 1) y.id a' ∧ BegunFrom c env ms (n + 1) a a' := by
        intro a a' ks A mode pending hk fresh ha
        obtain ⟨f, e, b⟩ := begins mode pending hk fresh X moved.has ha
        have top : a ∈ framed x := by
          unfold framed
          rw [hk]
          exact List.mem_cons_self
        refine ⟨.step (g := f) (e ▸ ran' a top) (id ▸ idx ▸ b) (Nat.lt_succ_self n) moved.has (eq ▸ rfl) ha,
          .step (g := f) (e ▸ .self) b (Nat.lt_succ_self n)⟩
      have sameKeys : FrameReach.keys X = FrameReach.keys x → (∀ a ∈ framed X, Ran c env ms (n + 1) y.id a) ∧
          (framed X).Pairwise fun b a => Above c env ms (n + 1) a b := by
        intro hk
        have e : framed X = framed x := by unfold framed; rw [hk]
        rw [e]
        exact ⟨ran', nest'⟩
      cases moved.turn with
      | same hk _ _ => exact sameKeys hk
      | drop hk _ _ => exact sameKeys hk
      | joined _ hk _ _ _ _ => exact sameKeys hk
      | @push a ks A N mode pending hk hK _ nodup fr _ _ =>
        have ex : framed x = a :: A.map (·.1) := by unfold framed; rw [hk]; rfl
        have eX : framed X = N.map (·.1) ++ a :: A.map (·.1) := by
          unfold framed
          rw [hK, List.map_append]
          rfl
        have each : ∀ b ∈ N.map (·.1), ¬ FrameStep.Allocated (ms n) b ∧ b ∈ framed X := by
          intro b hb
          obtain ⟨k, hk', e⟩ := List.mem_map.mp hb
          exact ⟨e ▸ (fr k hk').1, by rw [eX]; exact List.mem_append_left _ hb⟩
        refine ⟨fun b hb => ?_, ?_⟩
        · have hb' := hb
          rw [eX] at hb'
          rcases List.mem_append.mp hb' with here | below
          · exact (next mode pending hk (each b here).1 hb).1
          · exact ran' b (by rw [ex]; exact below)
        · rw [eX]
          refine nest_push nodup (fun b hb d hd ne => ?_)
            (fun b hb => (next mode pending hk (each b hb).1 (each b hb).2).2) (ex ▸ nest')
          obtain ⟨f, e, one⟩ := begins mode pending hk (each d hd).1 X moved.has (each d hd).2
          obtain ⟨f', e', two⟩ := begins mode pending hk (each b hb).1 X moved.has (each b hb).2
          have ff : f = f' := by
            obtain ⟨_, h₁⟩ := one.running.2.2.2.2.2
            obtain ⟨_, h₂⟩ := two.running.2.2.2.2.2
            exact (List.cons.inj (h₁.symm.trans h₂)).1
          subst ff
          refine .inr ⟨f, ⟨n, _, x, X, b, Nat.lt_succ_self n, one, two, moved.has, (each d hd).2, (each b hb).2,
            Ne.symm ne⟩, ?_⟩
          rw [e]
          exact (next mode pending hk (each b hb).1 (each b hb).2).2
      | @pop a A g mode pending hk hK _ _ _ =>
        have ex : framed x = a :: framed X := by unfold framed; rw [hk, hK]; rfl
        rw [ex] at ran' nest'
        exact ⟨fun b hb => ran' b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.mp nest').2⟩
      | discard _ _ _ hK _ _ =>
        have e : framed X = [] := by unfold framed; rw [hK]; rfl
        rw [e]
        exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
      | @tail a b A mode pending hk hK _ al _ _ =>
        have ex : framed x = a :: A.map (·.1) := by unfold framed; rw [hk]; rfl
        have eX : framed X = b :: A.map (·.1) := by unfold framed; rw [hK]; rfl
        have up := next mode pending hk al (by rw [eX]; exact List.mem_cons_self)
        rw [ex] at ran' nest'
        rw [eX]
        refine ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, (List.pairwise_cons.mp nest').2⟩⟩
        · rcases List.mem_cons.mp hd with e | below
          · rw [e]
            exact up.1
          · exact ran' d (List.mem_cons_of_mem _ below)
        · exact ((List.pairwise_cons.mp nest').1 d hd).trans up.2
      | link _ _ hk hK _ _ _ _ _ _ =>
        have e : framed X = framed x := by unfold framed; rw [hk, hK]; rfl
        rw [e]
        exact ⟨ran', nest'⟩
    · exact stays was'
    · -- A strand the step started.
      have bn := FrameReach.Struct.moved_born moved y born
      have only : framed y = [(y.id, 0)] := by unfold framed; rw [bn.keys]; rfl
      have fresh : ¬ FrameStep.Allocated (ms n) (y.id, 0) := fun al => bn.fresh al.2
      obtain ⟨a, ks, ks', A, mode, pending, hk, hK, none', kid⟩ : ∃ a ks ks' A, x.mode = .run ∧ x.pending = [] ∧
          FrameReach.keys x = (a, ks) :: A ∧ FrameReach.keys X = (a, ks') :: A ∧ X.pending = [] ∧
          (y.id ∈ ks' ∨ X.mode.joins y.id = true) := by
        cases moved.turn with
        | link mode pending hk hK none' _ _ kids _ _ => exact ⟨_, _, _, _, mode, pending, hk, hK, none', kids y born⟩
        | _ => cases born
      obtain ⟨f, e, b⟩ := begins mode pending hk fresh y mem (by rw [only]; exact List.mem_cons_self)
      refine ⟨fun d hd => ?_, by rw [only]; exact List.pairwise_singleton _ _, fun _ _ => ?_, fun is _ => ?_⟩
      · rw [only] at hd
        rw [List.mem_singleton.mp hd]
        have ne : y.id ≠ [] := by
          intro none'
          refine bn.fresh ?_
          rw [none']
          exact FrameStep.reservedNil _
        have ran : Ran c env ms (n + 1) y.id (firstAct (P := P) c y.id) := .first
        rw [firstAct_of_ne ne] at ran
        exact ran
      · refine ⟨n, _, x, f, A.length, Nat.lt_succ_self n, b, X, ks', A, mv.here, ?_, rfl, fun _ => ?_, ?_⟩
        · rw [e, hK]
          exact List.suffix_refl _
        · rw [none']
          rfl
        · rw [e]
          exact kid.imp_right fun j => ⟨hK, j⟩
      · have ne : y.id ≠ src.concerns := by
          intro h
          have res := w.inv.ids x hx
          rw [idx, ← h] at res
          exact bn.fresh res
        have starter : y.starter = src.concerns := by
          rcases mv.each y.id y ne (strand?_of_nodup w'.nd mem) with there | ⟨_, ar⟩
          · have res := w.inv.ids y (List.mem_of_find?_eq_some there)
            exact absurd res bn.fresh
          · exact (ar.starter is).1.trans (foundId mv.here)
        cases frames : X.frames with
        | nil =>
          unfold FrameReach.keys at hK
          rw [frames] at hK
          cases hK
        | cons f' fs' =>
          refine ⟨X, f', fs', n, _, x, f, by rw [starter]; exact mv.here, frames, Nat.lt_succ_self n, b, ?_⟩
          unfold FrameReach.keys at hK
          rw [frames] at hK
          exact e.trans (congrArg Prod.fst (List.cons.inj hK).1).symm

/-! ## An activation in use and the strand that steps -/

section
variable (run : RunTo c env ms p)
include run

/-- An activation in use has a frame begun from it on the strand it ran on. -/
theorem home {a : ActId} (h : BegunFrom c env ms p act a) : ∀ y ∈ (ms p).strands, Ran c env ms p y.id a →
    (∃ b ∈ framed y, BegunFrom c env ms p act b) →
    ∃ t ∈ (ms p).strands, Ran c env ms p t.id act ∧ ∃ b ∈ framed t, BegunFrom c env ms p act b := by
  have reach := run.started (Nat.le_refl p)
  induction h with
  | self => exact fun y hy ran has => ⟨y, hy, ran, has⟩
  | @step j s st g next before begins lt ih =>
    intro y hy ran has
    generalize e : next = a at ran
    cases ran with
    | first =>
      subst e
      have ne : y.id ≠ [] := by
        intro nil
        have first : FrameStep.Allocated (ms 0) (firstAct (P := P) c y.id) := by
          rw [run.1, nil, firstAct_root]
          exact entry_allocated (env := env) (.refl _)
        exact (begun_fresh begins).1 (allocated_along (run.started (Nat.zero_le _))
          (run.reaches (Nat.zero_le _) (Nat.le_of_lt lt)) first)
      rw [firstAct_of_ne ne] at begins
      have live : y.frames ≠ [] := by
        obtain ⟨b, hb, _⟩ := has
        obtain ⟨h, hh, _⟩ := mem_framed.mp hb
        exact List.ne_nil_of_mem hh
      obtain ⟨j', s', st', g', k, lt', begins', x, ks, A, look, suf, _⟩ := (placed run p (Nat.le_refl _) y hy).born ne live
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
      have hx := List.mem_of_find?_eq_some look
      have there : g.act ∈ framed x := List.mem_map.mpr ⟨_, suf.subset List.mem_cons_self, rfl⟩
      exact ih x hx ((placed run p (Nat.le_refl _) x hx).ran _ there) ⟨_, there, before⟩
    | step ran' begins' lt' _ _ _ =>
      subst e
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
      exact ih y hy ran' has

/-- Where nothing began with the activation on its strand, the running frame
of a strand with a frame begun from it was begun from it. -/
theorem head_begun (alone : ∀ g, ¬ Twin c env ms p g act) {t : Strand P} (ht : t ∈ (ms p).strands) {f : Frame P}
    {rest : List (Frame P)} (frames : t.frames = f :: rest) {b : ActId} (hb : b ∈ framed t)
    (from_ : BegunFrom c env ms p act b) : BegunFrom c env ms p act f.act := by
  have e : framed t = f.act :: rest.map (·.act) := by
    unfold framed FrameReach.keys
    rw [frames]
    simp [FrameReach.key]
  have nest := (placed run p (Nat.le_refl _) t ht).nest
  rw [e] at hb nest
  rcases List.mem_cons.mp hb with rfl | below
  · exact from_
  · rcases (List.pairwise_cons.mp nest).1 b below with up | ⟨g, twin, up⟩
    · exact from_.trans up
    · obtain ⟨j, s, st, y, d, lt, begins, _⟩ := id twin
      rcases begun_pred run from_ begins lt with rfl | before
      · exact absurd twin (alone g)
      · exact before.trans up

/-- Where an unfinished strand is under a member, its first activation was
begun from the member's. -/
theorem under_first {w t : StrandId} (h : Under (ms p) w t) : ∀ r, (ms p).strand? t = some r →
    r.completed = false → BegunFrom c env ms p (firstAct (P := P) c w) (firstAct (P := P) c t) := by
  have reach := run.started (Nat.le_refl p)
  induction h with
  | self => exact fun _ _ _ => .self
  | @member t st look is _ ih =>
    intro r look' live
    obtain rfl := Option.some.inj (look.symm.trans look')
    have mem := List.mem_of_find?_eq_some look
    obtain ⟨q, f, rest, j, s, x, g, found, frames, lt, begins, same⟩ :=
      (placed run p (Nat.le_refl _) st mem).member is live
    obtain ⟨q', link⟩ := (Invariants.Tree.reached reach st mem).2 is live
    obtain rfl := Option.some.inj (found.symm.trans link.look)
    have ran := (placed run p (Nat.le_refl _) q (List.mem_of_find?_eq_some found)).ran f.act
      (mem_framed.mpr ⟨f, by rw [frames]; exact List.mem_cons_self, rfl⟩)
    rw [foundId found] at ran
    have top := (ih q found link.active).trans ran.begun
    rw [← same] at top
    have first := BegunFrom.step top begins lt
    have ne := started_ne_root begins
    rw [foundId look] at first ne
    rwa [firstAct_of_ne ne]

/-- So was each of its frames. -/
theorem under_begun {w t : StrandId} (h : Under (ms p) w t) (r : Strand P) (look : (ms p).strand? t = some r)
    (live : r.completed = false) (a : ActId) (ha : a ∈ framed r) :
    BegunFrom c env ms p (firstAct (P := P) c w) a := by
  have ran := (placed run p (Nat.le_refl _) r (List.mem_of_find?_eq_some look)).ran a ha
  rw [foundId look] at ran
  exact (under_first run h r look live).trans ran.begun

omit [Code C P] run in
theorem under_active {m : Machine P} (tree : Invariants.Tree m) {w t : StrandId} (h : Under m w t) :
    ∀ r, m.strand? t = some r → r.completed = false → ∃ r', m.strand? w = some r' ∧ r'.completed = false := by
  induction h with
  | self => exact fun r look live => ⟨r, look, live⟩
  | @member t st look is _ ih =>
    intro r look' live
    obtain rfl := Option.some.inj (look.symm.trans look')
    obtain ⟨q, link⟩ := (tree st (List.mem_of_find?_eq_some look)).2 is live
    exact ih q link.look link.active

omit run in
/-- Each new activation belongs to the origin of its caller or an origin
directly below it, including the origins of members run in order. -/
theorem begun_prefix {a b : ActId} (h : BegunFrom c env ms p a b) : a.1 <+: b.1 := by
  induction h with
  | self => exact List.prefix_refl _
  | @step j s st g b _ begins _ ih =>
    obtain ⟨reach, _, look, _, _, rest, stack⟩ := begins.running
    have w := FrameReach.struct_reaches reach
    have org : (ms j).originOf s = g.act.1 := by
      rw [w.org st (List.mem_of_find?_eq_some look) g (by rw [stack]; exact List.mem_cons_self)]
      simp [Machine.originOf, look, Strand.origin, stack]
    obtain ⟨fresh, y, mem, framed', _⟩ := begun_fresh begins
    have step : stepAt c env (ms j) (.strand s) = some (ms (j + 1)) := begins.step
    have new := (FrameReach.struct_reaches (reach.tail step)).alive y mem b (List.mem_append_left _ framed')
    have was : b ∉ (ms j).store.acts := fun old => fresh (w.inv.acts b old)
    have next := StrandOrder.begun_origin reach step was new
    change b.1 = (ms j).originOf s ∨ ∃ q, b.1 = (ms j).originOf s ++ [q] ∧ ¬ Present (ms j) b.1 at next
    rw [org] at next
    rcases next with eq | ⟨q, eq, _⟩
    · rwa [eq]
    · exact chain ih ⟨[q], eq.symm⟩

/-- Where a step finds an activation in use, whose strand `t` runs a frame begun
from it: the step is made for an activation begun from it, or the two strands
are under two members of one taken run, one of which began each frame of the
strand and the other the activation, or a started context contains one of them
and not the other. -/
theorem standing_of (used : InUse c env ms p act)
    (runs : ∀ t ∈ (ms p).strands, ∀ f rest, t.frames = f :: rest → ∀ b ∈ framed t, BegunFrom c env ms p act b →
      BegunFrom c env ms p act f.act) {src : StepSource}
    (live : src ≠ .terminate) (step : stepAt c env (ms p) src = some n) {st : Strand P}
    (look : (ms p).strand? src.concerns = some st) {a : ActId} (made : Ran c env ms p src.concerns a)
    (own : ∀ b ∈ framed st, BegunFrom c env ms p act b → BegunFrom c env ms p act a) :
    BegunFrom c env ms p act a ∨
      ∃ t y h, (ms p).strand? t = some y ∧ y.completed = false ∧ h ∈ y.frames ∧ BegunFrom c env ms p act h.act ∧
        Ran c env ms p t act ∧
        ((∃ v v', v ≠ v' ∧ Siblings (ms p) v v' ∧ Under (ms p) v src.concerns ∧ Under (ms p) v' t ∧
          (∀ a ∈ framed st, BegunFrom c env ms p (firstAct (P := P) c v) a) ∧
          BegunFrom c env ms p (firstAct (P := P) c v') act) ∨
          ∃ x, x ≠ [] ∧ IsContext (ms p) x ∧ ¬ (x <+: src.concerns ↔ x <+: t)) := by
  have reach := run.started (Nat.le_refl p)
  have w := FrameReach.struct_reaches reach
  have tree := Invariants.Tree.reached reach
  have log := StrandTrace.logged reach
  obtain ⟨y, hy, h, hh, from_⟩ := used
  have hb : h.act ∈ framed y := mem_framed.mpr ⟨h, hh, rfl⟩
  obtain ⟨t, ht, ran, b, bt, begun⟩ := home run from_ y hy ((placed run p (Nat.le_refl _) y hy).ran _ hb)
    ⟨_, hb, from_⟩
  have found : (ms p).strand? t.id = some t := strand?_of_nodup w.nd ht
  -- A strand with a frame has not completed.
  have going : ∀ z ∈ (ms p).strands, z.frames ≠ [] → z.completed = false := by
    intro z hz has
    cases done : z.completed with
    | false => rfl
    | true =>
      have none' := w.done z hz done
      simp only [FrameReach.owned, List.append_eq_nil_iff, List.map_eq_nil_iff, FrameReach.keys] at none'
      exact absurd none'.1 has
  cases top : t.frames with
  | nil =>
    obtain ⟨h', hh', _⟩ := mem_framed.mp bt
    rw [top] at hh'
    cases hh'
  | cons f₀ rest₀ =>
  have head := runs t ht f₀ rest₀ top b bt begun
  have active : st.completed = false := by
    obtain ⟨_, _, mv⟩ := StrandTrace.moves reach step live
    exact mv.adds.active _ _ rfl look
  have active' : t.completed = false := going t ht (by rw [top]; exact List.cons_ne_nil _ _)
  by_cases one : src.concerns = t.id
  · rw [one] at look
    obtain rfl := Option.some.inj (look.symm.trans found)
    exact .inl (own b bt begun)
  obtain ⟨d, context, above⟩ := StrandOrder.top log _ src.concerns (Nat.le_refl _) ⟨st, look⟩
  obtain ⟨d', context', above'⟩ := StrandOrder.top log _ t.id (Nat.le_refl _) ⟨t, found⟩
  by_cases same : d = d'
  · subst same
    rcases above.fork above' with down | up | ⟨v, v', r, r', ne, look₁, is₁, look₂, is₂, starter, under, under'⟩
    · -- The strand that steps would wait for a member.
      exfalso
      rcases down.child with eq | ⟨v, r, look₁, is, starter, under⟩
      · exact one eq.symm
      · obtain ⟨r', found', unfinished⟩ := under_active tree under t found active'
        obtain rfl := Option.some.inj (look₁.symm.trans found')
        obtain ⟨q, link⟩ := (tree r (List.mem_of_find?_eq_some look₁)).2 is unfinished
        obtain ⟨_, _, mv⟩ := StrandTrace.moves reach step live
        have ends := (mv.adds.joins r.starter q r.id starter link.look link.pending link.joins).1 r
          (by rw [foundId look₁]; exact look₁)
        rw [unfinished] at ends
        cases ends
    · rcases up.child with eq | ⟨v, r, look₁, is, starter, under⟩
      · exact absurd eq one
      · refine .inl ?_
        obtain ⟨r', found', unfinished⟩ := under_active tree under st look active
        obtain rfl := Option.some.inj (look₁.symm.trans found')
        obtain ⟨q, f, rest', j, s, x, g, there, frames', lt, begins, eq⟩ :=
          (placed run p (Nat.le_refl _) r (List.mem_of_find?_eq_some look₁)).member is unfinished
        rw [starter, found] at there
        obtain rfl := Option.some.inj there
        rw [top] at frames'
        obtain ⟨rfl, _⟩ := List.cons.inj frames'
        rw [← eq] at head
        have first := BegunFrom.step head begins lt
        have ne := started_ne_root begins
        rw [foundId look₁] at first ne
        have on := (under_first run under st look active).trans made.begun
        rw [firstAct_of_ne ne] at on
        exact first.trans on
    · refine .inr ⟨t.id, t, f₀, found, active', by rw [top]; exact List.mem_cons_self, head, ran, .inl ?_⟩
      have unfinished : ∀ {v z : StrandId} {r q : Strand P}, Under (ms p) v z → (ms p).strand? z = some q →
          q.completed = false → (ms p).strand? v = some r → r.completed ≠ true := by
        intro v z r q under look' go look'' done
        obtain ⟨r', found', no⟩ := under_active tree under q look' go
        obtain rfl := Option.some.inj (look''.symm.trans found')
        rw [no] at done
        cases done
      obtain ⟨k, e, b₁⟩ := log.begun v r look₁ (log.apart look₁ is₁).2.1
      obtain ⟨k', e', b₂⟩ := log.begun v' r' look₂ (log.apart look₂ is₂).2.1
      rcases Nat.lt_trichotomy k k' with less | eq | more
      · rcases after is₁ b₁ less b₂.here ((b₂.starter is₂).trans starter.symm) with beside | ⟨done, _⟩
        · rcases beside.2 v' b₂.kind with eq | siblings
          · exact absurd eq.symm ne
          · exact ⟨v, v', ne, siblings_symm siblings, under, under', under_begun run under st look active,
              (under_first run under' t found active').trans ran.begun⟩
        · exact absurd done (unfinished under look active look₁)
      · subst eq
        obtain rfl := Option.some.inj (b₁.here.symm.trans b₂.here)
        have eq := b₁.kind.symm.trans b₂.kind
        cases eq
        exact absurd rfl ne
      · rcases after is₂ b₂ more b₁.here ((b₁.starter is₁).trans starter) with beside | ⟨done, _⟩
        · rcases beside.2 v b₁.kind with eq | siblings
          · exact absurd eq ne
          · exact ⟨v, v', ne, siblings, under, under', under_begun run under st look active,
              (under_first run under' t found active').trans ran.begun⟩
        · exact absurd done (unfinished under' found active' look₂)
  · refine .inr ⟨t.id, t, f₀, found, active', by rw [top]; exact List.mem_cons_self, head, ran, .inr ?_⟩
    by_cases pre : d <+: t.id
    · refine ⟨d', ?_, context', fun iff => ?_⟩
      · rintro rfl
        exact same (equal (above'.above log context pre) (Nat.zero_le _))
      · exact same (equal (above'.above log context pre)
          (lengthLe (above.above log context' (iff.mpr (above'.pre log)))))
    · refine ⟨d, ?_, context, fun iff => pre (iff.mp (above.pre log))⟩
      rintro rfl
      exact pre ⟨_, List.nil_append _⟩

/-- `standing_of` for an activation begun alone on its strand, and the running
frame of the strand that steps. -/
theorem standing (used : InUse c env ms p act) (alone : ∀ g, ¬ Twin c env ms p g act) {src : StepSource}
    (live : src ≠ .terminate) (step : stepAt c env (ms p) src = some n) {st : Strand P} {fr : Frame P}
    {rest : List (Frame P)} (look : (ms p).strand? src.concerns = some st) (frames : st.frames = fr :: rest) :
    BegunFrom c env ms p act fr.act ∨
      ∃ t y h, (ms p).strand? t = some y ∧ y.completed = false ∧ h ∈ y.frames ∧ BegunFrom c env ms p act h.act ∧
        Ran c env ms p t act ∧
        ((∃ v v', v ≠ v' ∧ Siblings (ms p) v v' ∧
          (∀ a ∈ framed st, BegunFrom c env ms p (firstAct (P := P) c v) a) ∧
          BegunFrom c env ms p (firstAct (P := P) c v') act) ∨
          ∃ x, x ≠ [] ∧ IsContext (ms p) x ∧ ¬ (x <+: src.concerns ↔ x <+: t)) := by
  have hs := List.mem_of_find?_eq_some look
  have made : Ran c env ms p src.concerns fr.act := by
    rw [← foundId look]
    exact (placed run p (Nat.le_refl _) st hs).ran _ (mem_framed.mpr ⟨fr, by rw [frames]; exact List.mem_cons_self, rfl⟩)
  rcases standing_of run used (fun t ht f rest frames b hb from_ => head_begun run alone ht frames hb from_) live step
    look made (fun b hb from_ => head_begun run alone hs frames hb from_) with own |
      ⟨t, y, h, found, active, mem, below, ran, split⟩
  · exact .inl own
  refine .inr ⟨t, y, h, found, active, mem, below, ran, split.imp_left ?_⟩
  rintro ⟨v, v', ne, siblings, _, _, rest⟩
  exact ⟨v, v', ne, siblings, rest⟩


end

end CallProof
end Kernel
