import Whitefoot.FrameHistory
import Whitefoot.DescribeProof.FrameLevels
import Whitefoot.CallProof.Standing

/-! # Ordinary activation numbers identify a continuous frame interval

This direction uses monotone allocation. A retry that reuses numbers
must instead supply the interval from its actual frame transitions.
-/

namespace Kernel

open DescribeProof ReadyArrivalsProof

namespace FrameSlot

variable {P : Type} {m : Machine P} {slot : FrameSlot}

theorem live_of_level (level : FrameReach.At m slot.strand slot.depth slot.act) :
    slot.live m = true := by
  obtain ⟨x, kids, below, found, ⟨above, stack⟩, len, _⟩ := level
  have key : (FrameReach.keys x).reverse[slot.depth]? = some (slot.act, kids) := by
    rw [← stack, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.getElem?_append_right (by simp [len])]
    simp [len]
  rw [FrameReach.keys, ← List.map_reverse, List.getElem?_map] at key
  obtain ⟨g, at_, eq⟩ := Option.map_eq_some_iff.mp key
  have act : g.act = slot.act := congrArg Prod.fst eq
  simp [live, frame?, found, at_, act]

theorem allocated {C : Type} [Code C P] {c : C} {env : Env}
    (reach : Reaches c env (Machine.start c) m) (active : slot.live m = true) :
    FrameStep.Allocated m slot.act := by
  cases found : m.strand? slot.strand with
  | none => simp [live, frame?, found] at active
  | some x =>
    cases at_ : x.frames.reverse[slot.depth]? with
    | none => simp [live, frame?, found, at_] at active
    | some g =>
      have act : g.act = slot.act := by simpa [live, frame?, found, at_] using active
      have mem : g ∈ x.frames := List.mem_reverse.mp (List.mem_of_getElem? at_)
      exact CallProof.frame_allocated reach (List.mem_of_find?_eq_some found)
        (CallProof.mem_framed.mpr ⟨g, mem, act⟩)

theorem ordinary {C : Type} [Code C P] {c : C} {env : Env} {n : Machine P}
    {before later : List (Machine P)} {s t : StrandId} {x y : Strand P} {f g : Frame P}
    (ex : Execution c env (n :: later)) (sub : (m :: before) <:+ (n :: later))
    (found : m.strand? s = some x) (pending : x.pending = [])
    (top : ∃ below, x.frames = f :: below)
    (look : n.strand? t = some y) (empty : y.pending = [])
    (last : ∃ below, y.frames = g :: below) :
    Same (m :: before) (n :: later) s t x y f g ↔ g.act = f.act := by
  refine ⟨fun h => h.number, fun eq => ?_⟩
  obtain ⟨below, stack⟩ := top
  obtain ⟨rest, frames⟩ := last
  have level := FrameLevels.at_frames found (above := []) (callers := below) (g := f)
    stack (fun _ => by rw [pending]; rfl)
  have first := newest_reached (execution_suffix _ m before ex sub)
  have al := CallProof.frame_allocated first (List.mem_of_find?_eq_some found)
    (CallProof.mem_framed.mpr ⟨f, by rw [stack]; exact List.mem_cons_self, rfl⟩)
  have final : n.hasFrame f.act :=
    ⟨y, List.mem_of_find?_eq_some look, g, by rw [frames]; exact List.mem_cons_self, eq⟩
  have kept : ∀ u l, (m :: before) <:+ (u :: l) → (u :: l) <:+ (n :: later) →
      u.hasFrame f.act := by
    intro u l left right
    obtain ⟨prefix, toEnd⟩ := interval ((executionFrom_start _).mpr ex) right
    have path := (interval prefix left).2
    exact CallProof.framed_back_path (newest_reached (execution_suffix _ u l ex right))
      toEnd (CallProof.allocated_along first path al) final
  have atEnd := (FrameLevels.level_kept level later n ex sub kept).1
  have w := FrameReach.struct_reaches (newest_reached ex)
  have sid : t = s := by
    obtain ⟨z, kids, tail, here, suf, _, _⟩ := atEnd
    have old : f.act ∈ FrameReach.owned z := List.mem_append_left _
      (List.mem_map.mpr ⟨_, suf.subset List.mem_cons_self, rfl⟩)
    have now : f.act ∈ FrameReach.owned y := List.mem_append_left _
      (CallProof.mem_framed.mpr ⟨g, by rw [frames]; exact List.mem_cons_self, eq⟩)
    have same := (w.apart y (List.mem_of_find?_eq_some look) z (List.mem_of_find?_eq_some here)
      _ now).1 _ old rfl
    have yt : y.id = t := beq_iff_eq.mp (List.find?_some look)
    have zs : z.id = s := beq_iff_eq.mp (List.find?_some here)
    exact yt.symm.trans (same.trans zs)
  subst t
  have finalLevel := FrameLevels.at_frames look (above := []) (callers := rest) (g := g)
    frames (fun _ => by rw [empty]; rfl)
  rw [eq] at finalLevel
  refine ⟨rfl, ?_, eq, ?_⟩
  · simpa [frames, stack] using FrameLevels.level_unique w finalLevel atEnd
  · rw [stack, List.tail_cons]
    refine ⟨sub, fun u l left right => ?_⟩
    exact live_of_level (slot := ⟨s, below.length, f.act⟩)
      (FrameLevels.level_kept level l u (execution_suffix _ u l ex right) left
        (fun v vs a b => kept v vs a (b.trans right))).1

end FrameSlot

/-- On a supplied row of the ordinary machine the legacy identifier
test has precisely the same coverage on every given prefix. -/
theorem Invocation.ordinary {C P : Type} [Code C P] {c : Started C} {env : Env}
    {m n : Machine P} {before later : List (Machine P)} {s t : StrandId}
    {x y : Strand P} {f g : Frame P}
    (ex : Execution c env (n :: later)) (sub : (m :: before) <:+ (n :: later))
    (first : RunningFrom c.code env (startWith c.code c.start) m s x f)
    (last : RunningFrom c.code env (startWith c.code c.start) n t y g) :
    Invocation c.code env (startWith c.code c.start) m n s t x y f g ↔ g.act = f.act := by
  obtain ⟨_, _, found, pending, _, top⟩ := first
  obtain ⟨_, _, look, empty, _, stack⟩ := last
  constructor
  · rintro ⟨_, _, _, same⟩
    exact same.number
  · intro eq
    exact ⟨before, later, (executionFrom_started (c := c) _).mpr ex,
      (FrameSlot.ordinary ex sub found pending top look empty stack).mpr eq⟩

/-- Recover the old judgment even if its caller has only the two
reachability paths. Extend one prefix by the supplied path. -/
theorem Invocation.of_paths {C P : Type} [Code C P] {c : Started C} {env : Env}
    {m n : Machine P} {s t : StrandId} {x y : Strand P} {f g : Frame P}
    (first : RunningFrom c.code env (startWith c.code c.start) m s x f)
    (path : Reaches c.code env m n)
    (last : RunningFrom c.code env (startWith c.code c.start) n t y g) :
    Invocation c.code env (startWith c.code c.start) m n s t x y f g ↔ g.act = f.act := by
  obtain ⟨before, prefix, _⟩ := extendExecution first.1 (before := []) (by rfl)
  obtain ⟨later, history, sub⟩ := extendExecution path prefix
  exact Invocation.ordinary ((executionFrom_started (c := c) _).mp history) sub first last

end Kernel
