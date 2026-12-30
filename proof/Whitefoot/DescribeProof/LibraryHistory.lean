import Whitefoot.FrameHistory
import Whitefoot.DescribeProof.FrameLevels
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.CallProof.Standing

/-! # The actual installation cut of an ordinary supplied invocation

The entry step is fresh in the ordinary allocator. From that cut onward
the frame stays on its own strand at its original depth, including when
other frames stand above it. The interval is on the given execution.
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

end FrameSlot

/-- In the ordinary model the stored entry history is exactly the first
cut of the continuous slot interval. This uses the actual call or start
and does not assume any successful return. -/
theorem LibraryRun.birth {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m m₀ : Machine SourcePt} {prior before : List (Machine SourcePt)} {s s₀ : StrandId}
    {st st₀ : Strand SourcePt} {f f₀ : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {store : Store}
    {args : List (String × Held)} {received : start.Formed}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    ∃ depth,
      let slot := FrameSlot.mk s₀ depth f₀.act
      slot.born? (m₀ :: before) = some before.length ∧
      slot.Through (m₀ :: before) (m :: prior) ∧ slot.born? (m :: prior) = some before.length := by
  obtain ⟨_, _, found, pending, _, below, stack⟩ := h.run.began
  let slot := FrameSlot.mk s₀ below.length f₀.act
  have first : FrameReach.At m₀ s₀ below.length f₀.act :=
    FrameLevels.at_frames found (above := []) stack (fun _ => by rw [pending]; rfl)
  have active : slot.live m₀ = true := FrameSlot.live_of_level (slot := slot) first
  have through : slot.Through (m₀ :: before) (m :: prior) := by
    refine ⟨h.within, fun n tail left right => ?_⟩
    have prefix := execution_suffix _ _ _ ex right
    exact FrameSlot.live_of_level (slot := slot) (FrameLevels.level_kept first tail n prefix left
      (fun u earlier a b => h.stays u earlier a (b.trans right))).1
  have absent : slot.born? before = none := by
    obtain ⟨_, made, earlier, eq, began⟩ := h.began
    have entry := execution_suffix _ _ _ ex h.within
    rw [eq] at entry ⊢
    have reach := newest_reached (execution_tail entry).2
    cases live : slot.live made with
    | false => simp [FrameSlot.born?, live]
    | true => exact (began.fresh (FrameSlot.allocated reach live)).elim
  have birth : slot.born? (m₀ :: before) = some before.length := by
    simp [FrameSlot.born?, active, absent]
  exact ⟨below.length, birth, through, (FrameSlot.born_iff birth h.within).mpr through⟩

end Kernel
