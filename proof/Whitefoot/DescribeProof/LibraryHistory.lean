import Whitefoot.DescribeProof.InstalledArguments
import Whitefoot.DescribeProof.OrdinaryFrames
import Whitefoot.FrameHistory
import Whitefoot.DescribeProof.SuppliedEntry

/-! # The actual installation cut of an ordinary supplied invocation

The entry step is fresh in the ordinary allocator. From that cut onward
the frame stays on its own strand at its original depth, including when
other frames stand above it. The interval is on the given execution.
-/

namespace Kernel

open DescribeProof ReadyArrivalsProof

/- In the ordinary model the stored entry history is exactly the first
cut of the continuous slot interval. This uses the actual call or start
and does not assume any successful return. -/
section

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m m₀ : Machine SourcePt} {prior before : List (Machine SourcePt)} {s s₀ : StrandId}
    {st st₀ : Strand SourcePt} {f f₀ : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {store : Store}
    {args : List (String × Held)}

theorem LibraryRun.installation {received : start.Formed}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    (FrameSlot.mk s st.frames.tail.length f.act).InstalledAt m₀ before (m :: prior) := by
  let slot := FrameSlot.mk s₀ st₀.frames.tail.length f₀.act
  have through : slot.Through (m₀ :: before) (m :: prior) := h.stays.through
  have absent : slot.born? before = none := by
    obtain ⟨_, made, earlier, eq, began⟩ := h.began
    have entry := execution_suffix _ _ _ ex h.within
    rw [eq] at entry ⊢
    have reach := newest_reached (execution_tail entry).2
    cases live : slot.live made with
    | false => simp [FrameSlot.born?, live]
    | true => exact (began.fresh (FrameSlot.allocated reach live)).elim
  rw [h.stays.strand, h.stays.depth, h.stays.number]
  exact ⟨absent, through⟩

/-- Two entry witnesses for this running row must agree on the whole
installation cut, even if they were obtained from different predicates. -/
theorem LibraryRun.same_entry {received : start.Formed}
    {u : Machine SourcePt} {past : List (Machine SourcePt)} {t : StrandId}
    {x : Strand SourcePt} {g : Frame SourcePt} {name : String} {other : EntrySig (R.setting src)}
    {result : (R.setting src).Ty} {writes : List (R.setting src).Ty} {initial : Store}
    {values : List (String × Held)}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (k : LibraryRun R src env start (m :: prior) m s st f u past t x g name other result writes initial values)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    m₀ = u ∧ before = past :=
  List.cons.inj ((h.installation ex).unique (k.installation ex))

/-- Compare the full installations, including the order of the arguments
and entry copies. The declaration comes from the common executing point. -/
theorem LibraryRun.same_call {received : start.Formed}
    {u : Machine SourcePt} {past : List (Machine SourcePt)} {t : StrandId}
    {x : Strand SourcePt} {g : Frame SourcePt} {name : String} {other : EntrySig (R.setting src)}
    {result : (R.setting src).Ty} {writes : List (R.setting src).Ty} {initial : Store}
    {values : List (String × Held)}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (k : LibraryRun R src env start (m :: prior) m s st f u past t x g name other result writes initial values)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    m₀ = u ∧ before = past ∧ s₀ = t ∧ st₀ = x ∧ f₀ = g ∧
    args = values ∧ store = initial ∧ fn = name ∧ sig = other ∧ ty = result ∧ written = writes := by
  obtain ⟨rfl, rfl⟩ := h.same_entry k ex
  have sid : s₀ = t := h.stays.strand.symm.trans k.stays.strand
  subst t
  obtain ⟨_, _, left, _, _, below, stack⟩ := h.run.began
  obtain ⟨_, _, right, _, _, rest, frames⟩ := k.run.began
  have strand : st₀ = x := Option.some.inj (left.symm.trans right)
  subst x
  have frame : f₀ = g := (List.cons.inj (stack.symm.trans frames)).1
  subst g
  obtain ⟨bindings, stored⟩ := h.bound.unique_installation k.bound
  have called : fn = name := Option.some.inj (h.run.point.symm.trans k.run.point)
  subst name
  have decl := Prod.mk.inj (Option.some.inj (h.run.declared.symm.trans k.run.declared))
  exact ⟨rfl, rfl, rfl, rfl, rfl, bindings, stored, rfl, decl.1, Prod.mk.inj decl.2⟩

theorem LibraryRun.birth {received : start.Formed}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    ∃ depth,
      let slot := FrameSlot.mk s₀ depth f₀.act
      slot.born? (m₀ :: before) = some before.length ∧
      slot.Through (m₀ :: before) (m :: prior) ∧ slot.born? (m :: prior) = some before.length := by
  have cut := h.installation ex
  rw [h.stays.strand, h.stays.depth, h.stays.number] at cut
  have active := cut.stays.present m₀ before (List.suffix_refl _) h.within
  exact ⟨st₀.frames.tail.length, by simp [FrameSlot.born?, active, cut.absent], cut.stays, cut.ordinal⟩

end

/-- Under ordinary allocation the occurrence-sensitive last-row
condition still rules out every subsequent readiness of this frame. -/
theorem FrameReturns.ordinary_last {R : Reader} {src : SourceProgram}
    {C : Type} [Code C SourcePt] {c : C} {env : Env}
    {prior later : List (Machine SourcePt)} {s : StrandId} {under : Strand SourcePt}
    {n atEnd : Machine SourcePt} {f : Frame SourcePt} {rs : List Owned}
    (ret : FrameReturns R src prior s under n later f rs atEnd)
    (ex : Execution c env prior) (u : Machine SourcePt) (past : List (Machine SourcePt))
    (sub : (u :: past) <:+ prior) (lt : later.length < past.length) : ¬ Ready u s f := by
  intro ready
  have ordered : (n :: later) <:+ (u :: past) :=
    List.suffix_of_suffix_length_le ret.before sub (by simp only [List.length_cons]; omega)
  obtain ⟨_, x, found, _, quiet, _, top⟩ := ret.ready
  obtain rfl := Option.some.inj (found.symm.trans ret.running)
  obtain ⟨_, y, look, _, empty, _, last⟩ := id ready
  have same := (FrameSlot.ordinary (execution_suffix _ u past ex sub) ordered found quiet top
    look empty last).mpr rfl
  exact ret.last u past sub lt same.through ready

end Kernel
