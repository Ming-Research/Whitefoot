import Whitefoot.ArgumentPaths
import Whitefoot.DescribeProof.CallPath

/-!
# The turns of the execution that returned

Chapter 9 numbers turns from zero. The state proof names an occurrence
by the machines before it, newest first. Use its length as the turn,
including for the step that enters the callee. This keeps the intervening
steps of other strands and distinguishes repeated visits to a point.
-/

namespace Kernel.DescribeProof.Returns

open ReadyArrivalsProof

section

variable {C P : Type} {m n : Machine P} {prior later : List (Machine P)}

/-- Only indices through the current machine are used by `RunTo`. -/
def turn (m : Machine P) (prior : List (Machine P)) (i : Nat) : Machine P :=
  ((fromStart (m :: prior))[i]?).getD m

theorem turn_get (m : Machine P) (prior : List (Machine P)) {i : Nat} (le : i ≤ prior.length) :
    (fromStart (m :: prior))[i]? = some (turn m prior i) := by
  have lt : i < (fromStart (m :: prior)).length := by
    simp only [fromStart, List.length_reverse, List.length_cons]
    omega
  simp only [turn, List.getElem?_eq_getElem lt, Option.getD_some]

theorem turn_suffix (m : Machine P) (prior : List (Machine P)) {i : Nat} (le : i ≤ prior.length) :
    ∃ l, (turn m prior i :: l) <:+ (m :: prior) ∧ l.length = i := by
  obtain ⟨more, l, eq, size⟩ := machine_at _ _ _ (turn_get m prior le)
  exact ⟨l, ⟨more, eq.symm⟩, size⟩

theorem turn_eq (sub : (n :: later) <:+ (m :: prior)) : turn m prior later.length = n := by
  have size := sub.length_le
  simp only [List.length_cons] at size
  obtain ⟨l, there, len⟩ := turn_suffix m prior (i := later.length) (by omega)
  have eq := (List.suffix_of_suffix_length_le there sub (by simp [len])).eq_of_length (by simp [len])
  exact (List.cons.inj eq).1

theorem turn_run [Code C P] {c : C} {env : Env} (ex : Execution c env (m :: prior)) :
    RunTo c env (turn m prior) prior.length := by
  obtain ⟨start, steps⟩ := execution_steps ex
  exact ⟨Option.some.inj ((turn_get m prior (Nat.zero_le _)).symm.trans start),
    fun i lt => steps i _ _ (turn_get m prior (Nat.le_of_lt lt)) (turn_get m prior lt)⟩

end

/-- The calling turn, the turn at which the callee first runs and
the returning turn all refer to this execution. The depth bound is
on every intervening turn, including the returning one. -/
theorem call_turns {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made n atEnd : Machine SourcePt} {prior earlier later : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {g h below : Frame SourcePt} {strand under : Strand SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {rs : List Owned} {callers : List (Frame SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (returns : FrameReturns R src prior s under n later h rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = h :: below :: callers) (caller : below.act = g.act)
    (kept : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct) :
    let ms := turn m prior
    RunTo (R.started src start received) env ms prior.length ∧
    (∀ i, i < prior.length → CallWrites.Direct (R.started src start received) env (ms i)) ∧
    ms earlier.length = made ∧ ms later.length = n ∧ ms prior.length = m ∧ later.length < prior.length ∧
    (ms (earlier.length + 1) :: made :: earlier) <:+ prior ∧
    stepBy (R.started src start received) env made s = some (ms (earlier.length + 1)) ∧
    CallWrites.DirectPath (R.started src start received) env s strand.frames.length (ms (earlier.length + 1)) n ∧
    ∀ i, earlier.length + 1 < i → i ≤ later.length → FrameReach.Deep (ms i) s strand.frames.length := by
  obtain ⟨first, step, _, segment⟩ := callee_segment ex row returns after frames caller kept
  have path := segment.directPath (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons _ _)))
    fun k l sub => direct k l (sub.trans ((List.suffix_cons _ _).trans returns.before))
  have last : later.length < prior.length := returns.before.length_le
  have sub := returns.before.trans (List.suffix_cons m prior)
  have next : turn m prior (earlier.length + 1) = first := turn_eq (segment.starts.trans sub)
  refine ⟨turn_run ex, ?_, turn_eq (row.before.trans (List.suffix_cons m prior)), turn_eq sub,
    turn_eq (List.suffix_refl _), last, ?_, next.symm ▸ step, next.symm ▸ path, ?_⟩
  · intro i lt
    obtain ⟨l, there, len⟩ := turn_suffix m prior (Nat.le_of_lt lt)
    apply direct _ l
    rcases List.suffix_cons_iff.mp there with eq | sub'
    · exact (Nat.ne_of_lt lt (len.symm.trans (congrArg List.length (List.cons.inj eq).2))).elim
    · exact sub'
  · rw [next]
    exact segment.starts.trans returns.before
  intro i gt le
  obtain ⟨l, there, len⟩ := turn_suffix m prior (Nat.le_trans le (Nat.le_of_lt last))
  exact segment.deep _ l (List.suffix_of_suffix_length_le there sub
    (by simp only [List.length_cons]; omega)) (by omega)

end Kernel.DescribeProof.Returns
