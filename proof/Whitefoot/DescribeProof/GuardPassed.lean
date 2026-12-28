import Whitefoot.DescribeProof.Arrivals
import Whitefoot.DescribeProof.Forms.Began

/-!
# The step that lets a waiting strand into a block (part L8, #2026)

An activation that waits at an atomic statement comes to the statement's block by
one step, of the machine that tested the guard (`guard_entered`). What the strand
can read at that machine is what it could at the first of the wait, and the step
writes nothing.
-/

namespace Kernel
namespace DescribeProof.Arrivals

open ReadyArrivalsProof StrandLocal Others StateProof CallProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {s : StrandId} {st : Strand P}

/-- From the machine `x`, at which a strand waits at an atomic statement, to the
next row of its activation: the machine before that row tested the guard. -/
theorem guard_entered (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n ∧ R.run.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going0 : st.completed = false)
    (pend : st.pending = []) {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : st.mode = .atomic o hd seen next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) {before : List (Machine P)} {y : Machine P} {k : Frame P}
    (ex : Execution R.code R.env (y :: before)) (sub : (x :: later) <:+ (y :: before)) (ready : Ready y s k)
    (none_ : ∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ k, k.act = g.act → ¬ Ready n s k) :
    ∃ z rest stz seen', before = z :: rest ∧ (x :: later) <:+ (z :: rest) ∧ z.ended = none ∧ z.strand? s = some stz ∧
      stz.completed = false ∧ stz.pending = [] ∧ stz.mode = .atomic o hd seen' next ∧ stz.frames = g :: callers ∧
      stz.holding = st.holding ∧ stepBy R.code R.env z s = some y ∧ y.store = z.store ∧
      SameOn (Readable ActOrder.machine.home s st.holding) x.store z.store ∧
      ∃ st1, y.strand? s = some st1 ∧ st1.holding = [o] ∧ st1.mode = .run ∧ st1.pending = [] ∧
        st1.frames = { g with point := next } :: callers := by
  obtain ⟨live, w, hw, _, _, runs, _⟩ := ready
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with same _
    subst same
    obtain rfl := Option.some.inj (found0.symm.trans hw)
    cases mode.symm.trans runs
  cases before with
  | nil => exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons z rest =>
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    have far : later.length ≤ rest.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    obtain ⟨⟨stz, found, going, pend1, which⟩, same⟩ :=
      Began.begin_since good found0 going0 pend mode frames rest z earlier shorter live0
        fun n r sub' => none_ n r (sub'.trans (List.suffix_cons _ _))
    rcases which with ⟨holds, frames1, seen1, mode1⟩ | ⟨run, stack⟩
    rotate_left
    · exact absurd ⟨live0, stz, found, going, pend1, run, _, stack⟩
        (none_ z rest (List.suffix_refl _) far { g with point := next } rfl)
    by_cases mine : from_ = .strand s
    · subst mine
      have own : stepBy R.code R.env z s = some y := step
      obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
      obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
      have owned := (good z (newest_reached earlier)).1
      have alone := (reached_strands owned.1 owned.2.2.1).held_alone found mode1
      obtain ⟨X, strands, id_, pend', which⟩ := Hold.atomic_out live0 found going room pend1 mode1 frames1 alone raw
      have there : (commit N es).strand? s = some X := by
        show Strands.strandAt N.strands s = some X
        rw [strands]
        exact Strands.strandAt_setL_self found id_.symm
      have unchanged : N.store = z.store := StackOrder.atomic_store live0 found going room pend1 mode1 raw
      have kept : (commit N es).store = z.store := unchanged
      rcases which with ⟨_, _, _, waits, _⟩ | ⟨held, run, stack, _⟩
      · obtain rfl := Option.some.inj (hw.symm.trans there)
        cases waits.symm.trans runs
      · exact ⟨z, rest, stz, seen1, rfl, shorter, live0, found, going, pend1, mode1, frames1, holds, own, kept, same,
          X, there, held, run, pend'.trans pend1, stack⟩
    · have away : ¬ stz.atHost := fun ⟨_, _, _, _, _, at'⟩ => by cases mode1.symm.trans at'
      have supplied := not_supplied (R := R.run) found away step
      have there := (record_kept (good z (newest_reached earlier)).1 found mine supplied step live).trans found
      obtain rfl := Option.some.inj (hw.symm.trans there)
      cases mode1.symm.trans runs

end DescribeProof.Arrivals
end Kernel
