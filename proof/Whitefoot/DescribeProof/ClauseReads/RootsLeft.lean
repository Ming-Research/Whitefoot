import Whitefoot.DescribeProof.Since
import Whitefoot.OwnProofs.LeftNode

/-!
# From a row to the strand's next machine in the activation (part L8, #2028)

A row that ends no scope, makes no call and does not return leaves its node in
its own step, or its strand waits at the node and leaves it in a later step of
its own (`OwnProofs/LeftNode.lean`). The other strands' steps between leave the
strand's record alone. So at the first machine at which the strand runs in the
activation again its frame agrees with the state the node's events leave
(`left_since`, `left_first`).

After a row that returns there is no such machine: the strand has no frames
from then on, or the activation has ended, and an activation that ended is not
begun again (`Retired`).
-/

namespace Kernel
namespace DescribeProof.RootsLive

open ReadyArrivalsProof FrameStep

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {act : ActId}

/-- The strand runs in the activation, as `Reader.RunsIn` says of a source
machine. -/
def Acts (m : Machine P) (s : StrandId) (act : ActId) : Prop :=
  ∃ st g callers, m.strand? s = some st ∧ st.mode = .run ∧ st.frames = g :: callers ∧ g.act = act

/-- A step of the strand itself, with what the proofs of its steps ask. -/
theorem step_from (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (found : m.strand? s = some st)
    (step : stepBy R.code R.env m s = some m') : R.StepFrom m s st m' := by
  obtain ⟨owned, run⟩ := good m reach
  exact ⟨owned, run.agree, found, step, run.share, run, (good m' (Reaches.tail (s := .strand s) reach step)).1.2.2.2.2⟩

/-! ## A strand that waits at the node it executed -/

/-- From a machine at which the strand left a node or waits there, to a later
one before which it did not run in the activation. -/
theorem left_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} (first : R.LeftOrWaits x s f) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ¬ Acts n s f.act) → R.LeftOrWaits y s f := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨X, g, rest, found, stack, own, what⟩ :=
      ih y0 earlier shorter (running_of_stepAt step) fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    rcases what with ⟨run, _⟩ | ⟨waits, point⟩
    · exact absurd ⟨X, g, rest, found, run, stack, own⟩ (none_ y0 before (List.suffix_refl _) far)
    have reach := newest_reached earlier
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨X', g', rest', found', stack', own', what'⟩ :=
        LeftNode.wait_leaves (step_from good reach found step) waits stack live
      exact ⟨X', g', rest', found', stack', own'.trans own,
        what'.imp (fun h => ⟨h.1, h.2.same point own⟩) fun h => ⟨h.1, h.2.trans point⟩⟩
    · have same := record_kept (good y0 reach).1 found mine step live
      exact ⟨X, g, rest, same.trans found, stack, own, .inr ⟨waits, point⟩⟩

/-! ## An activation that has returned -/

/-- The strand has no frames, or the activation is one the execution numbered
and ended. -/
def Retired (m : Machine P) (s : StrandId) (act : ActId) : Prop :=
  (∃ X, m.strand? s = some X ∧ X.frames = []) ∨ (act ∉ m.store.acts ∧ Allocated m act)

theorem Retired.apart (reach : Reaches R.code R.env (Machine.start R.code) m) (h : Retired m s act) :
    ¬ Acts m s act := by
  rintro ⟨st, g, callers, found, _, frames, rfl⟩
  rcases h with ⟨X, found', none_⟩ | ⟨gone, _⟩
  · obtain rfl := Option.some.inj (found.symm.trans found')
    rw [none_] at frames
    cases frames
  · exact gone (frameActivationsExist C P R.code R.env m s st reach found g (by rw [frames]; exact List.mem_cons_self))

/-- What the counts have numbered they still have after a step. -/
theorem allocated_step (reach : Reaches R.code R.env (Machine.start R.code) m) {from_ : StepSource}
    (step : stepAt R.code R.env m from_ = some m') (h : Allocated m act) : Allocated m' act := by
  have rel := stepAt_rel (inv_reaches reach (inv_start R.code)) step
  exact ⟨Nat.lt_of_lt_of_le h.1 (rel.grow act.1).1, reservedGrow h.2 fun y => (rel.grow y).2⟩

theorem Retired.step (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    (reach : Reaches R.code R.env (Machine.start R.code) m) {from_ : StepSource}
    (step : stepAt R.code R.env m from_ = some m') (live : m'.ended = none) (h : Retired m s act) :
    Retired m' s act := by
  rcases h with ⟨X, found, none_⟩ | ⟨gone, numbered⟩
  · by_cases mine : from_ = .strand s
    · subst mine
      exact .inl (LeftNode.empty_stays (step_from good reach found step) none_)
    · exact .inl ⟨X, (record_kept (good m reach).1 found mine step live).trans found, none_⟩
  · have rel := stepAt_rel (inv_reaches reach (inv_start R.code)) step
    refine .inr ⟨fun mem => ?_, allocated_step reach step numbered⟩
    exact (rel.numbered act mem).elim gone fun fresh => fresh numbered

theorem Retired.since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} (first : Retired x s act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none → Retired y s act := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    exact (ih y0 earlier shorter (running_of_stepAt step)).step good (newest_reached earlier) step live

/-! ## The first machine after the row -/

/-- A machine an execution passes on its way to one that runs has not ended. -/
theorem runs_before {c : C} {env : Env} {y : Machine P} {before : List (Machine P)}
    (ex : Execution c env (m :: before)) (live : m.ended = none) {later : List (Machine P)}
    (sub : (y :: later) <:+ (m :: before)) : y.ended = none := by
  by_cases last : later.length + 1 < (m :: before).length
  · obtain ⟨n, _, from_, step⟩ := next_machine (m :: before) y later ex sub last
    exact running_of_stepAt step
  · have whole : y :: later = m :: before := by
      refine sub.eq_of_length ?_
      have := sub.length_le
      simp only [List.length_cons] at this last ⊢
      omega
    injection whole with same _
    rw [same]
    exact live

/-- At the first machine after a row at which its strand runs in the activation
again: a row that ends no scope and makes no call has left its node, and did not
return. `n1` is the machine after the row at `x`, and `y` the first. -/
theorem left_first (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x n1 y : Machine P} {earlier before : List (Machine P)} (ex : Execution R.code R.env (y :: before))
    (live : y.ended = none) (sub : (n1 :: x :: earlier) <:+ (y :: before)) (step : stepBy R.code R.env x s = some n1)
    (changed : ¬ n1.strand? s = x.strand? s) (ready : Ready x s f) (found : x.strand? s = some st) {store : Store}
    {evs : List RowEvent} {ctl : Control P} (res : R.result x st f = .ok store evs ctl)
    (plain : ∀ fn j b node, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
      node.transfers = false)
    (exits : ∀ gone rel n, ctl ≠ .scopeExit gone rel n) (calls : ∀ entry args dests n, ctl ≠ .call entry args dests n)
    (acts : Acts y s f.act)
    (first : ∀ n rest, (n :: rest) <:+ before → earlier.length < rest.length → ¬ Acts n s f.act) :
    R.LeftWith y f := by
  have reach := newest_reached (execution_suffix (y :: before) x earlier ex ((List.suffix_cons _ _).trans sub))
  have from_ := step_from good reach found step
  obtain ⟨_, st', found', _, pend, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans found')
  by_cases returns : ∃ results, ctl = .ret results
  · obtain ⟨results, rfl⟩ := returns
    refine absurd acts (Retired.apart (newest_reached ex) (Retired.since good ?_ before y ex sub live))
    refine (LeftNode.row_returns from_ pend mode frames res changed).imp_right fun gone => ⟨gone, ?_⟩
    refine allocated_step (from_ := .strand s) reach step ((inv_reaches reach (inv_start R.code)).acts _ ?_)
    exact frameActivationsExist C P R.code R.env x s st reach found f (by rw [frames]; exact List.mem_cons_self)
  · have started := LeftNode.row_leaves from_ pend mode frames res plain exits calls fun r eq => returns ⟨r, eq⟩
    obtain ⟨X, g, rest, found', stack, own, what⟩ := left_since good started before y ex sub live
      fun n rest sub' size => first n rest sub' (by simp only [List.length_cons] at size; omega)
    obtain ⟨Y, _, _, there, run, _, _⟩ := acts
    obtain rfl := Option.some.inj (there.symm.trans found')
    exact (what.resolve_right fun h => h.1 run).2

end Machines

end DescribeProof.RootsLive
end Kernel
