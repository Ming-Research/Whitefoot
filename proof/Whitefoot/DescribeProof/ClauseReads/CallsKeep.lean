import Whitefoot.CallReadStatements
import Whitefoot.DescribeProof.CallPath
import Whitefoot.DescribeProof.ClauseReads.PassedReferences
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.CallBegins
import Whitefoot.OwnProofs.HostLands

/-!
# A call leaves what its caller may read (part L8, #2135)

`callsKeepReads` proves `CallsKeepReads`. The machines from a call to the first
one at which the caller runs again are those of one call (`call_returns`): the
caller waits under the callee at each of them, and the last step is the
callee's return.

- An own-mode binding live after the calling node is live at the resume node
  too, since all edges into a node agree on that. So the caller's agreement at
  the return has its value.
- A reference valid after the calling node may be invalid at the resume node,
  so that agreement does not speak of it. `CallKeeps` follows it through the
  call instead: `call_begins` at the callee's entry, `Tracked.steps` to its end
  and `Tracked.returned` over its return.
-/

namespace Kernel
namespace DescribeProof.RootsLive

open CallWrites CallKeeps

section Returns

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' n1 y : Machine P} {s : StrandId}
  {st : Strand P} {w : Ongoing R.run} {k : Frame P} {cs : List (Frame P)}

/-- A strand's step between reached machines, with what the invariant's proofs
take of it. -/
theorem stepFrom_of (reach : R.run.Reached m) (next : R.run.Reached m') (step : stepBy R.code R.env m s = some m') :
    ∃ st, R.run.StepFrom m s st m' := by
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
  have run := allAgree_of_agreeing returnAgrees R.run m reach
  exact ⟨st, reach, run.agree, found, step, run.share, run, next.edge reach.2.2.1 step, step⟩

omit [DecidableEq Ty] in
/-- While a call is under way its strand has more frames than those that wait. -/
theorem call_deep (at' : w.At m) : ∀ x, m.strand? w.call.strand = some x → w.call.depth < x.frames.length := by
  intro x found
  obtain ⟨above, g, shape, _⟩ := at'.parts found
  rw [shape, ← at'.depth, List.length_append, List.length_cons]
  omega

/-- A step leaves the callee on its strand's stack, or is the callee's return. -/
theorem call_step (at' : w.At m) (h : R.run.StepFrom m s st m') (direct : Direct R.code R.env m) :
    (∀ x, m'.strand? w.call.strand = some x → w.call.depth < x.frames.length) ∨
      s = w.call.strand ∧ st.pending = [] ∧ st.mode = .run ∧ ∃ g store evs out, st.frames = g :: w.below ∧
        R.result m st g = .ok store evs (.ret out) := by
  have found := h.2.2.1
  by_cases same : w.call.strand = s
  case neg =>
    refine .inl fun x there => ?_
    obtain ⟨z, _, _, before, _⟩ := at'.stack
    obtain rfl := Option.some.inj ((other_record h same before).symm.trans there)
    exact call_deep at' _ before
  subst same
  have deep := call_deep at' st found
  obtain ⟨above, g, shape, _⟩ := at'.parts found
  obtain ⟨X, now, move⟩ := own_move h (direct.onRun R)
  have stays : st.frames.length ≤ X.frames.length →
      ∀ x, m'.strand? w.call.strand = some x → w.call.depth < x.frames.length := fun le x there => by
    obtain rfl := Option.some.inj (now.symm.trans there)
    exact Nat.lt_of_lt_of_le deep le
  cases move with
  | same frames _ => exact .inl (stays (by rw [frames]; exact Nat.le_refl _))
  | top was frames _ _ _ => exact .inl (stays (by rw [was, frames]; exact Nat.le_refl _))
  | push _ _ was _ frames _ _ _ _ => exact .inl (stays (by rw [was, frames]; exact Nat.le_succ _))
  | pop pending mode res was frames _ =>
    rw [was] at shape
    cases above with
    | nil =>
      obtain ⟨_, rest⟩ := List.cons.inj shape
      exact .inr ⟨rfl, pending, mode, _, _, _, _, by rw [was, rest], res⟩
    | cons z above =>
      refine .inl fun x there => ?_
      obtain rfl := Option.some.inj (now.symm.trans there)
      have rest : X.frames = above ++ g :: w.below := frames.trans (List.cons.inj shape).2
      rw [rest, List.length_append, List.length_cons, at'.depth]
      omega

/-- While a call is under way its caller does not run. -/
theorem caller_waits (reach : R.run.Reached m) (at' : w.At m) (below : w.below = k :: cs) :
    ¬ Acts m w.call.strand k.act := by
  rintro ⟨x, f, callers, found, _, stack, act⟩
  obtain ⟨above, g, shape, _⟩ := at'.parts found
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
  rw [stack] at shape order
  have inside : k ∈ callers := (front_order shape order).1 k (by rw [below]; exact List.mem_cons_self)
  have low := (List.pairwise_cons.mp order).1 k inside
  rw [act] at low
  exact Nat.lt_irrefl _ low.2

/-- From a machine at which the call is under way, a step of any source leaves it
under way or is the callee's return. -/
theorem call_goes (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n) (at' : w.At m)
    (reach : Reaches R.code R.env (Machine.start R.code) m) {src : StepSource}
    (step : stepAt R.code R.env m src = some m') (direct : Direct R.code R.env m) :
    (∀ x, m'.strand? w.call.strand = some x → w.call.depth < x.frames.length) ∨
      ∃ st g store evs out, R.run.StepFrom m w.call.strand st m' ∧ st.pending = [] ∧ st.mode = .run ∧
        st.frames = g :: w.below ∧ R.result m st g = .ok store evs (.ret out) := by
  cases src with
  | strand s =>
    obtain ⟨st, h⟩ := stepFrom_of (good m reach) (good m' (reach.tail step)) step
    rcases call_step at' h direct with deep | ⟨rfl, pending, mode, g, store, evs, out, frames, res⟩
    · exact .inl deep
    · exact .inr ⟨st, g, store, evs, out, h, pending, mode, frames, res⟩
  | host s => exact .inl (call_deep (at'.production (good m reach) step).1)
  | terminate =>
    refine .inl fun x there => call_deep at' x ?_
    obtain ⟨_, _, _, strands, _⟩ := stepAt_terminate step
    rw [← there]
    exact congrArg (Strands.strandAt · w.call.strand) strands.symm

/-- Up to the first machine at which the caller runs again, the call its strand
made is under way. -/
theorem call_lasts (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n) (at' : w.At n1)
    (below : w.below = k :: cs) (start : Reaches R.code R.env (Machine.start R.code) n1) {pre : List (Machine P)} :
    ∀ (later : List (Machine P)) (n : Machine P), Execution R.code R.env (n :: later) → (n1 :: pre) <:+ (n :: later) →
      (∀ i rest, (i :: rest) <:+ later → Direct R.code R.env i) →
      (∀ i rest, (i :: rest) <:+ (n :: later) → pre.length < rest.length → ¬ Acts i w.call.strand k.act) →
      DirectPath R.code R.env w.call.strand w.call.depth n1 n := by
  intro later
  induction later with
  | nil =>
    intro n _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons m0 before ih =>
    intro n ex sub direct idle
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    have straight := direct m0 before (List.suffix_refl _)
    have path := ih m0 older shorter (fun i rest sub' => direct i rest (sub'.trans (List.suffix_cons _ _))) fun i rest sub' => idle i rest (sub'.trans (List.suffix_cons _ _))
    have reach := newest_reached older
    have now := (at'.steps (Realized.run_at.mpr start) (path.onRun R) (good m0 reach) fun empty => by rw [below] at empty; cases empty).1
    rcases call_goes good now reach step straight with deep | ⟨st, g, store, evs, out, h, pending, mode, frames, res⟩
    · exact above_snoc path step straight deep
    · rw [below] at frames
      exact absurd ⟨_, k, cs, (ReturnStep.returned h pending mode frames res).1.1, mode, rfl, rfl⟩
        (idle n _ (List.suffix_refl _) shorter.length_le)

/-- **The machines of a call.** The first machine after a call at which the
caller runs again is the one its callee's return leaves. -/
theorem call_returns (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n) (at' : w.At n1)
    (below : w.below = k :: cs) {pre before : List (Machine P)} (ex : Execution R.code R.env (y :: before))
    (direct : ∀ i rest, (i :: rest) <:+ before → Direct R.code R.env i)
    (sub : (n1 :: pre) <:+ (y :: before)) (acts : Acts y w.call.strand k.act)
    (idle : ∀ i rest, (i :: rest) <:+ before → pre.length < rest.length → ¬ Acts i w.call.strand k.act) :
    ∃ m st g store evs out, R.run.Reached m ∧ DirectPath R.code R.env w.call.strand w.call.depth n1 m ∧
      R.run.StepFrom m w.call.strand st y ∧ st.pending = [] ∧ st.mode = .run ∧ st.frames = g :: k :: cs ∧
      R.result m st g = .ok store evs (.ret out) := by
  have start := newest_reached (execution_suffix _ n1 pre ex sub)
  have last := good y (newest_reached ex)
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact absurd acts (caller_waits last at' below)
  cases before with
  | nil => exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons m later =>
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    have reach := newest_reached older
    have straight := direct m later (List.suffix_refl _)
    have path := call_lasts good at' below start later m older shorter
      (fun i rest sub' => direct i rest (sub'.trans (List.suffix_cons _ _))) idle
    have goes : w.below = [] → m.ended = none := fun empty => by rw [below] at empty; cases empty
    have now := (at'.steps (Realized.run_at.mpr start) (path.onRun R) (good m reach) goes).1
    rcases call_goes good now reach step straight with deep | ⟨st, g, store, evs, out, h, pending, mode, frames, res⟩
    · have still := (at'.steps (Realized.run_at.mpr start) ((above_snoc path step straight deep).onRun R) last fun empty => by
        rw [below] at empty; cases empty).1
      exact absurd acts (caller_waits last still below)
    · rw [below] at frames
      exact ⟨m, st, g, store, evs, out, good m reach, path, h, pending, mode, frames, res⟩

/-- What a frame that runs again holds of an own-mode binding live where it
resumes. -/
theorem live_there (reach : R.run.Reached y) (going : y.ended = none) {X : Strand P} (found : y.strand? s = some X)
    (pending : X.pending = []) (mode : X.mode = .run) (frames : X.frames = k :: cs) {fn r : Nat} {b : Body Ty}
    {u : AState Ty} (point : R.nodeOf k.point = some (fn, r)) (body : R.prog[fn]? = some b)
    (state : R.stateAt fn r = some u) {z : String} (own : b.isOwn z = true) (live : z ∈ u.live) :
    ∃ v, y.store.root? (.binding k.act z) = some (.owned v) := by
  have all := (allAgree_of_agreeing returnAgrees R.run y reach).agree.2 going s X found
  rw [Strand.awaited_run mode, pending, frames] at all
  obtain ⟨⟨fn', r', b', u', point', body', state', agree⟩, _⟩ := all
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  obtain rfl := Option.some.inj (state.symm.trans state')
  unfold Body.isOwn at own
  cases declared : b.decl? z with
  | none =>
    rw [declared] at own
    cases own
  | some d =>
    obtain ⟨t, mode'⟩ := d
    rw [declared] at own
    cases mode' with
    | own => exact FirstEvent.owned_fit (HostLands.live_fits agree live declared)
    | ref => cases own

end Returns

/-- **What a relation after a call may read still stands when the callee has
returned.** -/
theorem callsKeepReads : CallsKeepReads := by
  intro covered R w permits src env start received h free x n1 y earlier before s st f store evs entry args dests resume so going
    sub step ready running res acts idle i j b o z point body out usable
  let Q := w.realized src env start received
  have good : ∀ n, Reaches Q.code Q.env (Machine.start Q.code) n → Q.run.Reached n := fun n reach =>
    (Others.owned_reached h free reach).1
  have ex' : Execution Q.code Q.env (y :: before) := so.execution
  have direct := ClauseReads.direct_before h covered free so
  have reach₁ := good n1 (newest_reached (execution_suffix _ n1 _ ex' sub))
  have reach := good x (newest_reached (execution_suffix _ x earlier ex' ((List.suffix_cons _ _).trans sub)))
  obtain ⟨_, st₀, found₀, _, pending, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (running.symm.trans found₀)
  obtain ⟨st₁, made⟩ := stepFrom_of (R := Q) reach reach₁ step
  obtain rfl := Option.some.inj (running.symm.trans made.2.2.1)
  have quiet : ∀ i rest, (i :: rest) <:+ before → (x :: earlier).length < rest.length → ¬ Acts i s f.act :=
    fun i rest sub' lt => idle i rest sub' (Nat.lt_of_succ_lt lt)
  have ends := good y (newest_reached ex')
  rcases usable with ⟨own, live⟩ | ⟨ref, g, mem, rfl, valid⟩
  · -- An own-mode binding.
    refine .inl ⟨own, ?_⟩
    obtain ⟨fn, j', b', node, _, r, u, fa, e, ws, point', body', atNode, _, again, _, state, _, last, called, _, _,
      out', carried, _⟩ := made.callResume rowEventsAgreeShared pending mode frames res
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain rfl := Option.some.inj (out.symm.trans out')
    obtain ⟨_, _, _, at'⟩ := calling_at (SharesKept.running_of made pending mode frames) point res body atNode last
      called step reach₁ frames
    obtain ⟨m, st', g, store', evs', out₁, _, _, back, pending', mode', frames', res'⟩ :=
      call_returns good at' rfl ex' direct sub acts quiet
    exact live_there ends going (ReturnStep.returned back pending' mode' frames' res').1.1 pending' mode' rfl again
      body state own ((carried.live z).mp live)
  · -- A reference.
    obtain ⟨_, _, _, _, _, _, point', body', out', _, _, agree, _⟩ := callSpares made pending mode frames res
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain rfl := Option.some.inj (out.symm.trans out')
    obtain ⟨v, _, root, _⟩ := holder_of_frameAgrees agree mem valid
    obtain ⟨c, S, ts, strand, depth, below, fixed, tracked⟩ :=
      call_begins made reach₁ pending mode frames res point body out mem valid root
    subst strand
    obtain ⟨m, st', g', store', evs', out₁, reached, path, back, pending', mode', frames', res'⟩ :=
      call_returns good tracked.during below ex' direct sub acts quiet
    have still := tracked.steps fixed reach₁.2.2.1 (path.onRun Q) reached fun empty => by rw [below] at empty; cases empty
    obtain ⟨held, valid'⟩ := still.returned fixed back pending' mode' frames' below res'
    exact .inr ⟨ref, v, ts, held, fixed.targets, valid'⟩

end DescribeProof.RootsLive
end Kernel
