import Whitefoot.DescribeProof.Others.Home
import Whitefoot.DescribeProof.Entries
import Whitefoot.ConcurrencyProof.StepHistory
import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.OwnProofs.Strands
import Whitefoot.RowActsStatements

/-!
# From the row of an atomic statement to its guard (part L8, #2123)

A strand executes the row of an atomic statement and then waits, for as long as
its guard does not hold. `StepHistory.beganAt` gives the step that began the
statement; `waited` finds its machine in the list of an execution, and says that
the strand executes no row at a later machine of it. So the run described at
that machine is the one `Reader.RunAtRow` names, and it stands at the machine
that tests the guard (`waiting_run`): `OthersKeep.waits` says what the steps
between leave of the arrival, and the calls the activation had started then are
those it has started since, the row being no start.
-/

namespace Kernel

open ReadyArrivalsProof

namespace FormsProof

open DescribeProof

section Machines

variable {C P : Type} [Code C P] {c : C} {env : Env} {s : StrandId}

/-- A strand that waits at a statement after a step waited there before it, by
the same frames, or began the statement in the step. -/
theorem waits_before {m n : Machine P} {src : StepSource} {X : Strand P} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (look : n.strand? s = some X) (mode : X.mode = .atomic o h seen next) :
    (∃ x f callers store evs, Ready m s f ∧ m.strand? s = some x ∧
        StepUses.Ran c m x f callers store evs (.atomicBegin o h next) ∧ X.frames = f :: callers ∧ stepBy c env m s = some n) ∨
      ∃ x old, m.strand? s = some x ∧ x.mode = .atomic o h old next ∧ X.frames = x.frames := by
  by_cases same : s = src.concerns
  · cases src with
    | strand s' =>
      obtain rfl : s = s' := same
      obtain ⟨_, _, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
      obtain ⟨live, ⟨x, found, active⟩, _⟩ := stepStrand_next_shape raw
      obtain ⟨frames, began | ⟨old, was, _⟩⟩ := StepHistory.modeAfter step found look mode
      · obtain ⟨_, f, callers, store, evs, ran⟩ := began
        exact .inl ⟨x, f, callers, store, evs, ⟨live, x, found, active, ran.owes, ran.mode, callers, ran.frames⟩,
          found, ran, frames.trans ran.frames, step⟩
      · exact .inr ⟨x, old, found, was, frames⟩
    | host s' =>
      exfalso
      obtain rfl : s = s' := same
      obtain ⟨x, k, dest, writes, resume, _, _, found, _, _, _, rfl⟩ := Strands.stepAt_host step
      rw [show ∀ (u : Machine P) (es : List Effect), (commit u es).strand? s = u.strand? s from
        fun _ _ => rfl] at look
      have id : x.id = s := StepWalk.found_id found
      have eq := ChildEvents.strand?_setStrand (by exact id) look
      rw [eq] at mode
      cases mode
    | terminate =>
      refine .inr ⟨X, seen, ?_, mode, rfl⟩
      unfold Machine.strand? at look ⊢
      rw [← HeldLive.terminateStrands step]
      exact look
  · exact .inr ⟨X, seen, StepHistory.modeOther reach step same look mode, mode, rfl⟩

/-- A strand that waits at a statement in the newest machine of an execution
began it by its row at an earlier machine of it, with the frames it has still,
and executes no row at a machine after that one. -/
theorem waited {o : ObjId} {h : Atomic} {next : P} : ∀ (prior : List (Machine P)) (m : Machine P),
    Execution c env (m :: prior) → ∀ (X : Strand P) (seen : List (Held × Nat)), m.strand? s = some X →
      X.mode = .atomic o h seen next →
      ∃ made earlier x f callers store evs, (made :: earlier) <:+ prior ∧ Ready made s f ∧
        made.strand? s = some x ∧ StepUses.Ran c made x f callers store evs (.atomicBegin o h next) ∧
        X.frames = f :: callers ∧
        (∃ after, (after :: made :: earlier) <:+ (m :: prior) ∧ stepBy c env made s = some after) ∧
        ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g
  | [], m, ex, X, seen, look, mode => by
    have start : m = Machine.start c := ex
    have mem := List.mem_of_find?_eq_some look
    simp only [start, Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases mode
  | m0 :: before, m, ex, X, seen, look, mode => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have idle : ∀ g, ¬ Ready m s g := by
      rintro g ⟨_, st, found, _, _, run, _⟩
      obtain rfl := Option.some.inj (look.symm.trans found)
      rw [mode] at run
      cases run
    rcases waits_before (newest_reached earlier) step look mode with
      ⟨x, f, callers, store, evs, ready, found, ran, frames, took⟩ | ⟨x, old, found, was, frames⟩
    · refine ⟨m0, before, x, f, callers, store, evs, List.suffix_refl _, ready, found, ran, frames,
        ⟨m, List.suffix_refl _, took⟩, fun n later sub longer => ?_⟩
      rcases List.suffix_cons_iff.1 sub with eq | shorter
      · cases eq
        exact idle
      · have := shorter.length_le
        simp only [List.length_cons] at this
        omega
    · obtain ⟨made, rest, y, f, callers, store, evs, sub, ready, found', ran, frames', ⟨after, tail, took⟩, none_⟩ :=
        waited before m0 earlier x old found was
      refine ⟨made, rest, y, f, callers, store, evs, sub.trans (List.suffix_cons _ _), ready, found', ran,
        frames.trans frames', ⟨after, tail.trans (List.suffix_cons _ _), took⟩, fun n later sub' longer => ?_⟩
      rcases List.suffix_cons_iff.1 sub' with eq | shorter
      · cases eq
        exact idle
      · exact none_ n later shorter longer

end Machines

section Run

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- The calls the activation had started when it came to the row of an atomic
statement are those it has started while it waits there. -/
theorem started_waiting {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {x : Strand SourcePt}
    {callers : List (Frame SourcePt)} {store : Store} {evs : List RowEvent} {o : ObjId} {h : Atomic} {next : SourcePt}
    {inputs : SValuation → Prop} (sub : (made :: earlier) <:+ prior) (ready : Ready made s f)
    (found : made.strand? s = some x)
    (ran : StepUses.Ran (R.started src entryStart received) made x f callers store evs (.atomicBegin o h next))
    (idle : ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g)
    (started : R.StartedHold src (made :: earlier) s f inputs) : R.StartedHold src (m :: prior) s f inputs := by
  intro n later g args acts info row reach
  have within := start_before row
  have le : later.length ≤ earlier.length := Nat.not_lt.1 fun longer =>
    idle n later (within.trans (List.suffix_cons _ _)) longer g row.ready
  have shorter : (n :: later) <:+ (made :: earlier) :=
    List.suffix_of_suffix_length_le within sub (by simpa using le)
  rcases List.suffix_cons_iff.1 shorter with eq | tail
  · exfalso
    cases eq
    obtain ⟨strand, store', events, entry, dest, next', rel, at_, starts⟩ := row.row
    obtain rfl := ready_frame ready row.ready
    obtain rfl := Option.some.inj (found.symm.trans at_)
    cases ran.row.symm.trans starts
  · refine started n later g args acts info (start_within row (sub.trans (List.suffix_cons _ _)) ?_)
      (inReach_within reach (sub.trans (List.suffix_cons _ _)))
    have := tail.length_le
    simp only [List.length_cons] at this ⊢
    omega

/-- The run described at the machine that executed the row of an atomic
statement stands at the machine that tests its guard. The row began the wait for
the object `o`, and leads to the point `next`. -/
theorem waiting_run {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (others : OthersKeep R src env m prior)
    {st : Strand SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic} {seen : List (Held × Nat)}
    {next : SourcePt} (look : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic o header seen next) (frames : st.frames = f :: callers) :
    ∃ made earlier x store evs inputs, (made :: earlier) <:+ prior ∧ Ready made s f ∧ made.strand? s = some x ∧
      StepUses.Ran (R.started src entryStart received) made x f callers store evs (.atomicBegin o header next) ∧
      (∃ after, (after :: made :: earlier) <:+ (m :: prior) ∧
        stepBy (R.started src entryStart received) env made s = some after) ∧
      (∀ n later, (n :: later) <:+ prior → earlier.length < later.length → ∀ g, ¬ Ready n s g) ∧
      R.RunAtRow src prior s f inputs ∧
      R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src made earlier s f)
        (R.reading src m prior s f) ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      R.StartedHold src (m :: prior) s f inputs := by
  obtain ⟨made, earlier, x, f', callers', store, evs, sub, ready, found, ran, eq, after, idle⟩ :=
    waited prior m so.execution st seen look mode
  rw [frames] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  have source := SiteCode.has_of_ran h.contexts.sites
    (DescribeProof.Home.ready_home h free (newest_reached (soFar_before so sub).execution) ready |>.2) ran.row
  obtain ⟨inputs, walked, follows, _, started⟩ := (so.before _ sub).1 s f ready source
  obtain ⟨settles, valid, took, followed⟩ :=
    others.waits made earlier sub s f o header seen next st callers ready look owes mode frames idle inputs walked.traced
  obtain ⟨more, longer⟩ := sub.trans (List.suffix_cons m prior)
  refine ⟨made, earlier, x, store, evs, inputs, sub, ready, found, ran, after,
    (fun n later within => idle n later (within.trans (List.suffix_cons _ _))),
    ⟨made, earlier, sub, ready, fun n later within => idle n later (within.trans (List.suffix_cons _ _)), walked.traced⟩,
    ⟨_, ?_, .inr ⟨f, rfl, rfl, rfl, took, settles, valid⟩⟩, settles, followed follows,
    started_waiting sub ready found ran idle started⟩
  rw [← longer]
  exact walked_later walked more

end Run

end FormsProof

end Kernel
