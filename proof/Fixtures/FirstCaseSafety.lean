import Fixtures.BoundContextSchedules
import Fixtures.FirstCaseProgress
import Whitefoot.FirstCaseWalk

/-!
# Controls of the first case's safety and its ends

`FirstCaseNoStall` says that no execution of the first concurrent case stops
with every strand that has not completed waiting. Its control is the variant
of `FirstCaseProgress.lean` that joins the started context before the root
context's write: the kernel proves that an execution of it reaches such a
stop, so the statement excludes something a program can do. The walk of
the variant with the first case's tests is false, and true with a test at
the end that every machine passes, so it fails at the ends.

The guards on `lifeEndsBeforeEnd` show that the test of an end reads the
order of the shared object's end of life: it holds of the trace of the first
case's execution, and fails when that end of life is missing, when it comes
before an end of a handle of its object, and when it comes after the end of
the execution.
-/

namespace FirstCaseSafetyProbe

open Kernel FirstCaseProgressProbe

/-! ## The stop where all wait -/

/-- Whether a strand's next step waits for an atomic statement or for another
strand. -/
def waitsNotHost {P : Type} : StrandStep P → Bool
  | .stop (.waits .host) => false
  | .stop (.waits _) => true
  | _ => false

theorem waits_of_waitsNotHost {P : Type} {x : StrandStep P} (h : waitsNotHost x = true) :
    ∃ w, w ≠ Wait.host ∧ x = .stop (.waits w) := by
  cases x with
  | next _ _ => simp [waitsNotHost] at h
  | completed => simp [waitsNotHost] at h
  | absent => simp [waitsNotHost] at h
  | stop s =>
    cases s with
    | waits w =>
      cases w with
      | host => simp [waitsNotHost] at h
      | atomic o =>
        refine ⟨.atomic o, ?_, rfl⟩
        intro e
        cases e
      | join i =>
        refine ⟨.join i, ?_, rfl⟩
        intro e
        cases e
    | exhausted => simp [waitsNotHost] at h
    | ended => simp [waitsNotHost] at h
    | stuck _ => simp [waitsNotHost] at h

/-- `AllWait`, as a test the kernel can evaluate. -/
def allWaitCheck {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Bool :=
  (m.strands.all fun st => (stepBy c env m st.id).isNone) && m.ended.isNone &&
    (m.strands.any fun st => waitsNotHost (stepStrand c env m st.id)) &&
    (m.strands.all fun st => st.completed || waitsNotHost (stepStrand c env m st.id))

theorem allWait_of_check {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (h : allWaitCheck c env m = true) : AllWait c env m := by
  simp only [allWaitCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hfinal, hended⟩, hsome⟩, hall⟩ := h
  refine ⟨final_of_all_isNone hfinal, by simpa using hended, ?_, ?_⟩
  · obtain ⟨st, _, hw⟩ := List.any_eq_true.mp hsome
    obtain ⟨w, hne, he⟩ := waits_of_waitsNotHost hw
    exact ⟨st.id, w, hne, he⟩
  · intro st hst
    have h := List.all_eq_true.mp hall st hst
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (waits_of_waitsNotHost h)

/-- The machine the variant that joins before its write reaches when each
turn goes to the first strand that can step. -/
def earlyJoinStop : Machine SourcePt :=
  firstSteps earlyJoinCode firstCaseEnv.unordered 60 (Machine.start earlyJoinCode)

/-- At that machine no strand steps, the execution has not ended, and both
contexts wait: the root at the join, the started one at its atomic
statement. -/
theorem earlyJoinStop_check : allWaitCheck earlyJoinCode firstCaseEnv.unordered earlyJoinStop = true := by
  decide +kernel

/-- The variant reaches the stop where all wait, so `FirstCaseNoStall`
excludes what a program can do. -/
theorem earlyJoin_stalls :
    ∃ m, Reaches earlyJoinCode firstCaseEnv.unordered (Machine.start earlyJoinCode) m ∧
      AllWait earlyJoinCode firstCaseEnv.unordered m :=
  ⟨earlyJoinStop, reaches_firstSteps earlyJoinCode firstCaseEnv.unordered 60 _,
    allWait_of_check earlyJoinStop_check⟩

#standard_axioms_only FirstCaseSafetyProbe.waits_of_waitsNotHost
  FirstCaseSafetyProbe.allWait_of_check FirstCaseSafetyProbe.earlyJoinStop_check
  FirstCaseSafetyProbe.earlyJoin_stalls

-- The root context waits at the join and the started context at its atomic
-- statement there.
#guard match stepStrand earlyJoinCode firstCaseEnv.unordered earlyJoinStop [] with
  | .stop (.waits (.join s)) => s == [0]
  | _ => false
#guard match stepStrand earlyJoinCode firstCaseEnv.unordered earlyJoinStop [0] with
  | .stop (.waits (.atomic _)) => true
  | _ => false

-- The walk of the variant with the first case's tests is false; with a test
-- at the end that every machine passes it is true, so the ends fail it.
#guard !walk earlyJoinCode ({} : Env).unordered (checked earlyJoinCode) (fun _ _ => ()) endsSafely 40 ()
  (Machine.start earlyJoinCode)
#guard walk earlyJoinCode ({} : Env).unordered (checked earlyJoinCode) (fun _ _ => ())
  (fun _ _ => true) 40 () (Machine.start earlyJoinCode)

/-! ## The order of the end of life -/

/-- The trace of the first case's execution. -/
def runTrace : List Event :=
  match Kernel.run firstCaseCode firstCaseEnv 2000 with
  | .ended _ m => m.trace.toList
  | _ => []

/-- Whether an event is an end of life. -/
def isEndOfLife (e : Event) : Bool :=
  match e.kind with
  | .endOfLife _ _ => true
  | _ => false

/-- A trace with its events that pass `p` moved to its start. -/
def toFront (p : Event → Bool) (t : List Event) : List Event :=
  t.filter p ++ t.filter (!p ·)

-- The trace of the first case's execution passes the test.
#guard lifeEndsBeforeEnd runTrace
-- With the end of life left out, it fails.
#guard !lifeEndsBeforeEnd (runTrace.filter (!isEndOfLife ·))
-- With the end of life before every end of a handle, it fails.
#guard runTrace.any (fun e => match e.kind with | .handleEnd _ => true | _ => false)
#guard !lifeEndsBeforeEnd (toFront isEndOfLife runTrace)
-- With the end of the execution before the end of life, it fails.
#guard !lifeEndsBeforeEnd (toFront (fun e => e.kind == .ended) runTrace)

end FirstCaseSafetyProbe
