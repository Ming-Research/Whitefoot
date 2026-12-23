import Fixtures.BoundContextSchedules

/-!
# Weak fairness and starvation freedom on the contention case

The contention script of `BoundContextSchedules.lean` whose rounds are
atomic statements alone (`contention false`): the root starts `[0]`, which
begins one atomic statement with no guard on the shared object, and then
takes the object in a statement with no guard, round after round, for ever.
Two unbounded executions of it start from the same machine, under every
order open (`Env.unordered`):

* `starved`, whose schedule gives `[0]` only the turn at which it begins its
  statement. In every round `[0]`'s statement can take effect until the root
  takes the object and cannot from then until the root's statement ends, so
  the execution is `Fair`; no context computes for ever and every block ends,
  so WAIT-2's premises hold at one driver (`BoundedComputing`, `BlocksEnd`);
  and `[0]`'s statement never takes effect, so the execution is not
  `StarvationFree`
  (`contention_fair_not_starvationFree`).
* `served`, whose schedule gives `[0]` its turns from its statement's
  beginning to its completion and the root every other turn. It is `Fair`,
  meets the same premises, and is `StarvationFree`
  (`contention_served_fair_starvationFree`).

So on one program `Fair` admits both schedules, and `StarvationFree` excludes
the starving one and admits the other.

From turn 7 of `starved` and turn 12 of `served` on, each round of the root
is three steps, and the machine at a round's start is the one at the
previous round's start but for three counters that grow and that no step
reads under `Env.unordered`: the count of shared effects, the root's count
of steps and the object's count of ended handles (`bump`). Each of the three
steps, and each fact the theorems read of a round's machines, is checked
once for every value of those counters by Lean's kernel (`kernel_rfl`), and
induction on the rounds carries them to every turn (`round_machines`,
`of_rounds`).

Neither execution ends. A further section shows on a script whose root returns
at once that `ReachesWaits` counts an execution's end as reached
(`returned_reachesWaits`), the root's strand being left neither completed nor
at a wait.

The last two sections show what WAIT-2's premise counts. A context that
computes for ever without waiting leaves the premise true at one driver and
false at none, and no execution with such a context meets the stronger
`ReachesWaits` (`computing_bounded_by_one_driver`). A context at the join of
an overlapped member counts as computing, and one at the join of a context
does not (`member_join_computes`, `context_join_waits`).
-/

namespace Probe.Starvation

open Kernel Probe Probe.Determinism Probe.BoundContext

open Lean Elab Command Term Meta in
/-- `kernel_rfl name : ∀ xs, lhs = rhs` adds the theorem `name`, proved by
`fun xs => Eq.refl lhs`, which only Lean's kernel checks: the kernel accepts
it exactly when `lhs` and `rhs` reduce to the same term for every `xs`. It
does for an equality whose sides hold variables what `decide +kernel` does
for a closed statement, which no decision procedure evaluates once it holds
variables. -/
elab "kernel_rfl " id:ident " : " ty:term : command => do
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let type ← elabType ty
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar then throwError "kernel_rfl: the statement has holes"
    let value ← forallTelescope type fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "kernel_rfl: not an equality"
      let u ← instantiateLevelMVars (← getLevel α)
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
    addDecl (.thmDecl { name, levelParams := [], type, value })

/-! ## The executions -/

/-- The machine after strand `s` takes the step the inputs allow, or the
same machine where they allow it none. -/
def stepOrStay (c : Script) (env : Env) (s : StrandId) (m : Machine Pt) : Machine Pt :=
  (stepBy c env m s).getD m

/-- The unbounded execution from `m` under the schedule `sched`, as `Fair`
reads one: at each turn the scheduled source, a strand or one of the host's
steps, steps where it can. -/
def execution (c : Script) (env : Env) (sched : Nat → StepSource) (m : Machine Pt) : Nat → Machine Pt
  | 0 => m
  | n + 1 => (stepAt c env (execution c env sched m n) (sched n)).getD (execution c env sched m n)

theorem execution_succ (c : Script) (env : Env) (sched : Nat → StepSource) (m : Machine Pt) (n : Nat) :
    execution c env sched m (n + 1) =
      (stepAt c env (execution c env sched m n) (sched n)).getD (execution c env sched m n) := rfl

/-- The contention script whose root's rounds are atomic statements alone. -/
def code : Script := contention false

/-- Every order open, no exhaustion. -/
def env : Env := ({} : Env).unordered

/-- The start, keeping no trace: no step reads it. -/
def start : Machine Pt := Machine.start code (record := false)

/-- `[0]` begins its statement at turn 3; every other turn is the root's.
No turn is the host's: the script makes no waiting host call and `env`
names no termination, so neither of the host's steps is ever defined
(`host_none`, `terminate_none`). -/
def starvingTurns (n : Nat) : StepSource := if n = 3 then .strand [0] else .strand []

/-- `[0]` takes turns 3 to 8, in which it begins its statement, takes effect,
ends the statement's block, releases its handle and returns; every other
turn is the root's. -/
def servingTurns (n : Nat) : StepSource := if 3 ≤ n ∧ n ≤ 8 then .strand [0] else .strand []

/-- The starving execution. -/
def starved : Nat → Machine Pt := execution code env starvingTurns start

/-- The served execution. -/
def served : Nat → Machine Pt := execution code env servingTurns start

theorem starvingTurns_ne {k : Nat} (h : k ≠ 3) : starvingTurns k = .strand [] := ite_eq_right h

theorem servingTurns_late {k : Nat} (h : 9 ≤ k) : servingTurns k = .strand [] := ite_eq_right (by omega)

theorem starved_succ (n : Nat) (h : 7 ≤ n) : starved (n + 1) = stepOrStay code env [] (starved n) := by
  have e := execution_succ code env starvingTurns start n
  rw [starvingTurns_ne (k := n) (by omega)] at e
  exact e

theorem served_succ (n : Nat) (h : 12 ≤ n) : served (n + 1) = stepOrStay code env [] (served n) := by
  have e := execution_succ code env servingTurns start n
  rw [servingTurns_late (k := n) (by omega)] at e
  exact e

/-! ## Rounds -/

/-- The machine with `a` more shared effects, `b` more steps of the root and
`c` more ended handles of each object. -/
def bump (a b c : Nat) (m : Machine Pt) : Machine Pt :=
  { m with
    shared := a + m.shared,
    strands := m.strands.map fun st => if st.id == [] then { st with steps := b + st.steps } else st,
    objects := m.objects.map fun x => (x.1, { x.2 with ended := c + x.2.ended }) }

/-- The root's count of steps. -/
def rootSteps (m : Machine Pt) : Nat := ((m.strand? []).map (·.steps)).getD 0

/-- The object's count of ended handles. -/
def endedOf (m : Machine Pt) : Nat := ((m.obj? theObject).map (·.ended)).getD 0

/-- The three machines of a round of `starved`, from the second round's
start on: the root about to begin its statement, at its statement, and
holding the object. -/
def R0 : Machine Pt := starved 7
def R1 : Machine Pt := starved 8
def R2 : Machine Pt := starved 9

/-- The three machines of a round of `served`, from the first round after
`[0]` completed on. -/
def S0 : Machine Pt := served 12
def S1 : Machine Pt := served 13
def S2 : Machine Pt := served 14

/-- What a round adds to each counter `bump` moves. -/
def dShared : Nat := (starved 10).shared - R0.shared
def dSteps : Nat := rootSteps (starved 10) - rootSteps R0
def dEnded : Nat := endedOf (starved 10) - endedOf R0

/-- Whether a strand is the root or `[0]`. -/
def knownId (st : Strand Pt) : Bool := decide (st.id = [] ∨ st.id = [0])

/-- Whether a strand is at no atomic statement. -/
def atNoStatement (st : Strand Pt) : Bool :=
  match st.mode with
  | .atomic .. => false
  | _ => true

/-- Whether a strand holds no object. -/
def holdsNothing (st : Strand Pt) : Bool := st.holding.isEmpty

/-- Whether a strand waits on no host outcome. -/
def notOnHost (st : Strand Pt) : Bool :=
  match st.mode with
  | .host .. => false
  | _ => true

-- The round's shape, natively: `starved` starts a round at turns 7 and 10,
-- alike but for the counters; in `served`, `[0]` has not completed after
-- turn 8 and has after turn 9, and turns 12 and 15 are alike but for the
-- counters.
#guard roundStart R0 && roundStart (starved 10)
#guard same (starved 10) (bump dShared dSteps dEnded R0)
#guard ((served 8).strand? [0]).map (·.completed) == some false
#guard ((served 9).strand? [0]).map (·.completed) == some true
#guard same (served 15) (bump dShared dSteps dEnded S0)

/-! ## Each round's steps and machines, for every value of the counters -/

-- The rounds of `starved`.
kernel_rfl starvedStart : bump 0 0 0 R0 = starved 7

kernel_rfl starvedStep0 : ∀ a b c : Nat, stepBy code env (bump a b c R0) [] = some (bump a b c R1)

kernel_rfl starvedStep1 : ∀ a b c : Nat, stepBy code env (bump a b c R1) [] = some (bump a b c R2)

kernel_rfl starvedStep2 : ∀ a b c : Nat,
  stepBy code env (bump a b c R2) [] = some (bump (a + dShared) (b + dSteps) (c + dEnded) R0)

-- `[0]` is at its statement at every machine of a round of `starved`.
kernel_rfl starvedAt0 : ∀ a b c : Nat,
  ((bump a b c R0).strand? [0]).map (·.mode) = some (Mode.atomic theObject (unguarded theObject) [] (1, 1))

kernel_rfl starvedAt1 : ∀ a b c : Nat,
  ((bump a b c R1).strand? [0]).map (·.mode) = some (Mode.atomic theObject (unguarded theObject) [] (1, 1))

kernel_rfl starvedAt2 : ∀ a b c : Nat,
  ((bump a b c R2).strand? [0]).map (·.mode) = some (Mode.atomic theObject (unguarded theObject) [] (1, 1))

-- At the second machine of a round of `starved` both strands are at a
-- statement, and neither holds an object.
kernel_rfl starvedWait1 : ∀ a b c : Nat,
  (bump a b c R1).strands.all (bump a b c R1).doneOrWaiting = true

kernel_rfl starvedFree1 : ∀ a b c : Nat, (bump a b c R1).strands.all holdsNothing = true

-- At the third, the root holds the object, so `[0]` cannot step, and no
-- other strand exists.
kernel_rfl starvedIdle2 : ∀ a b c : Nat, stepBy code env (bump a b c R2) [0] = none

kernel_rfl starvedIds2 : ∀ a b c : Nat, (bump a b c R2).strands.all knownId = true

-- No strand waits on a host outcome at the first machine of a round of
-- `starved`.
kernel_rfl starvedNoHost0 : ∀ a b c : Nat, (bump a b c R0).strands.all notOnHost = true

-- The rounds of `served`.
kernel_rfl servedStart : bump 0 0 0 S0 = served 12

kernel_rfl servedStep0 : ∀ a b c : Nat, stepBy code env (bump a b c S0) [] = some (bump a b c S1)

kernel_rfl servedStep1 : ∀ a b c : Nat, stepBy code env (bump a b c S1) [] = some (bump a b c S2)

kernel_rfl servedStep2 : ∀ a b c : Nat,
  stepBy code env (bump a b c S2) [] = some (bump (a + dShared) (b + dSteps) (c + dEnded) S0)

-- At the first machine of a round of `served`, `[0]` has completed and
-- takes no step, and no other strand exists.
kernel_rfl servedIdle0 : ∀ a b c : Nat, stepBy code env (bump a b c S0) [0] = none

kernel_rfl servedIds0 : ∀ a b c : Nat, (bump a b c S0).strands.all knownId = true

-- Nor at the first machine of a round of `served`.
kernel_rfl servedNoHost0 : ∀ a b c : Nat, (bump a b c S0).strands.all notOnHost = true

-- At the second, the root is at its statement and `[0]` has completed, and
-- neither holds an object.
kernel_rfl servedWait1 : ∀ a b c : Nat,
  (bump a b c S1).strands.all (bump a b c S1).doneOrWaiting = true

kernel_rfl servedFree1 : ∀ a b c : Nat, (bump a b c S1).strands.all holdsNothing = true

-- At the third, no strand is at a statement.
kernel_rfl servedNone2 : ∀ a b c : Nat, (bump a b c S2).strands.all atNoStatement = true

-- A statement with no guard: its guard is true at every machine.
kernel_rfl guardTrue : ∀ m : Machine Pt, guardNow m theObject (unguarded theObject) = true

/-! ## From the rounds to every turn -/

/-- Three steps of the root that repeat but for the counters give the
machine at every turn of a round from turn `N` on. -/
theorem round_machines {ms : Nat → Machine Pt} {N : Nat} {X0 X1 X2 : Machine Pt}
    (hsucc : ∀ n, N ≤ n → ms (n + 1) = stepOrStay code env [] (ms n))
    (hz : bump 0 0 0 X0 = ms N)
    (s0 : ∀ a b c, stepBy code env (bump a b c X0) [] = some (bump a b c X1))
    (s1 : ∀ a b c, stepBy code env (bump a b c X1) [] = some (bump a b c X2))
    (s2 : ∀ a b c, stepBy code env (bump a b c X2) [] =
      some (bump (a + dShared) (b + dSteps) (c + dEnded) X0))
    (r : Nat) :
    ms (N + 3 * r) = bump (r * dShared) (r * dSteps) (r * dEnded) X0 ∧
      ms (N + 3 * r + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) X1 ∧
      ms (N + 3 * r + 1 + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) X2 := by
  have h0 : ∀ q, ms (N + 3 * q) = bump (q * dShared) (q * dSteps) (q * dEnded) X0 := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
      exact hz.symm
    | succ q ih =>
      rw [show N + 3 * (q + 1) = N + 3 * q + 1 + 1 + 1 by omega,
        hsucc (N + 3 * q + 1 + 1) (by omega), hsucc (N + 3 * q + 1) (by omega),
        hsucc (N + 3 * q) (by omega), ih]
      simp only [stepOrStay, s0, s1, s2, Option.getD_some, Nat.add_mul, Nat.one_mul]
  have h1 : ms (N + 3 * r + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) X1 := by
    rw [hsucc (N + 3 * r) (by omega), h0 r]
    simp only [stepOrStay, s0, Option.getD_some]
  refine ⟨h0 r, h1, ?_⟩
  rw [hsucc (N + 3 * r + 1) (by omega), h1]
  simp only [stepOrStay, s1, Option.getD_some]

/-- What holds at every machine of a round, for every value of the counters,
holds at every turn from `N` on. -/
theorem of_rounds {ms : Nat → Machine Pt} {N : Nat} {X0 X1 X2 : Machine Pt}
    (hr : ∀ r, ms (N + 3 * r) = bump (r * dShared) (r * dSteps) (r * dEnded) X0 ∧
      ms (N + 3 * r + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) X1 ∧
      ms (N + 3 * r + 1 + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) X2)
    (p : Machine Pt → Prop) (h0 : ∀ a b c, p (bump a b c X0)) (h1 : ∀ a b c, p (bump a b c X1))
    (h2 : ∀ a b c, p (bump a b c X2)) (k : Nat) (hk : N ≤ k) : p (ms k) := by
  have e : k = N + 3 * ((k - N) / 3) ∨ k = N + 3 * ((k - N) / 3) + 1 ∨
      k = N + 3 * ((k - N) / 3) + 1 + 1 := by omega
  obtain ⟨e0, e1, e2⟩ := hr ((k - N) / 3)
  rcases e with e | e | e
  · rw [e, e0]; exact h0 _ _ _
  · rw [e, e1]; exact h1 _ _ _
  · rw [e, e2]; exact h2 _ _ _

/-! ## Facts of one machine -/

/-- A fact of every strand holds of the strand `strand?` finds. -/
theorem holds_of_strand {m : Machine Pt} {p : Strand Pt → Bool} {s : StrandId} {st : Strand Pt}
    (hall : m.strands.all p = true) (hs : m.strand? s = some st) : p st = true := by
  have hf : m.strands.find? (·.id == s) = some st := hs
  exact List.all_eq_true.mp hall st (List.mem_of_find?_eq_some hf)

/-- Where `[0]` takes no step and no strand but the root and `[0]` exists, no
strand but the root steps. -/
theorem none_of_ids {X : Machine Pt}
    (h0 : ∀ a b c, stepBy code env (bump a b c X) [0] = none)
    (hids : ∀ a b c, (bump a b c X).strands.all knownId = true)
    {s : StrandId} (hs : s ≠ []) (a b c : Nat) : stepBy code env (bump a b c X) s = none := by
  by_cases e : s = [0]
  · rw [e]; exact h0 a b c
  · apply stepBy_none_of_absent
    cases h : (bump a b c X).strand? s with
    | none => rfl
    | some st =>
      exfalso
      have hf : (bump a b c X).strands.find? (·.id == s) = some st := h
      have hid : st.id = s := by simpa using List.find?_some hf
      have hk : knownId st = true := holds_of_strand (hids a b c) h
      rcases of_decide_eq_true hk with h1 | h1
      · exact hs (hid.symm.trans h1)
      · exact e (hid.symm.trans h1)

theorem atStatement_of_mode {m : Machine Pt} {s : StrandId} {o : ObjId} {h : Atomic} {next : Pt}
    (hm : (m.strand? s).map (·.mode) = some (Mode.atomic o h [] next)) : AtStatement m s o h next := by
  cases hs : m.strand? s with
  | none => rw [hs] at hm; simp at hm
  | some st => rw [hs] at hm; exact ⟨st, [], hs, Option.some.inj hm⟩

theorem not_atStatement {m : Machine Pt} {s : StrandId} {o : ObjId} {h : Atomic} {next : Pt}
    (hall : m.strands.all atNoStatement = true) : ¬ AtStatement m s o h next := by
  rintro ⟨st, _, hs, hmode⟩
  have hn : atNoStatement st = true := holds_of_strand hall hs
  simp [atNoStatement, hmode] at hn

/-- A machine at which a strand steps has not ended. -/
theorem ended_none_of_stepBy {m m' : Machine Pt} {s : StrandId} (h : stepBy code env m s = some m') :
    m.ended = none := by
  cases he : m.ended with
  | none => rfl
  | some x =>
    have hn : stepBy code env m s = none := by
      unfold stepBy stepStrand
      simp [he]
    rw [hn] at h
    cases h

/-- No machine meets exhaustion under `env`. -/
theorem exhausted_env (m : Machine Pt) : m.exhausted env = false := by
  simp [Machine.exhausted, env, Env.unordered, Exhaust.never]

/-- Where no strand waits on a host outcome, the host produces none [HOST-2]. -/
theorem host_none {m : Machine Pt} (hall : m.strands.all notOnHost = true) (s : StrandId) :
    stepAt code env m (.host s) = none := by
  have hp : produceStep env m s = none := by
    unfold produceStep
    split
    · rfl
    · rename_i st h
      have hn : notOnHost st = true := holds_of_strand hall h
      split
      · exfalso
        simp_all [notOnHost]
      · rfl
  simp only [stepAt, hp, ite_self]

theorem host_none_of {X : Machine Pt} (hall : ∀ a b c, (bump a b c X).strands.all notOnHost = true)
    (s : StrandId) (a b c : Nat) : stepAt code env (bump a b c X) (.host s) = none :=
  host_none (hall a b c) s

/-- `env` names no termination, so the host terminates no execution. -/
theorem terminate_none (m : Machine Pt) : stepAt code env m .terminate = none := by
  have h : terminateStep env m = none := rfl
  simp only [stepAt, h, ite_self]

/-! ## The starving execution -/

theorem starvedRounds (r : Nat) :
    starved (7 + 3 * r) = bump (r * dShared) (r * dSteps) (r * dEnded) R0 ∧
      starved (7 + 3 * r + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) R1 ∧
      starved (7 + 3 * r + 1 + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) R2 :=
  round_machines starved_succ starvedStart starvedStep0 starvedStep1 starvedStep2 r

/-- The root can step at every turn, and is given its turn at every turn of
the root's rounds; `[0]` and any other strand cannot step at the third
machine of each round. -/
theorem starved_fair : Fair code env starved starvingTurns := by
  refine ⟨fun n => execution_succ code env starvingTurns start n, fun n src _ => ?_⟩
  cases src with
  | strand s =>
    by_cases e : s = []
    · subst e
      refine ⟨7 + 3 * n, by omega, Or.inl ⟨starvingTurns_ne (k := 7 + 3 * n) (by omega), ?_⟩⟩
      simp only [(starvedRounds n).1, stepAt, starvedStep0, Option.isSome_some]
    · refine ⟨7 + 3 * n + 1 + 1, by omega, Or.inr ?_⟩
      simp only [(starvedRounds n).2.2, stepAt, none_of_ids starvedIdle2 starvedIds2 e, Option.isNone_none]
  | host s =>
    refine ⟨7 + 3 * n, by omega, Or.inr ?_⟩
    simp only [(starvedRounds n).1, host_none_of starvedNoHost0, Option.isNone_none]
  | terminate =>
    exact ⟨n, Nat.le_refl n, Or.inr (by simp only [terminate_none, Option.isNone_none])⟩

/-- At the second machine of each round both strands are at a statement. -/
theorem starved_reachesWaits : ReachesWaits env starved := by
  intro n s _ _ _
  refine ⟨7 + 3 * n + 1, by omega, Or.inr (Or.inr fun st' hst' => ?_)⟩
  rw [(starvedRounds n).2.1] at hst' ⊢
  exact holds_of_strand (starvedWait1 _ _ _) hst'

/-- Nor does either hold an object there. -/
theorem starved_blocksEnd : BlocksEnd env starved := by
  intro n s _ _ _
  refine ⟨7 + 3 * n + 1, by omega, Or.inr (Or.inr fun st' hst' => ?_)⟩
  rw [(starvedRounds n).2.1] at hst'
  exact List.isEmpty_iff.mp (holds_of_strand (starvedFree1 _ _ _) hst')

theorem starvedAt : ∀ k, 7 ≤ k → AtStatement (starved k) [0] theObject (unguarded theObject) (1, 1) :=
  of_rounds starvedRounds (fun m => AtStatement m [0] theObject (unguarded theObject) (1, 1))
    (fun a b c => atStatement_of_mode (starvedAt0 a b c))
    (fun a b c => atStatement_of_mode (starvedAt1 a b c))
    (fun a b c => atStatement_of_mode (starvedAt2 a b c))

theorem starvedEnded : ∀ k, 7 ≤ k → (starved k).ended = none :=
  of_rounds starvedRounds (fun m => m.ended = none)
    (fun a b c => ended_none_of_stepBy (starvedStep0 a b c))
    (fun a b c => ended_none_of_stepBy (starvedStep1 a b c))
    (fun a b c => ended_none_of_stepBy (starvedStep2 a b c))

/-- The premises hold and the guard is true at every turn, yet from turn 7
on `[0]` is at its statement at every turn, and the execution neither ends
nor meets exhaustion. -/
theorem starved_not_starvationFree : ¬ StarvationFree 1 env starved := by
  intro hsf
  obtain ⟨k, hk, hend | hexh | hnot⟩ :=
    hsf (boundedComputing_of_reachesWaits starved_reachesWaits 1) starved_blocksEnd 7 [0] theObject (unguarded theObject) (1, 1)
      (starvedAt 7 (Nat.le_refl 7)) ⟨0, fun k _ => guardTrue (starved k)⟩
  · rw [starvedEnded k (by omega)] at hend
    simp at hend
  · rw [exhausted_env] at hexh
    simp at hexh
  · exact hnot (starvedAt k (by omega))

/-! ## The served execution -/

theorem servedRounds (r : Nat) :
    served (12 + 3 * r) = bump (r * dShared) (r * dSteps) (r * dEnded) S0 ∧
      served (12 + 3 * r + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) S1 ∧
      served (12 + 3 * r + 1 + 1) = bump (r * dShared) (r * dSteps) (r * dEnded) S2 :=
  round_machines served_succ servedStart servedStep0 servedStep1 servedStep2 r

/-- The root is given its turn and can step at the first machine of each
round, at which `[0]`, completed, and any other strand cannot step. -/
theorem served_fair : Fair code env served servingTurns := by
  refine ⟨fun n => execution_succ code env servingTurns start n, fun n src _ => ?_⟩
  cases src with
  | strand s =>
    by_cases e : s = []
    · subst e
      refine ⟨12 + 3 * n, by omega, Or.inl ⟨servingTurns_late (k := 12 + 3 * n) (by omega), ?_⟩⟩
      simp only [(servedRounds n).1, stepAt, servedStep0, Option.isSome_some]
    · refine ⟨12 + 3 * n, by omega, Or.inr ?_⟩
      simp only [(servedRounds n).1, stepAt, none_of_ids servedIdle0 servedIds0 e, Option.isNone_none]
  | host s =>
    refine ⟨12 + 3 * n, by omega, Or.inr ?_⟩
    simp only [(servedRounds n).1, host_none_of servedNoHost0, Option.isNone_none]
  | terminate =>
    exact ⟨n, Nat.le_refl n, Or.inr (by simp only [terminate_none, Option.isNone_none])⟩

/-- At the second machine of each round the root is at its statement and
`[0]` has completed. -/
theorem served_reachesWaits : ReachesWaits env served := by
  intro n s _ _ _
  refine ⟨12 + 3 * n + 1, by omega, Or.inr (Or.inr fun st' hst' => ?_)⟩
  rw [(servedRounds n).2.1] at hst' ⊢
  exact holds_of_strand (servedWait1 _ _ _) hst'

/-- Nor does either hold an object there. -/
theorem served_blocksEnd : BlocksEnd env served := by
  intro n s _ _ _
  refine ⟨12 + 3 * n + 1, by omega, Or.inr (Or.inr fun st' hst' => ?_)⟩
  rw [(servedRounds n).2.1] at hst'
  exact List.isEmpty_iff.mp (holds_of_strand (servedFree1 _ _ _) hst')

/-- At the third machine of each round no strand is at a statement, so each
statement begun before it is no longer the one its strand is at. -/
theorem served_starvationFree : StarvationFree 1 env served := by
  intro _ _ n s o h next _ _
  refine ⟨12 + 3 * n + 1 + 1, by omega, Or.inr (Or.inr ?_)⟩
  rw [(servedRounds n).2.2]
  exact not_atStatement (servedNone2 _ _ _)

/-! ## The two theorems -/

/-- An unbounded execution of the contention script, from its start, is
`Fair`, meets WAIT-2's premises at one driver, and is not
`StarvationFree`: `[0]`'s begun statement, which has no guard, never takes
effect. -/
theorem contention_fair_not_starvationFree :
    ∃ (ms : Nat → Machine Pt) (sched : Nat → StepSource),
      ms 0 = Machine.start (contention false) (record := false) ∧
      Fair (contention false) ({} : Env).unordered ms sched ∧
      BoundedComputing 1 ({} : Env).unordered ms ∧ BlocksEnd ({} : Env).unordered ms ∧
      ¬ StarvationFree 1 ({} : Env).unordered ms :=
  ⟨starved, starvingTurns, rfl, starved_fair, boundedComputing_of_reachesWaits starved_reachesWaits 1,
    starved_blocksEnd, starved_not_starvationFree⟩

/-- Another unbounded execution of the same script, from the same start, is
`Fair`, meets the same premises, and is `StarvationFree`. -/
theorem contention_served_fair_starvationFree :
    ∃ (ms : Nat → Machine Pt) (sched : Nat → StepSource),
      ms 0 = Machine.start (contention false) (record := false) ∧
      Fair (contention false) ({} : Env).unordered ms sched ∧
      BoundedComputing 1 ({} : Env).unordered ms ∧ BlocksEnd ({} : Env).unordered ms ∧
      StarvationFree 1 ({} : Env).unordered ms :=
  ⟨served, servingTurns, rfl, served_fair, boundedComputing_of_reachesWaits served_reachesWaits 1,
    served_blocksEnd, served_starvationFree⟩

/-! ## An execution that ends

The return of the entry ends the execution and leaves the root's strand
running, neither completed nor at a wait (`applyControl`). No strand takes a
step after the end, so `ReachesWaits` counts the end as reached: the
execution that stays at the ended machine meets it, which the root's strand
alone would not give. -/

/-- A script whose root returns at once. -/
def returns : Script := ⟨[[fun _ => .finish (.ret [statusOwned 0])]]⟩

/-- The machine after that return. -/
def returned : Machine Pt := stepOrStay returns env [] (Machine.start returns (record := false))

/-- The execution has ended. -/
theorem returned_ended : returned.ended.isSome = true := by
  decide +kernel

/-- The root's strand is there, and it has neither completed nor reached a
wait. -/
theorem returned_root_runs : (returned.strand? []).map returned.doneOrWaiting = some false := by
  decide +kernel

/-- In the execution that stays at the ended machine no context computes for
ever, through its end. -/
theorem returned_reachesWaits : ReachesWaits env (fun _ : Nat => returned) := by
  intro n _ _ _ _
  exact ⟨n, Nat.le_refl n, Or.inl returned_ended⟩

/-! ## A context that computes for ever

The case WAIT-2's driver count is for: the root goes round without waiting.
Its machines are alike but for the root's count of steps. -/

/-- A script whose root goes back to its first point for ever. -/
def loops : Script := ⟨[[fun _ => .finish (.goto (0, 0))]]⟩

def L0 : Machine Pt := Machine.start loops (record := false)

/-- The execution that gives the root every turn. -/
def computing : Nat → Machine Pt := execution loops env (fun _ => .strand []) L0

kernel_rfl loopStart : bump 0 0 0 L0 = L0

kernel_rfl loopStep : ∀ b : Nat, stepBy loops env (bump 0 b 0 L0) [] = some (bump 0 (b + 1) 0 L0)

kernel_rfl loopEnded : ∀ b : Nat, (bump 0 b 0 L0).ended = none

kernel_rfl loopIds : ∀ b : Nat, (bump 0 b 0 L0).strands.all (fun st => decide (st.id = [])) = true

-- The root is a context, and neither completed nor at a wait.
kernel_rfl loopRoot : ∀ b : Nat,
  ((bump 0 b 0 L0).strand? []).map (fun st => (st.member, (bump 0 b 0 L0).doneOrWaiting st)) =
    some (false, false)

theorem computing_at (n : Nat) : computing n = bump 0 n 0 L0 := by
  induction n with
  | zero => exact loopStart.symm
  | succ n ih =>
    have e := execution_succ loops env (fun _ => .strand []) L0 n
    change computing (n + 1) = (stepBy loops env (computing n) []).getD (computing n) at e
    rw [e, ih, loopStep, Option.getD_some]

/-- From every turn on the root computes for ever. -/
theorem computing_from (n : Nat) : ComputesFrom env computing n [] := by
  have root : ∀ k, ∃ st, (computing k).strand? [] = some st ∧ st.member = false ∧
      (computing k).doneOrWaiting st = false := by
    intro k
    rw [computing_at]
    have h := loopRoot k
    cases hs : (bump 0 k 0 L0).strand? [] with
    | none => rw [hs] at h; simp at h
    | some st =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨st, rfl, h.1, h.2⟩
  obtain ⟨st, hs, hm, _⟩ := root n
  refine ⟨⟨st, hs, hm⟩, fun k _ hset => ?_⟩
  rcases hset with hend | hexh | hall
  · rw [computing_at, loopEnded] at hend
    simp at hend
  · rw [exhausted_env] at hexh
    simp at hexh
  · obtain ⟨st', hs', _, hr⟩ := root k
    rw [hall st' hs'] at hr
    simp at hr

/-- The root is the only context, so at most one computes for ever. -/
theorem computing_bounded : BoundedComputing 1 env computing := by
  intro n cs hnodup hcs
  have isRoot : ∀ s ∈ cs, s = [] := by
    intro s hs
    obtain ⟨⟨st, hst, _⟩, _⟩ := hcs s hs
    rw [computing_at] at hst
    have hf : (bump 0 n 0 L0).strands.find? (·.id == s) = some st := hst
    have hid : st.id = s := by simpa using List.find?_some hf
    have hroot := holds_of_strand (loopIds n) hst
    exact hid.symm.trans (of_decide_eq_true hroot)
  match cs, hnodup, isRoot with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | a :: b :: rest, hnodup, isRoot =>
    have ha : a = [] := isRoot a (by simp)
    have hb : b = [] := isRoot b (by simp)
    rw [ha, hb] at hnodup
    simp at hnodup

/-- One context that computes for ever meets WAIT-2's premise at one driver
and not at none, so the driver count is what bounds it; and it fails the
stronger condition that every context keeps reaching a wait. -/
theorem computing_bounded_by_one_driver :
    BoundedComputing 1 env computing ∧ ¬ BoundedComputing 0 env computing ∧
      ¬ ReachesWaits env computing := by
  refine ⟨computing_bounded, fun h => ?_, fun h => ?_⟩
  · have hle := h 0 [[]] (by simp) (by
      intro s hs
      rw [List.mem_singleton.mp hs]
      exact computing_from 0)
    simp at hle
  · obtain ⟨⟨st, hs, hm⟩, hnever⟩ := computing_from 0
    obtain ⟨k, hk, hset⟩ := h 0 [] st hs hm
    exact hnever k hk hset

/-! ## The join of an overlapped member

A context whose member computes for ever stays at the join of the member's
run, and its driver with it. -/

/-- Every order open and every overlap site's permission taken. -/
def overlapping : Env := { env with overlap := fun _ _ => true }

/-- A script whose root overlaps one member, which goes round for ever. -/
def overlapsLoop : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), [])] [] (0, 1)), fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .finish (.goto (1, 0)) ]]⟩

/-- A script whose root starts one context, which goes round for ever, and
joins it. -/
def startsLoop : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)), fun _ => .finish (.join (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .finish (.goto (1, 0)) ]]⟩

/-- The root at the join of its member. -/
def atMemberJoin : Machine Pt :=
  stepOrStay overlapsLoop overlapping [] (Machine.start overlapsLoop (record := false))

/-- The root at the join of its context. -/
def atContextJoin : Machine Pt :=
  stepOrStay startsLoop env [] (stepOrStay startsLoop env [] (Machine.start startsLoop (record := false)))

/-- The strands a strand joins. -/
def joined (st : Strand Pt) : List StrandId :=
  match st.mode with
  | .joining ids _ _ => ids
  | _ => []

/-- At the join of a member the root counts as computing. -/
theorem member_join_computes :
    (atMemberJoin.strand? []).map (fun st => (joined st, atMemberJoin.doneOrWaiting st)) =
      some ([[0]], false) := by
  decide +kernel

/-- At the join of a context the root is at a legal wait. -/
theorem context_join_waits :
    (atContextJoin.strand? []).map (fun st => (joined st, atContextJoin.doneOrWaiting st)) =
      some ([[0]], true) := by
  decide +kernel

#standard_axioms_only Probe.Starvation.contention_fair_not_starvationFree
  Probe.Starvation.contention_served_fair_starvationFree Probe.Starvation.returned_root_runs
  Probe.Starvation.returned_reachesWaits Probe.Starvation.computing_bounded_by_one_driver
  Probe.Starvation.member_join_computes Probe.Starvation.context_join_waits

end Probe.Starvation
