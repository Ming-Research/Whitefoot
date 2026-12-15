import Fixtures.BoundContextSchedules

/-!
# Weak fairness and starvation freedom on the contention case

The contention script of `BoundContextSchedules.lean` (`contention false`):
the root starts `[0]`, which begins one atomic statement with no guard on
the shared object, and then takes the object in a statement with no guard,
round after round, for ever.

From the second round of the root on, each round is three steps of the root,
and the machine at a round's start is the one at the previous round's start
but for three counters that grow and that no step reads under
`Env.unordered`: the count of shared effects, the root's count of steps and
the object's count of ended handles (`bump`). Each of the three steps is
checked once for every value of those counters, by Lean's kernel
(`kernel_rfl`), so the facts below hold of every turn of the unbounded
execution.
-/

namespace Probe.Starvation

open Kernel Probe Probe.Determinism Probe.BoundContext

open Lean Elab Command Term Meta in
/-- `kernel_rfl name : ∀ xs, lhs = rhs` adds the theorem `name`, proved by
`fun xs => Eq.refl lhs`, which only Lean's kernel checks: the kernel accepts
it exactly when `lhs` and `rhs` reduce to the same term for every `xs`. It
is `decide +kernel` for an equality whose sides hold variables, which no
decision procedure evaluates; the elaborator's own check of definitional
equality is not used, as it does not unfold the machine's steps as far. -/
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
reads one: at each turn the scheduled strand steps where it can. -/
def execution (c : Script) (env : Env) (sched : Nat → StrandId) (m : Machine Pt) : Nat → Machine Pt
  | 0 => m
  | n + 1 => stepOrStay c env (sched n) (execution c env sched m n)

/-- The contention script whose root's rounds are atomic statements alone. -/
def code : Script := contention false

/-- Every order open, no exhaustion. -/
def env : Env := ({} : Env).unordered

/-- The start, keeping no trace: no step reads it. -/
def start : Machine Pt := Machine.start code (record := false)

/-- `[0]` begins its statement at turn 3; every other turn is the root's. -/
def starving (n : Nat) : StrandId := if n = 3 then [0] else []

/-- The starving execution. -/
def ms : Nat → Machine Pt := execution code env starving start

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

/-- The three machines of a round, from the second round's start on. -/
def R0 : Machine Pt := ms 7
def R1 : Machine Pt := ms 8
def R2 : Machine Pt := ms 9

/-- What a round adds to each counter `bump` moves. -/
def dShared : Nat := (ms 10).shared - R0.shared
def dSteps : Nat := rootSteps (ms 10) - rootSteps R0
def dEnded : Nat := endedOf (ms 10) - endedOf R0

/-! ## Probes of the round's shape, before the kernel's checks -/

#guard roundStart R0 && roundStart (ms 10)
#guard same (ms 10) (bump dShared dSteps dEnded R0)
#guard (stepBy code env (bump 5 7 2 R0) []).map (same · (bump 5 7 2 R1)) == some true
#guard (stepBy code env (bump 5 7 2 R1) []).map (same · (bump 5 7 2 R2)) == some true
#guard (stepBy code env (bump 5 7 2 R2) []).map
  (same · (bump (5 + dShared) (7 + dSteps) (2 + dEnded) R0)) == some true

/-! ## The round, for every value of the counters -/

kernel_rfl R0_period : ms 10 = bump dShared dSteps dEnded R0

kernel_rfl step0 : ∀ a b c : Nat, stepBy code env (bump a b c R0) [] = some (bump a b c R1)

kernel_rfl step1 : ∀ a b c : Nat, stepBy code env (bump a b c R1) [] = some (bump a b c R2)

kernel_rfl step2 : ∀ a b c : Nat,
  stepBy code env (bump a b c R2) [] = some (bump (a + dShared) (b + dSteps) (c + dEnded) R0)

#standard_axioms_only Probe.Starvation.R0_period Probe.Starvation.step0 Probe.Starvation.step1
  Probe.Starvation.step2

end Probe.Starvation
