import Whitefoot

/-!
# The determinism statement the investigation proposes for part L1

`InputsDetermineContexts` of `proof/Whitefoot/Statements.lean` is false as
written (`README.md` beside this file, results 1 to 3). This file states the
sentence with the premises the scripts show it needs, so that the check of the
file shows the statement is well formed against the library; it proves
nothing.
-/

namespace Kernel

variable {C P : Type}

/-- The environment with every order of the inputs left open and a trusted
base that reports no exhaustion: an execution under it takes any step a
strand has. The outcomes the host produces and the input values stay. -/
def Env.unordered (env : Env) : Env :=
  { env with
    inputs := { env.inputs with hostOrder := [], sharedOrder := [],
                                handleEndOrder := fun _ => [], firstEnd := [] },
    exhaust := Exhaust.never }

/-- No execution of the code, whatever the orders of its inputs, has a stuck
strand or a race: what SAFE-1 and SAFE-3 state of an accepted program. -/
def SafeRuns [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m →
    (∀ s why, stepStrand c env.unordered m s ≠ StrandStep.stop (Stop.stuck why)) ∧
      ¬ Race m.trace

/-- Some strand of the machine has met resource exhaustion. -/
def MeetsExhaustion [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∃ s, stepStrand c env m s = StrandStep.stop Stop.exhausted

/-- EXEC-7, line 3, as proposed: of code no execution of which has a stuck
strand or a race, two executions that receive the same inputs in the same
order, whose orders name every ordered effect each took, under one trusted
base, and neither of which meets resource exhaustion, have the same
observable behavior and execute every context alike: each context's steps in
one are a prefix of its steps in the other, and the same where the context
completed in both. -/
def InputsDetermineContextsOfSafeCode : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m₁ m₂ : Machine P),
    SafeRuns c env →
    Reaches c env (Machine.start c) m₁ → Reaches c env (Machine.start c) m₂ →
    Final c env m₁ → Final c env m₂ →
    OrdersCover env m₁ → OrdersCover env m₂ →
    ¬ MeetsExhaustion c env m₁ → ¬ MeetsExhaustion c env m₂ →
    (∀ s, IsContext m₁ s ∨ IsContext m₂ s →
      (strandEvents m₁.trace s <+: strandEvents m₂.trace s ∨
        strandEvents m₂.trace s <+: strandEvents m₁.trace s) ∧
      (CompletedIn m₁ s → CompletedIn m₂ s →
        strandEvents m₁.trace s = strandEvents m₂.trace s)) ∧
    observable m₁ = observable m₂

end Kernel
