import Fixtures.ConcurrencyLemmas
import Fixtures.HostSteps

/-!
# Pairs of steps the exchange statements must tell apart

`StepLabel.Independent` says which two steps may be exchanged. Each script
here has two steps that the inputs, the object a guard waits for, or the end
of a binding's scope order, and safe code (`Good`) reaches them.
-/

namespace Probe.ExchangeCounterexamples

open Kernel Probe Probe.Concurrency Probe.ConcurrencyLemmas

/-- Whether safe code reaches a machine at which `test` holds. -/
def safelyReaches (c : Script) (env : Env) (fuel : Nat) (test : Env → Machine Pt → Bool) : Bool :=
  Probe.Determinism.safe c env.unordered fuel && (statesOf c env.unordered fuel).any (test env.unordered)

/-! ## The host's termination -/

/-- `twoHosts` with its site taken, whose host terminates the execution after
one host effect. -/
def oneHostEffect : Env :=
  { inputs := { hostOutcome := outcomes, termination := some (1, status 9) }, overlap := fun _ _ => true }

-- Each member's host effect is allowed; after either one the other is not.
#guard safelyReaches twoHosts oneHostEffect 16 fun u m => !diamondAt twoHosts u m
#guard !safelyReaches twoHosts oneHostEffect 16 fun u m => !sequenceAt twoHosts u m

/-! ## A guard read again beside a statement on its object -/

/-- The root waits at a statement on `s` for the word `w`; the started
context claims the word and then executes a statement on `s`. -/
def guardBesideStatement : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 4))),
    fun a => .consume (v a "w2") fun h => .consume (v a "s2") fun g =>
      .finish (.start (1, 0) [("w", h), ("s", g)] none (0, 5)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => .result (match vs with
            | [.owned (.int _ _ n)] => n == 1
            | _ => false) } (0, 6)))),
    fun _ => .finish (.atomicEnd (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 1)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (1, 2))),
    fun _ => .finish (.atomicEnd (1, 3)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ]
]⟩

-- Both may be next: the guard's step that reads the word again, which makes no
-- event, and the point of the context's statement. After the point the guard
-- waits for the object.
#guard safelyReaches guardBesideStatement {} 24 fun u m => !diamondAt guardBesideStatement u m
-- The guard reads the word again after the context's statement has ended, and
-- cannot before.
#guard safelyReaches guardBesideStatement {} 24 fun u m => !sequenceAt guardBesideStatement u m

/-! ## The end of a binding's scope beside its activation's return -/

/-- The root names, at a scope exit, a binding of the activation that the
started context's call runs. -/
def foreignScopeEnd : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.scopeExit [.binding ([0], 1) "x"] [] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.call (2, 0) [("x", .owned (u8 1))] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

-- The call's return names the binding only where no scope exit has.
#guard safelyReaches foreignScopeEnd {} 14 fun u m => !diamondAt foreignScopeEnd u m
#guard safelyReaches foreignScopeEnd {} 14 fun u m => !sequenceAt foreignScopeEnd u m
#guard safelyReaches foreignScopeEnd {} 14 fun u m => !frameRepeatsAt foreignScopeEnd u m

/-! ## Independent steps whose reads `ReadsAgree` does not match -/

/-- Pairs of independent steps at `m`, the second of which leaves something
`ReadsAgree` compares for the first unequal. -/
def unreadPairs (c : Script) (u : Env) (m : Machine Pt) : Nat :=
  let steps := stepsFrom c u m
  (steps.flatMap fun (a, ma) => steps.filter fun (b, mb) =>
    a != b && independentB (stepLabelOf m ma a) (stepLabelOf m mb b) && !readsAgreeB u m mb ma a.concerns).length

-- A started context's own step changes its record, which `ReadsAgree` compares
-- for every step of the frame that started it.
#guard safelyReaches foreignScopeEnd {} 14 fun u m => unreadPairs foreignScopeEnd u m != 0 && diamondAt foreignScopeEnd u m

/-! ## Read-back at the ends of an execution -/

#guard readBackHolds twoHosts oneHostEffect 12
#guard readBackHolds Probe.Determinism.hiddenStuck {} 8
#guard readBackHolds Probe.HostSteps.hostWhileRoot { inputs := { hostOutcome := fun _ _ => .owned (u8 3) } } 12
#guard readBackHolds closeDuringStatement {} 14
#guard readBackHolds twoHandlesInOne {} 14

end Probe.ExchangeCounterexamples
