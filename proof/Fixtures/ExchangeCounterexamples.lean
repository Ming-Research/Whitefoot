import Fixtures.FrameReads
import Fixtures.HostSteps

/-!
# Pairs of steps the exchange statements must tell apart

`StepLabel.Independent` says which two steps may be exchanged. Each script
here has two steps that the inputs, the object a guard waits for, or the end
of a binding's scope order, and safe code reaches them. The label tells apart
those of the last two kinds, which its first form did not. Two host effects
of which the inputs allow only one are still independent by it, and
`StepsExchangeDiamond` says nothing of such steps: it asks that the host's
termination has come at no place the two take.
-/

namespace Probe.ExchangeCounterexamples

open Kernel Probe Probe.Concurrency Probe.ConcurrencyLemmas Probe.FrameReads

/-- Whether safe code reaches a machine at which `test` holds. -/
def safelyReaches (c : Script) (env : Env) (fuel : Nat) (test : Env → Machine Pt → Bool) : Bool :=
  Probe.Determinism.safe c env.unordered fuel && (statesOf c env.unordered fuel).any (test env.unordered)

/-! ## The host's termination -/

/-- `twoHosts` with its site taken, whose host terminates the execution after
one host effect. -/
def oneHostEffect : Env :=
  { inputs := { hostOutcome := outcomes, termination := some (1, status 9) }, overlap := fun _ _ => true }

/-- Two independent steps at `m` that each make a host effect. -/
def twoHostSteps (c : Script) (u : Env) (m : Machine Pt) (clear : Bool) : Bool :=
  let steps := stepsFrom c u m
  steps.any fun (a, ma) => steps.any fun (b, mb) =>
    a != b && (stepEvents m ma).any Event.host && (stepEvents m mb).any Event.host &&
      independentB (stepLabelOf m ma a) (stepLabelOf m mb b) && terminationClear u m ma mb == clear

-- Each member's host effect is allowed; after either one the other is not.
-- So the diamond fails of all independent steps, and holds of those between
-- which the termination does not come.
#guard safelyReaches twoHosts oneHostEffect 16 fun u m => !diamondBy independentB twoHosts u m (terminated := true)
#guard safelyReaches twoHosts oneHostEffect 16 fun u m => twoHostSteps twoHosts u m false
#guard !safelyReaches twoHosts oneHostEffect 16 fun u m => twoHostSteps twoHosts u m true
#guard exchangesHold twoHosts oneHostEffect 16

/-- The same after two host effects: the two members' come before it. -/
def twoHostEffects : Env :=
  { oneHostEffect with inputs := { hostOutcome := outcomes, termination := some (2, status 9) } }

#guard safelyReaches twoHosts twoHostEffects 16 fun u m => twoHostSteps twoHosts u m true
#guard exchangesHold twoHosts twoHostEffects 16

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
-- waits for the object. The first form of independence admits the two.
#guard safelyReaches guardBesideStatement {} 24 fun u m => !diamondBy firstIndependent guardBesideStatement u m
-- The guard reads the word again after the context's statement has ended, and
-- cannot before.
#guard safelyReaches guardBesideStatement {} 24 fun u m => !sequenceBy firstIndependent guardBesideStatement u m
#guard exchangesHold guardBesideStatement {} 24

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
#guard safelyReaches foreignScopeEnd {} 14 fun u m => !diamondBy firstIndependent foreignScopeEnd u m
#guard safelyReaches foreignScopeEnd {} 14 fun u m => !sequenceBy firstIndependent foreignScopeEnd u m
#guard safelyReaches foreignScopeEnd {} 14 fun u m =>
  let steps := stepsFrom foreignScopeEnd u m
  steps.any fun (a, ma) => steps.any fun (_, n) =>
    firstReadsAgree u m n ma a.concerns && !repeatsB foreignScopeEnd u m ma n a
#guard exchangesHold foreignScopeEnd {} 14

/-! ## Independent steps whose reads the first form did not match -/

-- A started context's own step changes its record, which the first form of
-- `ReadsAgree` compares for every step of the frame that started it, so it
-- says nothing of two steps that exchange. `exchangesHold` checks that
-- `ReadsAgree` holds of every two independent steps (`readsKeptAt`).
#guard safelyReaches foreignScopeEnd {} 14 fun u m =>
  let steps := stepsFrom foreignScopeEnd u m
  diamondAt foreignScopeEnd u m && steps.any fun (a, ma) => steps.any fun (b, mb) =>
    a != b && independentB (stepLabelOf m ma a) (stepLabelOf m mb b) &&
      !firstReadsAgree u m mb ma a.concerns && readsAgreeB u m mb ma a.concerns

/-! ## Read-back at the ends of an execution -/

#guard readBackHolds twoHosts oneHostEffect 12
#guard readBackHolds Probe.Determinism.hiddenStuck {} 8
#guard readBackHolds Probe.HostSteps.hostWhileRoot { inputs := { hostOutcome := fun _ _ => .owned (u8 3) } } 12
#guard readBackHolds closeDuringStatement {} 14
#guard readBackHolds twoHandlesInOne {} 14

end Probe.ExchangeCounterexamples
