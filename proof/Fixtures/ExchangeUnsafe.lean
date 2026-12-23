import Fixtures.ExchangeCounterexamples
import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.ConcurrencyProof.StepSquare

/-!
# The exchange statements at every reached machine (#1873)

The exchange statements ask of the machine that an execution with every order
open reaches it, and nothing of the code's other executions. Eight scripts
here have an execution with a stuck strand or a race, and the forms of the
statements hold at every state their executions reach (`exchangesHold`). Two
of the eight, `stuckMember` and `lateRelease`, reach no state with two
independent steps, so they are no evidence for the exchange; the other six
each have some.

Three more scripts have the pairs of steps that change one array, one object
or one word in two ways that commute, and one, `wordParts`, a pair that uses
two parts of one word and does not. The facts of a step the proof of the
exchange rests on are decided at every state of all of them, and each form
refuses a machine altered to break it.
-/

namespace Probe.ExchangeUnsafe

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.ExchangeCounterexamples

abbrev M := Machine Pt

/-! ## The facts of a step -/

/-- `FrameActivationsExist` at one machine. -/
def framesLive (m : M) : Bool :=
  m.strands.all fun st => st.frames.all fun f => m.store.acts.contains f.act

/-- `StepCountsFromEvents` for one step. -/
def countsAdd (m n : M) : Bool :=
  let k (p : Event → Bool) := (stepEvents m n).countP p
  n.shared == m.shared + k Event.shared && n.hostDone == m.hostDone + k Event.host &&
    n.ends == m.ends + k Event.ending

/-- For the step of strand `s` from `m` to `n`: each activation numbered by
the counts it raised exists at `n` or is one the step compares
(`StepActs.born_compared`), and each new activation is one of those
(`StepActs.Begins`). -/
def numberedBegin (m n : M) (s : StrandId) : Bool :=
  let o := m.originOf s
  let k := m.counts o
  let k' := n.counts o
  let numbered : List ActId :=
    ((List.range k'.acts).filter (k.acts ≤ ·)).map (fun i => (o, i)) ++
      ((List.range k'.started).filter (k.started ≤ ·)).map fun i => (o ++ [i], 0)
  numbered.all (fun act => n.store.acts.contains act || (m.stepActs n s).contains act) &&
    n.store.acts.all fun act => m.store.acts.contains act || numbered.contains act

/-- `StepActs.stepActs_same` for one step taken from `m` to `m'` and from `n`
to `n'`. -/
def sameActs (m m' n n' : M) (s : StrandId) : Bool :=
  (m.stepActs m' s).all ((n.stepActs n' s).contains ·) && (n.stepActs n' s).all ((m.stepActs m' s).contains ·)

/-- These facts at every state of `c`, the last of every two steps one of
which reads alike after the other. -/
def stepFactsHold (c : Script) (env : Env) (fuel : Nat) : Bool :=
  let u := env.unordered
  (statesOf c u fuel).all fun m =>
    let steps := stepsFrom c u m
    framesLive m && steps.all fun (s, m') =>
      countsAdd m m' && numberedBegin m m' s.concerns && steps.all fun (t, n) =>
        s == t || !readsAgreeB u m n m' s.concerns ||
          match stepAt c u n s with
          | some n' => sameActs m m' n n' s.concerns
          | none => false

/-! ## Code with a stuck strand or a race -/

/-- The root puts a handle of one object in another of kind `kind`, and gives
each of two members a handle of the outer one. -/
def nestedRoot (kind : ObjKind) : List (ActId → Row Pt) :=
  [ fun a => .finish (.create kind Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create kind Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 3))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ]

/-- Both members release their handles; the first then has no defined step. -/
def nestedStuck : Script := ⟨[
  nestedRoot .shared,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun a => .read (v a "missing") fun _ => .finish (.ret []) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (2, 1)),
    fun _ => .finish (.ret []) ] ]⟩

/-- Some execution of `c` has a stuck strand or a race, and the statements hold
at every state its executions reach. -/
def holdsUnsafe (c : Script) (env : Env) (fuel : Nat) : Bool :=
  !Probe.Determinism.safe c env.unordered fuel && exchangesHold c env fuel && stepFactsHold c env fuel

#guard holdsUnsafe nestedStuck takeAll 18
#guard holdsUnsafe racing {} 14
#guard holdsUnsafe foreignBinding {} 14
#guard holdsUnsafe twoStuckSites takeAll 14
#guard holdsUnsafe nestedLateStuck takeAll 14
#guard holdsUnsafe guardForeign takeAll 14
#guard holdsUnsafe stuckMember takeAll 14
#guard holdsUnsafe lateRelease takeAll 14
#guard [independentPairs nestedStuck takeAll.unordered 18, independentPairs racing (Env.unordered {}) 14,
  independentPairs foreignBinding (Env.unordered {}) 14, independentPairs twoStuckSites takeAll.unordered 14,
  independentPairs nestedLateStuck takeAll.unordered 14, independentPairs guardForeign takeAll.unordered 14].all
    (· != 0)

/-! ## Pairs that change one thing in two ways -/

/-- Whether some event of one step and some event of the other are as `p`
says. -/
def someEvents (p : EvKind → EvKind → Bool) (x y : StepLabel) : Bool :=
  x.events.any fun e => y.events.any fun e' => p e.kind e'.kind

/-- Two writes of two parts of one root. -/
def twoParts : EvKind → EvKind → Bool
  | .access a, .access b => a.writes && b.writes && a.place.root == b.place.root && a.place != b.place
  | _, _ => false

/-- Two shares of one object. -/
def oneObject : EvKind → EvKind → Bool
  | .share o, .share o' => o == o'
  | _, _ => false

/-- A share of a one-word cell and a claim of its word. -/
def shareAndClaim : EvKind → EvKind → Bool
  | .share o, .access a => a.claim && a.place.root == .word o
  | _, _ => false

/-- The root and the started context each share the root's first object. -/
def twoShares : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "a") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.share firstObject (v a "b") (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.share firstObject (v a "g") (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root shares a one-word cell while the started context claims its
word. -/
def shareBesideClaim : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.share firstObject (v a "w2") (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .claim ⟨.word firstObject, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The two members of `localWrite` each write one element of the root's `A`.
#guard someIndependent (someEvents twoParts) localWrite takeAll.unordered 16
#guard stepFactsHold localWrite takeAll 16
#guard someIndependent (someEvents oneObject) twoShares (Env.unordered {}) 14
#guard exchangesHold twoShares {} 14 && stepFactsHold twoShares {} 14
#guard someIndependent (someEvents shareAndClaim) shareBesideClaim (Env.unordered {}) 14
#guard exchangesHold shareBesideClaim {} 14 && stepFactsHold shareBesideClaim {} 14

/-! ## Two parts of one word -/

/-- A one-word cell made with a value of two parts. The root's guard reads one
part of the word; the started context claims the other. -/
def wordParts : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (pair 0 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun _ => .finish (.start (1, 0) [] none (0, 3)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o
      { words := [⟨.word firstObject, [1]⟩], test := fun _ => .result true } (0, 4))),
    fun _ => .finish (.atomicEnd (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .claim ⟨.word firstObject, [0]⟩ (claimWith 1) fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The guard's read records the word's count of claims, which the claim of the
-- other part raises, and the two places do not overlap: independence by places
-- alone admits the two steps, and they do not exchange.
#guard safelyReaches wordParts {} 20 fun u m => !diamondBy placesIndependentB wordParts u m
#guard safelyReaches wordParts {} 20 fun u m => !sequenceBy placesIndependentB wordParts u m
#guard exchangesHold wordParts {} 20 && stepFactsHold wordParts {} 20

/-! ## Machines the forms refuse -/

/-- `m` with one activation more, or without one. -/
def withAct (m : M) (act : ActId) : M := { m with store := { m.store with acts := act :: m.store.acts } }
def withoutAct (m : M) (act : ActId) : M :=
  { m with store := { m.store with acts := m.store.acts.filter (· != act) } }

-- A machine without the activation of a frame.
#guard framesLive (Machine.start localWrite : M)
#guard !framesLive (withoutAct (Machine.start localWrite) ([], 0))

/-- The steps of `localWrite` from every state its executions reach. -/
def localSteps : List (M × StepSource × M) :=
  (statesOf localWrite takeAll.unordered 16).flatMap fun m =>
    (stepsFrom localWrite takeAll.unordered m).map fun (s, n) => (m, s, n)

#guard !localSteps.isEmpty
-- Each count of ordered effects off by one.
#guard localSteps.all fun (m, _, n) => !countsAdd m { n with shared := n.shared + 1 } &&
  !countsAdd m { n with hostDone := n.hostDone + 1 } && !countsAdd m { n with ends := n.ends + 1 }
-- An activation no count numbers, and a count that numbers one that does not
-- exist.
#guard localSteps.all fun (m, s, n) => !numberedBegin m (withAct n ([7], 3)) s.concerns &&
  !numberedBegin m (n.setCounts (m.originOf s.concerns)
    { n.counts (m.originOf s.concerns) with acts := (n.counts (m.originOf s.concerns)).acts + 1 }) s.concerns
-- One of two alike steps that begins an activation more.
#guard localSteps.all fun (m, s, n) => sameActs m n m n s.concerns &&
  !sameActs m n m (withAct n ([7], 3)) s.concerns

/-- `m` with `x` as every root's value that is `y` there. -/
def withValue (m : M) (y x : Held) : M :=
  { m with store := { m.store with roots := m.store.roots.map fun (r, h) => (r, if h == y then x else h) } }

-- Alike machines hold the same at every element of an array, not only at the
-- one a step writes.
#guard (statesOf localWrite takeAll.unordered 16).any fun m =>
  alikeB m m && !alikeB m (withValue m (.owned (pair 0 0)) (.owned (pair 0 9)))

/-! ## What the proofs of the exchange rest on

`theorems.txt` does not list these theorems, since no statement of part L12
names them. Each rests on the three axioms of Lean's logic alone. -/

/-- info: 'Kernel.StrandOrigins.originsApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.StrandOrigins.originsApart

/-- info: 'Kernel.StepActs.begun_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.StepActs.begun_exist

/-- info: 'Kernel.StepActs.stepActs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.StepActs.stepActs_same

/-- info: 'Kernel.StepSquare.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.StepSquare.commute

/-- info: 'Kernel.FrameSample.repeats_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.FrameSample.repeats_call

/-- info: 'Kernel.FrameSample.repeats_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.FrameSample.repeats_share

/-- info: 'Kernel.FrameSample.repeats_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kernel.FrameSample.repeats_start

end Probe.ExchangeUnsafe
