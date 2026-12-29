import Whitefoot.ConcurrencyProof.SerialLevels
import Whitefoot.Realizes
import Fixtures.ConcurrencyCounterexamples

/-!
# The statements part L12's proofs share, decided on any code

`Whitefoot/ConcurrencyLemmas.lean` states the lemmas the blocks of part L12's
proofs exchange. Each has a form here that decides it on any code whose
points have an equality, and `#guard`s run each form on the scripts of
`Fixtures/Concurrency.lean` and the instances of
`ConcurrencyCounterexamples.lean`: a statement about a step at every machine
an execution passes through (`machinesOf`, or the states of every
interleaving under every order open, `statesOf`), the invariants at every
such machine, the three pieces of the simulation and the three statements
they give at every final of the permitted choice, under orders that are not
empty as well, and a taken member's position at every machine of every
execution (`membersMatched`). A form false of a script fails the build.
`Fixtures/OverlapCaseTrees.lean` runs the same forms on the first case of
automatic overlap.
-/

namespace Probe.ConcurrencyLemmas

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples

variable {C P Q : Type} [Code C P] [BEq P]

/-! ## Comparisons -/

/-- What two optional values hold is the same: their structural equality,
the one `Kernel.sameStoreTest` decides at each root. -/
def heldSame (a b : Option Held) : Bool := a == b

/-- Two optional strands are the same strand record. -/
def strandOptSame (a b : Option (Strand P)) : Bool :=
  match a, b with
  | some x, some y => Probe.Determinism.strandSame x y
  | none, none => true
  | _, _ => false

/-- The steps the inputs allow at `m`, each with its source, a strand or
one of the host's steps. -/
def stepsFrom (c : C) (env : Env) (m : Machine P) : List (StepSource × Machine P) :=
  (Probe.Determinism.sources m).filterMap fun a => (stepAt c env m a).map fun m' => (a, m')

/-- The machine after the steps of `sched` from the start, each a step of the
source it names that the inputs allow; `none` when one is not allowed. -/
def afterSources (c : C) (env : Env) (sched : List StepSource) : Option (Machine P) :=
  sched.foldl (fun m s => m.bind fun x => stepAt c env x s) (some (Machine.start c))

/-- The states of every interleaving under `env` within `fuel` steps, one of
each at each length. -/
def statesOf (c : C) (env : Env) (fuel : Nat) : List (Machine P) :=
  (Probe.Determinism.levels c env fuel [Machine.start c]).foldl (· ++ ·) []

/-! ## The class of a step -/

/-- The classes of the steps taken at every machine an execution of `c` under
`env` passes through. -/
def classesOf (c : C) (env : Env) (fuel : Nat := 40) : List StepClass :=
  ((machinesOf c env fuel).flatMap fun m => (stepsFrom c env m).map fun (s, _) => sourceClass c m s).eraseDups

-- Each class has steps of the scripts: rows and sites in `localWrite` taken,
-- objects in `consumer`'s statements and `lateRelease`'s release.
#guard classesOf localWrite takeAll |>.contains .rows
#guard classesOf localWrite takeAll |>.contains .sites
#guard classesOf consumer {} 30 |>.contains .objects
#guard classesOf lateRelease takeAll |>.contains .objects

/-! ## The frame statements -/

/-- The places the frame of writes compares: every root of either store as a
whole, and each place an access of the step names, with its prefixes and the
first four parts beside it. -/
def placesOf (m m' : Machine P) : List Place :=
  ((m.store.roots ++ m'.store.roots).map fun (r, _) => ({ root := r, path := [] } : Place)) ++
    (stepEvents m m').flatMap fun e =>
      match e.kind with
      | .access a =>
        ((List.range (a.place.path.length + 1)).map fun n => { a.place with path := a.place.path.take n }) ++
          (List.range 4).map fun j => { a.place with path := a.place.path.dropLast ++ [j] }
      | _ => []

/-- `FrameWrites` at one machine. -/
def frameWritesAt (c : C) (env : Env) (m : Machine P) : Bool :=
  (stepsFrom c env m).all fun (_, m') =>
    (placesOf m m').all fun q => heldSame (m'.store.get? q) (m.store.get? q) || Kernel.inFootprintB m m' q

/-- `FrameRecords` at one machine. -/
def frameRecordsAt (c : C) (env : Env) (m : Machine P) : Bool :=
  (stepsFrom c env m).all fun (s, m') =>
    let evs := stepEvents m m'
    ((m.strands ++ m'.strands).map (·.id)).all (fun t =>
      t == s.concerns ||
        (match m.strand? t, m'.strand? t with
         | some x, some y => Probe.Determinism.strandSame x y
         | none, none => true
         | none, some _ => evs.any (·.kind == .start t)
         | some _, none => false)) &&
    ((m.objects ++ m'.objects).map (·.1)).all (fun o =>
      m.obj? o == m'.obj? o || evs.any (fun e => e.objects.contains o)) &&
    ((m.origins ++ m'.origins).map (·.1)).all (fun x =>
      x == m.originOf s.concerns || Probe.Determinism.countsSame (m.counts x) (m'.counts x)) &&
    m.members.all fun y => m'.members.contains y

/-- `MemberPlaceFrame` for the step from `m` to `m'`, at the places
`placesOf` samples: a place outside the step's footprint keeps whether it
exists and what lies under it. -/
def placeFrameStep (m m' : Machine P) : Bool :=
  let ps := placesOf m m'
  ps.all fun p => Kernel.inFootprintB m m' p ||
    (m.store.placeExists p == m'.store.placeExists p &&
      ps.all fun q => !p.covers q || heldSame (m.store.get? q) (m'.store.get? q))

/-- `MemberPlaceFrame` at one machine: at every step the inputs allow. -/
def placeFrameAt (c : C) (env : Env) (m : Machine P) : Bool :=
  (stepsFrom c env m).all fun (_, m') => placeFrameStep m m'

/-- `FrameFromEvents` at one machine. -/
def frameFromEventsAt (c : C) (env : Env) (m : Machine P) : Bool :=
  (stepsFrom c env m).all fun (s, m') =>
    let evs := stepEvents m m'
    let acts := m.stepActs m' s.concerns
    let left := (evs.map (·.kind)).foldl Machine.noteBindingEvent m.endedBindings
    (m.objects.map (·.1)).all (fun o =>
      match m.obj? o with
      | some ob => m'.obj? o == some (evs.foldl (Obj.after o) ob) && (m'.walk? o).isSome == (m.walk? o).isSome
      | none => true) &&
    (m'.endedBindings ++ left).all fun r =>
      (match r with
       | .binding a _ => acts.contains a
       | _ => false) || m'.endedBindings.contains r == left.contains r

/-- Whether activation `act` exists at both machines or at neither, with the
same value and the same scope end for each of its bindings. -/
def activationSame (m n : Machine P) (act : ActId) : Bool :=
  let of (r : Root) : Bool :=
    match r with
    | .binding a _ => a == act
    | _ => false
  m.store.acts.contains act == n.store.acts.contains act &&
    (((m.store.roots ++ n.store.roots).map (·.1)).filter of).all (fun r =>
      heldSame (m.store.root? r) (n.store.root? r)) &&
    ((m.endedBindings ++ n.endedBindings).filter of).all fun r =>
      m.endedBindings.contains r == n.endedBindings.contains r

/-- Whether an object has had as many claims at both machines. -/
def claimsSame (m n : Machine P) (o : ObjId) : Bool :=
  (m.obj? o).map (·.claims) == (n.obj? o).map (·.claims)

/-- Whether a place exists and holds alike in both machines: what it holds
decides every place under it. -/
def placeSame (m n : Machine P) (p : Place) : Bool :=
  m.store.placeExists p == n.store.placeExists p && heldSame (m.store.get? p) (n.store.get? p)

/-- `ReadsAgree` decided; a walk is a function, compared by whether the object
has one. -/
def readsAgreeB (env : Env) (m n m' : Machine P) (s : StrandId) : Bool :=
  let evs := stepEvents m m'
  heldSame n.ended m.ended && n.record == m.record && strandOptSame (n.strand? s) (m.strand? s) &&
    Probe.Determinism.countsSame (n.counts (m.originOf s)) (m.counts (m.originOf s)) &&
    (match m.strand? s with
     | some st =>
       (match st.mode with
        | .joining ids _ _ => ids
        | _ => []).all (fun t => strandOptSame (n.strand? t) (m.strand? t)) &&
         (st.frames.flatMap (·.children)).all fun t =>
           (n.strand? t).map (·.resultTo) == (m.strand? t).map (·.resultTo)
     | none => true) &&
    (m.stepActs m' s).all (activationSame n m) &&
    (evs.all fun e =>
      (match e.kind with
       | .access a => placeSame n m a.place &&
         n.store.selectsEntry a.place == m.store.selectsEntry a.place &&
         (match a.place.root with
          | .word w => claimsSame n m w
          | _ => true)
       | _ => true) &&
      match e.kind.objectUse with
      | some (o, true) => (n.obj? o).map (·.handles == 0) == (m.obj? o).map (·.handles == 0)
      | some (o, false) =>
        (n.obj? o).map (fun x => (x.kind, x.live, x.handles)) ==
          (m.obj? o).map (fun x => (x.kind, x.live, x.handles)) && (n.walk? o).isSome == (m.walk? o).isSome
      | none => true) &&
    (match m.guardReads s with
     | some g =>
       g.objects.all (fun i =>
           (n.strands.any fun x => x.id != s && x.holding.contains i) ==
             (m.strands.any fun x => x.id != s && x.holding.contains i)) &&
         g.words.all (fun p =>
           match p.root with
           | .word w => claimsSame n m w
           | _ => true) &&
         g.reads.all fun a => placeSame n m a.place
     | none => true) &&
    (List.range (evs.filter Event.host).length).all fun i =>
      terminatesBy env (n.hostDone + i) == terminatesBy env (m.hostDone + i)

/-- Two lists of events alike (`EventsAlike`). -/
def eventsAlikeB : List Event → List Event → Bool := Probe.Determinism.eventsAlike

/-- The conclusion of `FrameRepeats` for the step of `s` from `m` to `m'`,
taken from `n`. -/
def repeatsB (c : C) (u : Env) (m m' n : Machine P) (s : StepSource) : Bool :=
  match stepAt c u n s with
  | none => false
  | some n' =>
    let evs := stepEvents m m'
    eventsAlikeB (stepEvents n n') evs && strandOptSame (n'.strand? s.concerns) (m'.strand? s.concerns) &&
      Probe.Determinism.countsSame (n'.counts (m.originOf s.concerns)) (m'.counts (m.originOf s.concerns)) &&
      heldSame n'.ended m'.ended &&
      evs.all (fun e =>
        match e.kind with
        | .access a => !a.writes || heldSame (n'.store.get? a.place) (m'.store.get? a.place)
        | .start t => strandOptSame (n'.strand? t) (m'.strand? t)
        | .create o => n'.obj? o == m'.obj? o && (n'.walk? o).isSome == (m'.walk? o).isSome
        | _ => true) &&
      (m.stepActs m' s.concerns).all (activationSame n' m') &&
      m'.members.all (fun y => m.members.contains y || n'.members.contains y) &&
      n'.members.all fun y => n.members.contains y || m'.members.contains y

/-- `FrameRepeats` at one machine under every order open, each machine `n`
being one a step of another source reaches from it. -/
def frameRepeatsAt (c : C) (u : Env) (m : Machine P) : Bool :=
  let steps := stepsFrom c u m
  steps.all fun (s, m') => steps.all fun (t, n) =>
    s == t || !readsAgreeB u m n m' s.concerns || repeatsB c u m m' n s

/-- The number of pairs `frameRepeatsAt` compares at the states of `c`. -/
def repeatPairs (c : C) (u : Env) (fuel : Nat) : Nat :=
  ((statesOf c u fuel).map fun m =>
    let steps := stepsFrom c u m
    (steps.flatMap fun (s, m') => steps.filter fun (t, n) => s != t && readsAgreeB u m n m' s.concerns).length).foldl
    (· + ·) 0

/-- `FrameRepeats` at every two states of `c`, for the steps to which `kindOf`
gives a kind: the kinds of the steps that agree at two different states on
what they read, one for each such pair, or `none` where a step does not repeat
at one of them. -/
def repeatsAcross {κ : Type} (kindOf : Machine P → StepSource → Option κ) (c : C) (u : Env) (fuel : Nat) :
    Option (List κ) :=
  let ms := (statesOf c u fuel).zipIdx
  (ms.flatMap fun (m, i) => (stepsFrom c u m).filterMap fun (s, m') =>
      (kindOf m s).map fun k => (m, i, s, m', k)).foldl
    (fun acc (m, i, s, m', k) => ms.foldl (fun acc (n, j) => acc.bind fun ks =>
      if i != j && readsAgreeB u m n m' s.concerns then
        if repeatsB c u m m' n s then some (k :: ks) else none
      else some ks) acc) (some [])

/-! ## The invariants -/

/-- `MembersJoinedByStarter` at one machine. -/
def membersJoinedB (m : Machine P) : Bool :=
  m.strands.all fun st =>
    !st.member || st.completed ||
      match m.strand? st.starter with
      | some x =>
        x.mode.joins st.id && st.within == x.reach.holding && st.withinReadOnly == x.reach.readOnly &&
          decide (x.reach.redirect.length ≤ st.redirect.length) &&
          Probe.Determinism.listSame Probe.Determinism.redirectSame x.reach.redirect
            (st.redirect.drop (st.redirect.length - x.reach.redirect.length))
      | none => false

/-- `HolderPrefixesMembers` at one machine. -/
def holderPrefixesB (m : Machine P) : Bool :=
  m.strands.all fun st => st.completed || st.reach.holding.all fun o =>
    m.strands.any fun z => z.holding.contains o && z.id.isPrefixOf st.id

/-- `ReferencesStayInContext` at one machine. -/
def referencesStayB (m : Machine P) : Bool :=
  (m.strands.filter fun st => !st.member && !st.id.isEmpty).all fun x =>
    (m.store.roots.all fun (r, h) =>
      match r with
      | .binding a _ => h.places.all fun t =>
        match t.root with
        | .binding a' _ => x.id.isPrefixOf a.1 == x.id.isPrefixOf a'.1
        | _ => true
      | _ => true) &&
    m.strands.all fun st => st.frames.all fun f =>
      f.dests.all fun d =>
        match d.root with
        | .binding a' _ => x.id.isPrefixOf f.origin == x.id.isPrefixOf a'.1
        | _ => true

/-- The frame statements but that of reads, and the invariants, at every machine an execution of
`c` under `env` passes through, and the premises the invariants take;
`HeldObjectsLive`'s conclusion at one machine is `statementObjectsLiveB`,
which `Realizes.lean` proves equal to it (`statementObjectsLiveB_iff`). -/
def framesAndInvariants (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all fun m =>
    frameWritesAt c env m && frameRecordsAt c env m && frameFromEventsAt c env m && membersJoinedB m && holderPrefixesB m &&
      rowsStayLocalAt c env m && referencesStayB m && handlesCountedAt m && statementObjectsLiveB m

#guard framesAndInvariants localWrite {}
#guard framesAndInvariants localWrite takeAll
#guard framesAndInvariants reduction {}
#guard framesAndInvariants reduction takeAll
#guard framesAndInvariants nestedAccumulation {}
#guard framesAndInvariants nestedAccumulation takeAll
#guard framesAndInvariants siteInStatement {}
#guard framesAndInvariants siteInStatement takeAll
#guard framesAndInvariants stuckMember takeAll
#guard framesAndInvariants twoHosts { memberOrder with overlap := fun _ _ => true }
#guard framesAndInvariants hostAccumulate { hostsInOrder with overlap := fun _ _ => true }
#guard framesAndInvariants consumer {} 30
#guard framesAndInvariants (guardOnWord true) {} 30
#guard framesAndInvariants closeInStatement {}
#guard framesAndInvariants bindingJoin {}
#guard framesAndInvariants lateRelease takeAll

-- `MemberPlaceFrame` (#1118) at every machine of the two taken scripts.
#guard (machinesOf localWrite takeAll).all (placeFrameAt localWrite takeAll)
#guard (machinesOf reduction takeAll).all (placeFrameAt reduction takeAll)

/-! ## The exchange -/

/-- `GuardReads.Keeps` decided. -/
def guardKeptB (g : GuardReads) (e : Event) : Bool :=
  match e.kind with
  | .atomicEffect o _ => !g.objects.contains o
  | .atomicEnd o => !g.objects.contains o
  | .access a =>
    (!a.claim || g.words.all (·.root != a.place.root)) && (!a.writes || g.reads.all fun b => !a.overlaps b)
  | _ => true

/-- The roots an event names as bindings (`Event.names`). -/
def namedBy (e : Event) : List Root :=
  match e.kind with
  | .access a => [a.place.root]
  | .refBind r _ _ => [r]
  | .scopeEnd rs => rs
  | _ => []

/-- The binding an event begins a new lifetime of (`Event.rebinds`). -/
def reboundBy (e : Event) : Option Root :=
  match e.kind with
  | .access a => if a.kind == .write && a.place.path.isEmpty then some a.place.root else none
  | .refBind r _ _ => some r
  | _ => none

/-- `StepLabel.Spares` decided. -/
def sparesB (y x : StepLabel) : Bool :=
  let ended := x.events.flatMap Event.scopeRoots
  (match x.guard with
   | some g => g.reads.all fun b =>
       match b.place.root with
       | .binding a _ => !y.acts.contains a
       | _ => true
   | none => true) &&
  y.events.all fun e =>
    e.kind != .start x.source.concerns && e.kind != .join x.source.concerns && !e.ending &&
      (match x.guard with
       | some g => guardKeptB g e
       | none => true) &&
      (namedBy e).all (fun r =>
        match r with
        | .binding a _ => !x.acts.contains a
        | _ => true) &&
      match reboundBy e with
      | some r => !ended.contains r
      | none => true

/-- `StepLabel.Independent` without its last clause, on the accesses of one
word, decided: two parts of a word are then two places (`wordParts`,
`Fixtures/ExchangeUnsafe.lean`). -/
def placesIndependentB (x y : StepLabel) : Bool :=
  x.source.concerns != y.source.concerns &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b => !a.overlaps b || (!a.writes && !b.writes)
    | _, _ => true) &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, b), some (o', b') => o != o' || (b && b')
    | _, _ => true) &&
  sparesB y x && sparesB x y

/-- `StepLabel.Independent` decided. -/
def independentB (x y : StepLabel) : Bool :=
  placesIndependentB x y && x.events.all fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b =>
      match a.place.root with
      | .word w => b.place.root != .word w || (!a.claim && !b.claim)
      | _ => true
    | _, _ => true

/-- `StepLabel.Alike` decided. -/
def labelAlikeB (x y : StepLabel) : Bool :=
  x.source == y.source && eventsAlikeB x.events y.events && x.guard == y.guard &&
    x.acts.all (y.acts.contains ·) && y.acts.all (x.acts.contains ·)

/-- `Machine.Alike` decided; a walk is a function, compared by whether the
object has one. -/
def alikeB (m n : Machine P) : Bool :=
  sameStoreTest m.store n.store &&
    m.store.acts.all (n.store.acts.contains ·) && n.store.acts.all (m.store.acts.contains ·) &&
    m.endedBindings.all (n.endedBindings.contains ·) && n.endedBindings.all (m.endedBindings.contains ·) &&
    ((m.objects ++ n.objects).map (·.1)).all (fun o => m.obj? o == n.obj? o) &&
    ((m.walks ++ n.walks).map (·.1)).all (fun o => (m.walk? o).isSome == (n.walk? o).isSome) &&
    ((m.strands ++ n.strands).map (·.id)).all (fun s => strandOptSame (m.strand? s) (n.strand? s)) &&
    ((m.origins ++ n.origins).map (·.1)).all (fun o =>
      Probe.Determinism.countsSame (m.counts o) (n.counts o)) &&
    m.members.all (n.members.contains ·) && n.members.all (m.members.contains ·) &&
    m.record == n.record && heldSame m.ended n.ended &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    ((m.trace.toList ++ n.trace.toList).map (·.strand)).all fun s =>
      eventsAlikeB (strandEvents m.trace s) (strandEvents n.trace s)

/-- The host's termination has come at none of the places of the order of host
effects that the steps from `m` to `ma` and to `mb` together take. -/
def terminationClear (u : Env) (m ma mb : Machine P) : Bool :=
  (List.range (((stepEvents m ma).filter Event.host).length + ((stepEvents m mb).filter Event.host).length)).all
    fun i => !terminatesBy u (m.hostDone + i)

/-- `StepsExchangeDiamond` at one machine, under every order open, with `ind`
for the independence of two labels; with `terminated`, also of two steps
between which the host's termination comes, of which the statement says
nothing. -/
def diamondBy (ind : StepLabel → StepLabel → Bool) (c : C) (u : Env) (m : Machine P)
    (terminated : Bool := false) : Bool :=
  let steps := stepsFrom c u m
  steps.all fun (a, ma) => steps.all fun (b, mb) =>
    a == b || !(terminated || terminationClear u m ma mb) || !ind (stepLabelOf m ma a) (stepLabelOf m mb b) ||
      match stepAt c u ma b, stepAt c u mb a with
      | some mab, some mba =>
        labelAlikeB (stepLabelOf ma mab b) (stepLabelOf m mb b) && labelAlikeB (stepLabelOf mb mba a) (stepLabelOf m ma a) &&
          alikeB mab mba
      | _, _ => false

def diamondAt (c : C) (u : Env) (m : Machine P) : Bool := diamondBy independentB c u m

/-- `StepsExchange` at one machine, under every order open, with `ind` for the
independence of two labels. -/
def sequenceBy (ind : StepLabel → StepLabel → Bool) (c : C) (u : Env) (m : Machine P) : Bool :=
  (stepsFrom c u m).all fun (a, m₁) => (stepsFrom c u m₁).all fun (b, m₂) =>
    a == b || !ind (stepLabelOf m m₁ a) (stepLabelOf m₁ m₂ b) ||
      match stepAt c u m b with
      | some m₁' =>
        match stepAt c u m₁' a with
        | some m₂' =>
          labelAlikeB (stepLabelOf m m₁' b) (stepLabelOf m₁ m₂ b) && labelAlikeB (stepLabelOf m₁' m₂' a) (stepLabelOf m m₁ a) &&
            alikeB m₂ m₂'
        | none => false
      | none => false

def sequenceAt (c : C) (u : Env) (m : Machine P) : Bool := sequenceBy independentB c u m

/-- The corrected definitions fit each other at one machine: of two
independent steps possible there between which the host's termination does not
come (`terminationClear`), each leaves what the other reads in
agreement (`ReadsAgree`), so `FrameRepeats` gives each after the other; and of
two taken one after the other, the second reads alike before the first, and
the first after the second. -/
def readsKeptAt (c : C) (u : Env) (m : Machine P) : Bool :=
  let steps := stepsFrom c u m
  steps.all fun (a, ma) =>
    steps.all (fun (b, mb) =>
      a == b || !terminationClear u m ma mb || !independentB (stepLabelOf m ma a) (stepLabelOf m mb b) ||
        (readsAgreeB u m ma mb b.concerns && readsAgreeB u m mb ma a.concerns)) &&
    (stepsFrom c u ma).all fun (b, m₂) =>
      a == b || !independentB (stepLabelOf m ma a) (stepLabelOf ma m₂ b) ||
        (readsAgreeB u ma m m₂ b.concerns &&
          match stepAt c u m b with
          | some mb => readsAgreeB u m mb ma a.concerns
          | none => false)

/-- Whether some machine of `c` has two independent steps whose labels `p`
admits. -/
def someIndependent (p : StepLabel → StepLabel → Bool) (c : C) (u : Env) (fuel : Nat) : Bool :=
  (statesOf c u fuel).any fun m =>
    let steps := stepsFrom c u m
    steps.any fun (a, ma) => steps.any fun (b, mb) =>
      let x := stepLabelOf m ma a
      let y := stepLabelOf m mb b
      a != b && p x y && independentB x y

/-- `AlikeRespectsSteps` on the alike machines the diamond reaches: each step
of one is a step of the other, with alike labels, to alike machines. -/
def respectsAt (c : C) (u : Env) (m : Machine P) : Bool :=
  let steps := stepsFrom c u m
  steps.all fun (a, ma) => steps.all fun (b, mb) =>
    a == b || !independentB (stepLabelOf m ma a) (stepLabelOf m mb b) ||
      match stepAt c u ma b, stepAt c u mb a with
      | some x, some y =>
        !alikeB x y || (stepsFrom c u x).all fun (s, n) =>
          match stepAt c u y s with
          | some n' => labelAlikeB (stepLabelOf y n' s) (stepLabelOf x n s) && alikeB n n'
          | none => false
      | _, _ => true

/-- The exchange statements at every state of every interleaving of `c`
under `env` with every order open, with `FrameRepeats` one step apart and that
independent steps keep what each other reads. The code need not be safe
(`Fixtures/ExchangeUnsafe.lean` runs the form on code that is not). -/
def exchangesHold (c : C) (env : Env) (fuel : Nat) : Bool :=
  let u := env.unordered
  (statesOf c u fuel).all fun m => diamondAt c u m && sequenceAt c u m && respectsAt c u m &&
    frameRepeatsAt c u m && readsKeptAt c u m

/-- The pairs of independent steps of different sources at one state. -/
def independentPairs (c : C) (u : Env) (fuel : Nat) : Nat :=
  ((statesOf c u fuel).map fun m =>
    let steps := stepsFrom c u m
    (steps.flatMap fun (a, ma) => steps.filter fun (b, mb) =>
      a != b && independentB (stepLabelOf m ma a) (stepLabelOf m mb b)).length).foldl (· + ·) 0

#guard exchangesHold reduction {} 16
#guard exchangesHold reduction takeAll 16
#guard exchangesHold twoClaims {} 16
#guard exchangesHold frozenLastHandle {} 16
#guard exchangesHold closeDuringStatement {} 20
#guard exchangesHold twoHandlesInOne {} 20
#guard exchangesHold (guardOnWord true) {} 20
#guard exchangesHold localWrite takeAll 16
-- `twoHosts` under its members' host outcomes: with `takeAll`'s, which are
-- the unit value, its root's exit reads no code and is stuck, and the
-- statements hold all the same.
#guard !Probe.Determinism.safe twoHosts takeAll.unordered 16
#guard exchangesHold twoHosts takeAll 16
#guard exchangesHold twoHosts { memberOrder with overlap := fun _ _ => true } 16
#guard exchangesHold hostAccumulate takeAll 16
-- The forms compare pairs: each script but the in-order `reduction` has
-- independent steps of two strands at one state, and `FrameRepeats` some
-- machine that agrees with another on a step's reads.
#guard independentPairs reduction (Env.unordered {}) 16 == 0
#guard [independentPairs reduction takeAll.unordered 16, independentPairs twoClaims (Env.unordered {}) 16,
  independentPairs closeDuringStatement (Env.unordered {}) 20,
  independentPairs (guardOnWord true) (Env.unordered {}) 20, independentPairs localWrite takeAll.unordered 16,
  independentPairs twoHosts (Env.unordered { memberOrder with overlap := fun _ _ => true }) 16].all (· != 0)
#guard repeatPairs localWrite takeAll.unordered 16 != 0
-- A guard that reads a word again after a claim makes no event: the claim and
-- the step that reads the word again are not independent, and the step that
-- reads it again is one `independentB` sees.
#guard (statesOf (guardOnWord true) (Env.unordered {}) 20).any fun m =>
  (stepsFrom (guardOnWord true) (Env.unordered {}) m).any fun (s, m') =>
    (stepLabelOf m m' s).guard.isSome && (stepEvents m m').isEmpty

/-- Whether the step from `m` to `m'` ends a handle of object `o`. -/
def endsHandle (m m' : Machine P) (o : ObjId) : Bool :=
  (stepEvents m m').any (·.kind == .handleEnd o)

-- The ends of two handles of one object by two strands do not exchange: the
-- strand that ends the last one owes the end of life, so the two orders reach
-- machines that are not alike. `StepLabel.Independent` makes two steps that
-- name one object dependent unless each only adds a handle, so a
-- rearrangement keeps the relative order of an object's handle ends.
#guard (statesOf frozenLastHandle (Env.unordered {}) 16).any fun m =>
  let u := Env.unordered {}
  let steps := stepsFrom frozenLastHandle u m
  steps.any fun (a, ma) => steps.any fun (b, mb) =>
    a != b && endsHandle m ma firstObject && endsHandle m mb firstObject &&
      match stepAt frozenLastHandle u ma b, stepAt frozenLastHandle u mb a with
      | some x, some y => !alikeB x y
      | _, _ => false

/-- Every execution from `m` under `u` within `fuel` steps, each with its
schedule. -/
def schedules (c : C) (u : Env) : Nat → Machine P → List (List StepSource × Machine P)
  | 0, m => [([], m)]
  | n + 1, m =>
    ([], m) :: (stepsFrom c u m).flatMap fun (s, m') => (schedules c u n m').map fun (w, x) => (s :: w, x)

/-- `OrdersReadBack` over the executions of `c` with every order open within
`fuel` steps: each one's schedule, under the inputs whose orders its trace
reads back followed by an entry no step takes, reaches the same machine. -/
def readBackHolds (c : C) (env : Env) (fuel : Nat) : Bool :=
  (schedules c env.unordered fuel (Machine.start c)).all fun (w, m) =>
    match afterSources c (env.readBack m.trace.toList { hostOrder := [[9]], firstEnd := [[9]] }) w with
    | some m' => Probe.Determinism.same m m'
    | none => false

#guard readBackHolds twoClaims {} 12
#guard readBackHolds twoHosts { memberOrder with overlap := fun _ _ => true } 12
#guard readBackHolds hostAccumulate takeAll 12
#guard readBackHolds (guardOnWord true) {} 14
#guard readBackHolds frozenLastHandle {} 12

/-! ## The three pieces of the simulation -/

/-- Every execution from `m` under `env` within `fuel` steps each step of
which is of a source `ok` admits at the machine it is taken from, with its
schedule. -/
def pathsBy (c : C) (env : Env) (ok : Machine P → StepSource → Bool) :
    Nat → Machine P → List (List StepSource × Machine P)
  | 0, m => [([], m)]
  | n + 1, m =>
    ([], m) :: ((stepsFrom c env m).filter fun (s, _) => ok m s).flatMap fun (s, m') =>
      (pathsBy c env ok n m').map fun (w, x) => (s :: w, x)

/-- A source's step is a serial one: the strand it concerns executes for no
member of a taken site an earlier member of which has not completed. -/
def serialOk (m : Machine P) (s : StepSource) : Bool := !afterIncompleteB m (m.originOf s.concerns)

/-- A source's step is a late one, read at `last`. -/
def lateOk (last m : Machine P) (s : StepSource) : Bool := afterIncompleteB last (m.originOf s.concerns)

/-- `NoSerialStep` decided. -/
def noSerialStepB (c : C) (env : Env) (last m₁ : Machine P) : Bool :=
  (Probe.Determinism.sources m₁).all fun s =>
    afterIncompleteB last (m₁.originOf s.concerns) || (stepAt c env m₁ s).isNone

/-- `Machine.OwesNothing` decided. -/
def owesNothingB (m : Machine P) : Bool := m.strands.all (·.pending.isEmpty)

/-- `Machine.Settled` decided. -/
def settledB (m : Machine P) : Bool := membersCompleteTest m && sitesJoinedB m && owesNothingB m

/-- Whether the execution that reached `m` ended or left no strand owing a
step: where its end is compared with an execution's that overlaps nothing
(`NonCompletingIteration`). -/
def endsComparedB (m : Machine P) : Bool := m.ended.isSome || owesNothingB m

/-- What `Rearranged` compares at every machine: the end, the state of every
shared object, and the objects a statement holds. -/
def alwaysMatchesB (m n : Machine P) : Bool :=
  heldSame m.ended n.ended &&
    ((m.objects ++ n.objects).map (·.1)).all (fun o =>
      heldSame (m.store.root? (.state o)) (n.store.root? (.state o))) &&
    ((m.strands ++ n.strands).flatMap (·.holding)).all fun o =>
      m.strands.any (·.holding.contains o) == n.strands.any (·.holding.contains o)

/-- What `m₂`, which compares with `m` at every machine, keeps of it beside
that: the members of `m` are members (`Rearranged.members`), and each end of a
handle of a shared object in its trace is one in `m`'s of the same origin
(`Rearranged.handleEnds`). -/
def sourcesKeptB (m m₂ : Machine P) : Bool :=
  m.members.all (m₂.members.contains ·) &&
    m₂.trace.toList.all fun e =>
      match e.kind with
      | .handleEnd o => (m₂.obj? o).any (·.kind != .shared) ||
          m.trace.toList.any fun e' => e'.kind == e.kind && e'.origin == e.origin
      | _ => true

/-- `Machine.Matches` decided. -/
def matchesB (m n : Machine P) : Bool :=
  alwaysMatchesB m n && sameStoreTest m.store n.store && settledB m == settledB n &&
    m.members.all (n.members.contains ·) && n.members.all (m.members.contains ·) &&
    ((m.strands ++ n.strands).map (·.id)).all fun s =>
      (m.strand? s).map (·.completed) == (n.strand? s).map (·.completed)

/-- Whether `target` is reached from `l` by exchanging adjacent entries that
`ok` relates (`Swaps`), `ok` being symmetric and relating no entry to an
equal one: each entry of `target` in turn moves from its first place in what
is left past the entries before it. -/
def swapsTo (ok : StrandId → StrandId → Bool) (l : List StrandId) : List StrandId → Bool
  | [] => l.isEmpty
  | x :: target =>
    match l.findIdx? (· == x) with
    | some i => (l.take i).all (ok x ·) && swapsTo ok (l.eraseIdx i) target
    | none => false

/-- `HostOrderAdmits m h₀ h` decided, `target` being `h₀` as the history
shows it: two events of one origin never exchange. -/
def admitsTo (m : Machine P) (h : List Event) : List (StrandId × EvKind) → Bool
  | [] => h.isEmpty
  | t :: target =>
    match h.findIdx? (·.proj == t) with
    | some i =>
      (match h[i]? with
       | some x => (h.take i).all fun e => exchangeableB m x.origin e.origin && !hostConflictB x.kind e.kind
       | none => false) && admitsTo m (h.eraseIdx i) target
    | none => false

/-- `MemberReordering m env env'` decided for the objects of `m`; `env'`
keeps `env`'s outcomes, inputs and trusted base by construction. -/
def reorderingB (m : Machine P) (env env' : Env) : Bool :=
  let ok := exchangeableB m
  swapsTo ok env.inputs.hostOrder env'.inputs.hostOrder &&
    swapsTo ok env.inputs.sharedOrder env'.inputs.sharedOrder &&
    swapsTo ok env.inputs.firstEnd env'.inputs.firstEnd &&
    m.objects.all fun (o, ob) =>
      ob.kind != .shared || swapsTo ok (env.inputs.handleEndOrder o) (env'.inputs.handleEndOrder o)

/-- The environment a rearrangement of the execution that reached `m` under
`env` runs under: orders that begin with the effects of the events `made`,
the serial part's and then the late steps', followed by the entries of
`env`'s orders that `m` did not use. -/
def rearrangedEnv (env : Env) (m : Machine P) (made : List Event) : Env :=
  env.readBack made
    { hostOrder := env.inputs.hostOrder.drop m.hostDone,
      sharedOrder := env.inputs.sharedOrder.drop m.shared,
      firstEnd := env.inputs.firstEnd.drop m.ends,
      handleEndOrder := fun o => (env.inputs.handleEndOrder o).drop (((m.obj? o).map (·.ended)).getD 0) }

/-- What `LateAside` says of a step that ends the execution, from `u₁` to
`m₁` without the late steps and from `u₂` to `m₂` after them: it ends both
alike, with like events. -/
def endsAlikeB (u₁ m₁ u₂ m₂ : Machine P) : Bool :=
  heldSame m₂.ended m₁.ended && eventsAlikeB (stepEvents u₂ m₂) (stepEvents u₁ m₁)

/-- The rearrangements piece 2 asks for of the execution of `c` that reached
`m` under `env`: a serial execution to `m₁` with every order open, and late
steps beside it to `m₂` (`LateAside`) that compares with `m` as `Rearranged`
says and to which `m`'s history comes (`sourcesKeptB` too). Where `m` ended,
the late steps are taken before the last step of the serial execution, from a
machine a path from the start reaches, and that step ends it alike without them
(`endsAlikeB`); elsewhere after it, until none is left. Each is given with the environment it reads
back or `env` itself, whose orders an execution they block may need whole, the
serial schedule, and the host events of the late steps. -/
def rearrangements (c : C) (env : Env) (m : Machine P) (fuel : Nat) :
    List (Env × List StepSource × Machine P × List Event × Machine P) :=
  let u := env.unordered
  let given := fun (w₁ : List StepSource) (m₁ : Machine P) (late : List Event) (m₂ : Machine P) =>
    if alwaysMatchesB m₂ m && sourcesKeptB m m₂ && (!owesNothingB m || matchesB m₂ m) &&
        admitsTo m (history m.trace) ((history m₂.trace).map Event.proj) then
      [(rearrangedEnv env m (m₁.trace.toList ++ late), w₁, m₁, late.filter Event.host, m₂),
       (env, w₁, m₁, late.filter Event.host, m₂)]
    else []
  let made := fun (u₁ u₂ : Machine P) => u₂.trace.toList.drop u₁.trace.size
  let serials := pathsBy c u serialOk fuel (Machine.start c)
  if m.ended.isSome then
    serials.flatMap fun (w, u₁) =>
      (stepsFrom c u u₁).flatMap fun (s, m₁) =>
        if m₁.ended.isSome && serialOk u₁ s then
          (pathsBy c u (lateOk m) fuel u₁).flatMap fun (_, u₂) =>
            match stepAt c u u₂ s with
            | some m₂ =>
              if endsAlikeB u₁ m₁ u₂ m₂ then
                given (w ++ [s]) m₁ (made u₁ u₂) m₂
              else []
            | none => []
        else []
  else
    serials.flatMap fun (w, m₁) =>
      ((pathsBy c u (lateOk m) fuel m₁).filter fun (_, m₂) =>
          (Probe.Determinism.sources m₂).all fun s => !lateOk m m₂ s || (stepAt c u m₂ s).isNone).flatMap
        fun (_, m₂) => given w m₁ (made m₁ m₂) m₂

/-- Whether origin `o`'s object is one no late step touched (`UntouchedLate`). -/
def untouchedLateB (m : Machine P) (o : ObjId) : Bool :=
  m.strands.all (!·.holding.contains o) && !afterIncompleteB m o.1 &&
    m.trace.toList.all fun e => e.kind != .handleEnd o || !afterIncompleteB m e.origin

/-- `Merge l r out` decided for some `r` each entry of which `ok` admits. -/
def mergesB (ok : Event → Bool) : List Event → List Event → Bool
  | l, [] => l.isEmpty
  | [], e :: out => ok e && mergesB ok [] out
  | a :: l, e :: out => (a == e && mergesB ok l out) || (ok e && mergesB ok (a :: l) out)

/-- Piece 3 (`LateStepsLeave`) for one rearrangement. -/
def lateLeaveB (m m₁ m₂ : Machine P) : Bool :=
  heldSame m₂.ended m₁.ended &&
    ((m.objects ++ m₁.objects).map (·.1)).all (fun o =>
      !untouchedLateB m o || heldSame (m₂.store.root? (.state o)) (m₁.store.root? (.state o))) &&
    ((m₁.strands ++ m₂.strands).flatMap (·.holding)).all (fun o =>
      m₁.strands.any (·.holding.contains o) == m₂.strands.any (·.holding.contains o)) &&
    mergesB (fun e => afterIncompleteB m e.origin) (history m₁.trace) (history m₂.trace)

/-- Every machine of an execution under `env` that overlaps nothing, within
`fuel` steps. -/
def inOrderMachines (c : C) (env : Env) (fuel : Nat) : List (Machine P) :=
  (pathsBy c env.inOrder (fun _ _ => true) fuel (Machine.start c)).map (·.2)

/-- Piece 1 (b) (`SerialMatchesInOrder`) for one serial execution under
`env'`, whose last machine is `m₁`, among the machines `ins` of those that
overlap nothing. -/
def serialMatchB (c : C) (env' : Env) (ins : List (Machine P)) (m₁ : Machine P) : Bool :=
  ins.any fun m' =>
    (history m₁.trace).map Event.proj == (history m'.trace).map Event.proj && heldSame m'.ended m₁.ended &&
      (!noSerialStepB c env' m₁ m₁ ||
        (Probe.Determinism.isFinal c env'.inOrder m' &&
          ((m₁.objects ++ m'.objects).map (·.1)).all (fun o =>
            m₁.strands.any (·.holding.contains o) ||
              heldSame (m'.store.root? (.state o)) (m₁.store.root? (.state o))) &&
          (!settledB m₁ || sameStoreTest m₁.store m'.store)))

/-- Piece 1 (b) over every serial execution of `c` under `env` within `fuel`
steps, of which one at least has no serial step left. -/
def serialsMatched (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  let ins := inOrderMachines c env fuel
  let serials := (pathsBy c env serialOk fuel (Machine.start c)).map (·.2)
  serials.any (fun m => noSerialStepB c env m m) && serials.all (serialMatchB c env ins)

/-- Whether piece 2 (`TakenReordersToSerial`) admits a rearrangement at `m`:
its environment reorders only taken members' places, its serial schedule runs
under that environment to the machine found, and after its serial part no
strand that is not late has a step where `m` is final and ended or owes
nothing. -/
def reorderingAdmitsB (c : C) (env : Env) (m : Machine P) :
    Env × List StepSource × Machine P × List Event × Machine P → Bool
  | (env', w₁, m₁, _, _) =>
    reorderingB m env env' &&
      (afterSources c env' w₁).map (Probe.Determinism.same · m₁) == some true &&
      (!Probe.Determinism.isFinal c env m || !endsComparedB m || noSerialStepB c env' m₁ m₁)

/-- The rearrangements that piece 2 admits at `m`. -/
def reorderingsAt (c : C) (env : Env) (m : Machine P) (fuel : Nat) :
    List (Env × List StepSource × Machine P × List Event × Machine P) :=
  (rearrangements c env m fuel).filter (reorderingAdmitsB c env m)

/-- Piece 2 at `m`, with pieces 1 (b) and 3 for the rearrangement it gives.
Admission is tested with the pieces, so that no rearrangement after the first
that holds is tested (`piecesAt_eq`). -/
def piecesAt (c : C) (env : Env) (m : Machine P) (fuel : Nat) : Bool :=
  (rearrangements c env m fuel).any fun x =>
    reorderingAdmitsB c env m x &&
      (lateLeaveB m x.2.2.1 x.2.2.2.2 &&
        serialMatchB c x.1 (inOrderMachines c x.1 fuel) x.2.2.1)

/-- `piecesAt` asks for an admitted rearrangement of which pieces 1 (b) and 3
hold. -/
theorem piecesAt_eq (c : C) (env : Env) (m : Machine P) (fuel : Nat) :
    piecesAt c env m fuel =
      (reorderingsAt c env m fuel).any fun (env', _, m₁, _, m₂) =>
        lateLeaveB m m₁ m₂ && serialMatchB c env' (inOrderMachines c env' fuel) m₁ :=
  (List.any_filter ..).symm

/-- The conclusions of the three simulation statements at a final `m` of
the permitted choice under `env`: an environment that reorders only taken
members' places, and an execution that overlaps nothing under it whose
history, followed by late host effects, comes to `m`'s; where `m` ended or no
strand owes a step, a final one with `m`'s end, and with the same store where
`m` is settled or the same state of every object no late step touched where
it is not. -/
def simulationAt (c : C) (env : Env) (m : Machine P) (fuel : Nat) : Bool :=
  (rearrangements c env m fuel).any fun (env', _, _, late, _) =>
    reorderingB m env env' && late.all (fun e => afterIncompleteB m e.origin) &&
      (pathsBy c env'.inOrder (fun _ _ => true) fuel (Machine.start c)).any fun (_, m') =>
        admitsTo m (history m.trace) ((history m'.trace ++ late).map Event.proj) &&
          (!endsComparedB m ||
            (Probe.Determinism.isFinal c env'.inOrder m' && heldSame m'.ended m.ended &&
              if settledB m then sameStoreTest m.store m'.store
              else (m.objects.map (·.1)).all fun o =>
                !untouchedLateB m o || heldSame (m'.store.root? (.state o)) (m.store.root? (.state o))))

/-- No strand of a machine `c` reaches under `env` is stuck. -/
def neverStuck (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all fun m => m.strands.all fun st => !stuckB c env m st.id

/-- The members' facts of `ChoiceFaithful` a machine decides, at every machine
of every execution under `env` and of every one that overlaps nothing. -/
def factsHoldB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  premisesHold J S c env && premisesHold J S c env.inOrder

/-- The premises of `ChoiceFaithful` a machine decides, at the same machines. -/
def choiceHoldsB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  factsHoldB J S c env && neverStuck c env && neverStuck c env.inOrder

/-- The premises of `HandlesFaithful` a machine or a step decides, at every
state of every execution under `env` and of every one that overlaps
nothing; `false` when one takes more than 60 steps. -/
def handlesHoldB (c : C) (env : Env) : Bool :=
  [env, env.inOrder].all fun e =>
    let levels := Probe.Determinism.levels c e 61 [Machine.start c]
    (levels.getLast?.getD []).isEmpty && levels.all fun ms => ms.all fun m =>
      frozenHoldsNoSharedAt m && cleanupOwnedAt m &&
        (stepsFrom c e m).all fun (s, m') => membersEndNoOutsideSharedAt m m' s

/-- What the pieces take of a final `m` besides `ChoiceFaithful` and
`HandlesFaithful`: the orders covering `m`, no termination by the host
(`HostTerminated`), and no race. -/
def finalFaithfulB (env : Env) (m : Machine P) : Bool :=
  Probe.Determinism.covers env m && !(m.trace.toList.any fun e => e.kind matches .hostTermination _) &&
    !races m.trace

/-- The premises the pieces take (`TakenFaithful`) at a final `m`. -/
def takenFaithfulB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (m : Machine P) : Bool :=
  finalFaithfulB env m && choiceHoldsB J S c env && handlesHoldB c env

/-- The pieces and the three statements at every final of `c` under `env`
that `finalFaithfulB` admits, of which there is one at least. -/
def piecesConclude (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  match explore c env 80 (Machine.start c) with
  | some ms =>
    let fs := ms.filter (finalFaithfulB env)
    !fs.isEmpty && fs.all fun m => piecesAt c env m fuel && simulationAt c env m fuel
  | none => false

/-- `piecesConclude` where the premises the pieces take hold. -/
def piecesHold (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  choiceHoldsB J S c env && handlesHoldB c env && piecesConclude c env fuel

/-- `piecesConclude` where a member has no defined step, which
`ChoiceFaithful` excludes, and the other premises the pieces take hold. -/
def piecesHoldStuck (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  factsHoldB J S c env && !neverStuck c env && handlesHoldB c env && piecesConclude c env fuel

/-- Piece 1 (a) over the finals of `c` that overlap nothing under `env`: each
whose members all returned is matched by a serial final of `env`'s choice
with the same store, end and history; there is one at least. -/
def inOrderMatched (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  match explore c env.inOrder 80 (Machine.start c) with
  | some ms =>
    let fs := (pathsBy c env serialOk fuel (Machine.start c)).filter fun (_, m') =>
      Probe.Determinism.isFinal c env m'
    let rs := ms.filter membersReturnedB
    !rs.isEmpty && rs.all fun m => fs.any fun (_, m') =>
      sameStoreTest m.store m'.store && heldSame m'.ended m.ended &&
        (history m.trace).map Event.proj == (history m'.trace).map Event.proj
  | none => false

/-- The ends of the root's execution, which are host effects, in the orders;
every site taken. -/
def endsCovered : Env := { inputs := { hostOrder := [[]], firstEnd := [[]] }, overlap := fun _ _ => true }

/-- `hostAccumulate`'s host effects with the second member's first, and the
end. -/
def accumulateCovered : Env :=
  { inputs := { hostOrder := [[1], [0], []], firstEnd := [[]] }, overlap := fun _ _ => true }

/-- `hostBetween`'s order of `betweenTaken`, and the end. -/
def betweenCovered : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[2], [0], [1], []], firstEnd := [[]] },
    overlap := fun _ _ => true }

/-- `lateRelease`'s one end of a handle, by the second member. -/
def releaseCovered : Env :=
  { inputs := { handleEndOrder := fun o => if o == ([], 0) then [[1]] else [] }, overlap := fun _ _ => true }

/-- The sites of `lateRelease`: the second member writes the state of the
object whose last handle it ends, which its view's place `S` stands for. -/
def releaseSites : Sites :=
  { view := fun o n => if o.isEmpty && n == 0 then .run [{ accesses := [] }, { accesses := [wr ["S"]] }] else .run [],
    place := fun _ _ _ q => if q == ["S"] then some ⟨.state ([], 0), []⟩ else rootPlace q }

#guard piecesHold pathJudges (oneSite ownParts) localWrite endsCovered
#guard piecesHold pathJudges (oneSite reductionViews) reduction endsCovered
#guard piecesHold pathJudges (oneSite ownParts) twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard piecesHold pathJudges (oneSite ownParts) twoHosts { memberOrderCovered with overlap := fun _ _ => true }
#guard piecesHold (pathJudges (identities := ["add"])) (oneSite hostAccumulateViews) hostAccumulate
  accumulateCovered
#guard piecesHold pathJudges (oneSite hostBetweenViews) hostBetween betweenCovered
-- A member with no defined step, which `ChoiceFaithful` excludes and the
-- members' facts do not: the pieces hold there as well.
#guard piecesHoldStuck pathJudges (oneSite [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]) stuckMember takeAll
-- `lateRelease` has such a member too, and hands its second member the one
-- handle of a shared object, an overlap the permission is to refuse
-- (`MembersEndNoOutsideShared`). The pieces speak of neither. Their
-- conclusions hold of it all the same.
#guard factsHoldB pathJudges releaseSites lateRelease releaseCovered && !neverStuck lateRelease releaseCovered
#guard piecesConclude lateRelease releaseCovered
#guard !handlesHoldB lateRelease releaseCovered

-- `memberEnds` meets no premise the pieces take: its second member's end of
-- the execution is a waiting step its view does not allow.
#guard (explore memberEnds takeAll 80 (Machine.start memberEnds)).map (fun ms =>
    !ms.isEmpty && ms.all fun m =>
      !takenFaithfulB pathJudges (oneSite [{ accesses := [] }, { accesses := [] }]) memberEnds takeAll m) ==
  some true
-- Under `shortOrder` the orders cover no final: the three statements and the
-- pieces take that they do.
#guard (explore twoHosts shortOrder 80 (Machine.start twoHosts)).map (fun ms =>
    ms.all fun m => !takenFaithfulB pathJudges (oneSite ownParts) twoHosts shortOrder m) == some true
-- The two executions the host terminates (`terminatedLocal`,
-- `terminatedHosts`): at every final of the second the conclusions of the
-- three statements fail. At the finals of the first whose members all
-- completed they hold, since the stores are compared only past the site's join
-- (`Machine.Settled`). The premise the corrected statements and pieces take, that the host
-- has not terminated the execution, excludes every final of both.
#guard (explore localWrite terminatedLocal 80 (Machine.start localWrite)).map (fun ms =>
    ms.any membersCompleteTest && ms.all fun m =>
      !membersCompleteTest m || simulationAt localWrite terminatedLocal m 40) == some true
#guard (explore twoHosts terminatedHosts 80 (Machine.start twoHosts)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => !simulationAt twoHosts terminatedHosts m 40) == some true
#guard [(localWrite, terminatedLocal), (twoHosts, terminatedHosts)].all fun (c, env) =>
  (explore c env 80 (Machine.start c)).map (fun ms =>
    !ms.isEmpty && ms.all fun m => !takenFaithfulB pathJudges (oneSite ownParts) c env m) == some true

-- Piece 1 (b) at every serial execution, not only at those that rearrange a
-- final one.
#guard serialsMatched localWrite endsCovered
#guard serialsMatched reduction endsCovered
#guard serialsMatched twoHosts { memberOrderCovered with overlap := fun _ _ => true }
#guard serialsMatched stuckMember takeAll

#guard inOrderMatched localWrite endsCovered
#guard inOrderMatched reduction endsCovered
#guard inOrderMatched twoHosts { memberOrderCovered with overlap := fun _ _ => true }
#guard inOrderMatched hostAccumulate { hostsInOrder with overlap := fun _ _ => true }

/-! ### One level of nesting at a time

The choice that takes the sites `env` takes at origins of length less than
`L`. The choices at `L + 1` and `L` differ only at sites that origins of length
`L` reach, whose members reach the sites inside them at longer origins, so each
member they differ on overlaps nothing inside. -/

/-- Piece 1 between two levels, both ways: each serial execution at `L + 1` has
a serial one at `L` with the same end and history, which has no serial step
left where the first has none and then holds the same store where it is settled
(`Machine.Settled`); and each serial final at `L` whose members all returned has a serial
final at `L + 1` with the same end, history and store. -/
def levelMatched (c : C) (env : Env) (L : Nat) (fuel : Nat := 60) : Bool :=
  let hi := Env.below env (L + 1)
  let lo := Env.below env L
  let his := (pathsBy c hi serialOk fuel (Machine.start c)).map (·.2)
  let los := (pathsBy c lo serialOk fuel (Machine.start c)).map (·.2)
  let shows := fun (m n : Machine P) =>
    heldSame m.ended n.ended && (history m.trace).map Event.proj == (history n.trace).map Event.proj
  let final := fun (e : Env) (m : Machine P) => Probe.Determinism.isFinal c e m
  his.any (fun m => noSerialStepB c hi m m) &&
    his.all (fun m => los.any fun n => shows m n &&
      (!noSerialStepB c hi m m || (noSerialStepB c lo n n &&
        (!settledB m || sameStoreTest m.store n.store)))) &&
    (los.filter fun n => final lo n && membersReturnedB n).all fun n =>
      his.any fun m => final hi m && shows m n && sameStoreTest m.store n.store

/-- Whether the sites taken by the execution `run` gives have members at both
levels of nesting. -/
def takesBothLevels (c : C) (env : Env) : Bool :=
  let ms := (machineOf (run c env)).members.filter (·.2.taken)
  ms.any (·.2.origin.length == 0) && ms.any (·.2.origin.length == 1)

#guard takesBothLevels nestedAccumulation endsCovered
#guard takesBothLevels nested endsCovered
-- Level 2 takes every site here, and level 0 takes none.
#guard (explore nestedAccumulation (Env.below endsCovered 2) 120 (Machine.start nestedAccumulation)).map
  (fun ms => (ms.map seen).eraseDups) == some (finals nestedAccumulation endsCovered 120)
#guard (finals nestedAccumulation (Env.below endsCovered 1)).length == 1
#guard finals nestedAccumulation (Env.below endsCovered 0) == finals nestedAccumulation endsCovered.inOrder
-- Each level matches the next, and the premises a machine decides hold at the
-- level between.
#guard levelMatched nestedAccumulation endsCovered 1
#guard levelMatched nestedAccumulation endsCovered 0
#guard levelMatched nested endsCovered 1
#guard levelMatched nested endsCovered 0
#guard premisesHold pathJudges nestedSites nestedAccumulation (Env.below endsCovered 1)
-- There the outer member is taken and the members of the site inside it are
-- not: they accumulate in the outer member's copy, which no view of theirs
-- names, so the cover is asked of taken members only (`CoveredIn`).
#guard (machinesOf nestedAccumulation (Env.below endsCovered 1)).any fun m =>
  m.members.any fun (y, k) => !k.taken && !memberCoveredB nestedSites m y k
#guard levelMatched stuckMember takeAll 0
-- The form detects a level that does not match: the member that names its copy.
#guard !levelMatched copyWrite endsCovered 0
#guard !levelMatched divergentCell firstHost 0

/-- The scope ends of a trace, each with its origin and the roots it names. -/
def scopeEnds (m : Machine P) : List (StrandId × List Root) :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .scopeEnd rs => some (e.origin, rs)
    | _ => none

-- The two choices differ in their scope ends, so piece 1 compares the two
-- executions by their stores, ends and histories and not by every event: in
-- order a member's bindings leave scope at its return, in an event of the
-- member's origin; taken, they leave at the join, in an event of the
-- starter's.
#guard (explore localWrite {} 80 (Machine.start localWrite)).map (fun ms => !ms.isEmpty && ms.all fun m =>
    (scopeEnds m).any (·.1 == [0]) && (scopeEnds m).any (·.1 == [1])) == some true
#guard (explore localWrite takeAll 80 (Machine.start localWrite)).map (fun ms => !ms.isEmpty && ms.all fun m =>
    !(scopeEnds m).isEmpty && (scopeEnds m).all (·.1 == [])) == some true

/-! ## A taken member's steps are defined -/

/-- The machines strand `y` passes through run alone from `m` within `fuel`
steps. -/
def alone (c : C) (env : Env) (y : StrandId) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    m :: match stepBy c env m y with
      | some m' => alone c env y n m'
      | none => []

/-- Run only the launched member, with all orders open and all inner sites
in order. Inspect each successful solo row and every enclosing taken view. -/
def obligationsSoundB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  let solo := env.solo
  (machinesOf c env fuel).all fun m₀ => (stepsFrom c env m₀).all fun (_, m₀') =>
    (m₀'.members.filter fun x => x.2.taken && !m₀.members.contains x).all fun (y, k) =>
      J.obligations ((S.view k.origin k.site).member k.index) != .proved ||
        (alone c solo y 30 m₀').all fun m₁ =>
          !stuckB c solo m₁ y && (m₁.strand? y).any (soloLocations c solo m₁) &&
            m₁.members.all fun (z, l) => !l.taken || !z.isPrefixOf y || memberCoveredB S m₁ z l

/-- Test the conclusion under the isolated obligations alone. The site,
ownership and contribution premises are checked separately. -/
def takenMembersDefined (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  !obligationsSoundB J S c env fuel ||
    (machinesOf c env fuel).all fun m => m.members.all fun (y, k) => !k.taken || !stuckB c env m y

#guard obligationsSoundB pathJudges (oneSite ownParts) localWrite takeAll
#guard takenMembersDefined pathJudges (oneSite ownParts) localWrite takeAll
#guard obligationsSoundB pathJudges (oneSite reductionViews) reduction takeAll
#guard takenMembersDefined pathJudges (oneSite reductionViews) reduction takeAll
#guard obligationsSoundB pathJudges (oneSite ownParts) twoHosts { memberOrder with overlap := fun _ _ => true }
#guard takenMembersDefined pathJudges (oneSite ownParts) twoHosts { memberOrder with overlap := fun _ _ => true }

/-! ### A taken member's position

`MemberPrefixesMatch` (#1035) gives each taken member that has not completed
a position: a machine of its run alone from its start with its strand's
frames and counts (`MemberPosition`), at which, by `MemberPlacesStable`
(#1032), every place its next isolated step needs holds what the actual
machine holds. `membersMatched` decides that at every machine of every
execution, at the places `needsOf` samples. A member waiting at a site of its
own falls under `MemberWaiting`'s branch, which it does not decide. -/

/-- Every execution from `m` within `fuel` steps, as the machines it passes,
first to last; each prefix of one is one of them. -/
def runsFrom (c : C) (env : Env) : Nat → Machine P → List (List (Machine P))
  | 0, m => [[m]]
  | n + 1, m => [m] :: ((stepsFrom c env m).flatMap fun (_, m') => (runsFrom c env n m').map (m :: ·))

/-- The machine after the step of a run that made `(y, k)` a member. -/
def startOf (y : StrandId) (k : MemberKey) : List (Machine P) → Option (Machine P)
  | a :: rest =>
    match rest with
    | b :: _ => if !a.members.contains (y, k) && b.members.contains (y, k) then some b else startOf y k rest
    | [] => none
  | [] => none

/-- Whether a strand waits at the join of a site of its own. -/
def joiningMode : Mode P → Bool
  | .joining _ _ _ => true
  | _ => false

/-- The places member `y`, as strand `t` of the machine `n` of its run
alone, needs for its next step (`MemberNeeds`), sampled: every binding of
its current frame's activation that either store names, and each place its
next isolated step accesses with the places `placesOf` samples under it;
none when it has no next isolated step. -/
def needsOf (c : C) (env : Env) (m n : Machine P) (y : StrandId) (t : Strand P) : Option (List Place) :=
  let bindings := match t.frames with
    | f :: _ => (m.store.roots ++ n.store.roots).filterMap fun (r, _) =>
        match r with
        | .binding a name => if a == f.act then some (Place.binding a name) else none
        | _ => none
    | [] => []
  (stepBy c env.solo n y).map fun n' =>
    let accessed := (stepEvents n n').filterMap fun e =>
      match e.kind with
      | .access a => some a.place
      | _ => none
    bindings ++ accessed ++ (placesOf n n').filter fun q => accessed.any (·.covers q)

/-- A position of member `y` at `m` (`MemberPosition`), started at `start`:
some machine of its run alone from `start` holds its strand with the same
frames and redirections and the same counts of its origins, and, where
`places`, holds what `m` holds, and whether it exists, at every place
`needsOf` samples. A member that has completed or waits at a join of its own
passes. -/
def positionAt (places : Bool) (c : C) (env : Env) (m start : Machine P) (y : StrandId) : Bool :=
  match m.strand? y with
  | none => false
  | some st =>
    st.completed || joiningMode st.mode || (alone c env.solo y 30 start).any fun n =>
      match n.strand? y with
      | some t =>
        Probe.Determinism.listSame Probe.Determinism.frameSame st.frames t.frames &&
          st.completed == t.completed && Probe.Determinism.listSame Probe.Determinism.redirectSame st.redirect t.redirect &&
          (m.origins.all fun (o, k) => !y.isPrefixOf o || Probe.Determinism.countsSame k (n.counts o)) &&
          (!places || (needsOf c env m n y t).any fun ps => ps.all fun p =>
            heldSame (m.store.get? p) (n.store.get? p) && m.store.placeExists p == n.store.placeExists p)
      | none => false

/-- Every taken member at the last machine of every execution under `env`
within `fuel` steps that has not ended has a position (`positionAt`) from
the machine its run started it at. -/
def membersMatchedWith (places : Bool) (c : C) (env : Env) (fuel : Nat) : Bool :=
  (runsFrom c env fuel (Machine.start c)).all fun run =>
    match run.getLast? with
    | some m => m.ended.isSome || m.members.all fun (y, k) =>
        !k.taken ||
          match startOf y k run with
          | some start => positionAt places c env m start y
          | none => false
    | none => true

/-- `MemberPrefixesMatch` with `MemberPlacesStable`'s agreement, decided. -/
def membersMatched (c : C) (env : Env) (fuel : Nat) : Bool := membersMatchedWith true c env fuel

/-- The number of pairs of an execution and a taken member running at its
last machine that `membersMatched` compares. -/
def matchedPairs (c : C) (env : Env) (fuel : Nat) : Nat :=
  ((runsFrom c env fuel (Machine.start c)).map fun run =>
    match run.getLast? with
    | some m =>
      if m.ended.isSome then 0
      else (m.members.filter fun (y, k) =>
        k.taken && (m.strand? y).any fun st => !st.completed && !joiningMode st.mode).length
    | none => 0).foldl (· + ·) 0

#guard membersMatched localWrite takeAll 16
#guard matchedPairs localWrite takeAll 16 != 0
#guard membersMatched reduction takeAll 16
#guard matchedPairs reduction takeAll 16 != 0

-- `twoWriters`: once one member has written `C`, the other's run alone from
-- its start has `C` as it was at the site, so no machine of it holds what the
-- actual machine holds at the place its next step writes; a machine with the
-- member's strand, frames and counts exists at every machine, so the false
-- comes from the places.
#guard !membersMatched twoWriters takeAll 12
#guard membersMatchedWith false twoWriters takeAll 12
-- `stuckMember`: its first member has no next isolated step.
#guard !membersMatched stuckMember takeAll 12
#guard membersMatchedWith false stuckMember takeAll 12

/-- The views of `lateStuck`'s site: the second member reads storage of its
own. -/
def lateStuckViews : List (Member Path') :=
  [{ accesses := [] }, { accesses := [{ use := .read, place := some ["own", "missing"], own := true }] }]

/-- Judges that do not prove the obligations of a member that reads
`missing`. -/
def missingUnproved : Judges Path' :=
  pathJudges (unproved := fun m => m.accesses.any (·.place == some ["own", "missing"]))

-- `lateStuck`: the second member, run alone from the site, is stuck at once,
-- so judges that prove its obligations are not sound, and in an execution of
-- the taken choice it is stuck while the first runs on. Judges that are sound
-- for it do not prove its obligations, and the amended PAR-1 then permits no
-- site of it, so the taken choice is not permitted.
#guard !obligationsSoundB pathJudges (oneSite lateStuckViews) lateStuck takeAll 4
#guard (machinesOf lateStuck takeAll 4).any fun m => m.members.any fun (y, k) => k.taken && stuckB lateStuck takeAll m y
#guard obligationsSoundB missingUnproved (oneSite lateStuckViews) lateStuck takeAll 4
#guard !missingUnproved.runPermits lateStuckViews

/-- The views of `nestedLateStuck`'s first site: the first member reads
storage of its own. -/
def nestedLateStuckViews : List (Member Path') :=
  [{ accesses := [{ use := .read, place := some ["own", "missing"], own := true }] }, { accesses := [] }]

/-- The inner statements both return without accessing storage. -/
def nestedLateSites : Sites :=
  { oneSite nestedLateStuckViews with
    view := fun o _ => if o.isEmpty then .run nestedLateStuckViews
                       else .run [{ accesses := [] }, { accesses := [] }] }

/-- Whether each taken member a step starts, run alone under `env` itself
from the machine after that step, is never stuck: the premise as first
written, which ran a member under the choice that reached it. -/
def aloneUnderChoiceB (c : C) (env : Env) (fuel : Nat) : Bool :=
  (machinesOf c env fuel).all fun m₀ => (stepsFrom c env m₀).all fun (_, m₀') =>
    (m₀'.members.filter fun x => x.2.taken && !m₀.members.contains x).all fun (y, _) =>
      (alone c env y 30 m₀').all fun m₁ => !stuckB c env m₁ y

-- `nestedLateStuck`: run alone under the taken choice, the first member
-- waits at its own site's join, so its step after the join is never run and
-- the premise as first written holds, while in an execution of the taken
-- choice that step is not defined. Run alone overlapping nothing, the member
-- reaches that step, so `ObligationsSound` asks its obligations not to be
-- proved, and the site is then not permitted. Under judges that prove them,
-- the permission and the premises `premisesHold` decides hold of it.
#guard (pathJudges).runPermits nestedLateStuckViews
#guard premisesHold pathJudges nestedLateSites nestedLateStuck takeAll 12
#guard aloneUnderChoiceB nestedLateStuck takeAll 12
#guard (machinesOf nestedLateStuck takeAll 12).any fun m =>
  m.members.any fun (y, k) => k.taken && stuckB nestedLateStuck takeAll m y
#guard !obligationsSoundB pathJudges nestedLateSites nestedLateStuck takeAll 12
#guard obligationsSoundB missingUnproved nestedLateSites nestedLateStuck takeAll 12
#guard !missingUnproved.runPermits nestedLateStuckViews

end Probe.ConcurrencyLemmas
