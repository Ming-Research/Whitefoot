import Whitefoot.CleanupTransfers
import Fixtures.CleanupTransfer

/-!
# The forms `Fixtures/DrainedSteps.lean` decides

The definitions its `#guard`s run, in a module of their own so that they run
compiled: a module's own definitions run interpreted while it is built.
-/

namespace Probe.DrainedSteps

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer

variable {C P Q : Type} [Code C P] [BEq P]

/-! ## The states -/

/-- One of each class of `Machine.Alike`. -/
def distinctAlike (ms : List (Machine P)) : List (Machine P) :=
  ms.foldl (fun acc m => if acc.any (alikeB m) then acc else m :: acc) []

/-- The states every execution from `level` passes through, one of each class
at each length; `none` when one takes more than `fuel` steps. -/
def reachedFrom (c : C) (u : Env) : Nat → List (Machine P) → Option (List (Machine P))
  | _, [] => some []
  | 0, _ => none
  | n + 1, level =>
    (reachedFrom c u n (distinctAlike (level.flatMap fun m => (stepsFrom c u m).map (·.2)))).map (level ++ ·)

/-- The states of `c` with every order open; `[]` when an execution takes
more than 60 steps, which fails every form below. -/
def openStates (c : C) (env : Env) : List (Machine P) :=
  (reachedFrom c env.unordered 60 [Machine.start c]).getD []

/-! ## The premises -/

/-- `MembersEndNoOutsideShared` over the states of `c`. -/
def membersEndNoShared (c : C) (env : Env) : Bool :=
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m => (stepsFrom c env.unordered m).all fun (s, m') =>
    membersEndNoOutsideSharedAt m m' s

/-- `CleanupPremises` over the states of `c`, but of its cleanups only that
the step a strand owes next is defined. -/
def cleanupPremisesAtHeadB (c : C) (env : Env) : Bool :=
  let u := env.unordered
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m =>
    handlesCountedAt m && rowsStayLocalAt c u m && frozenHoldsNoSharedAt m &&
      (m.ended.isSome || m.strands.all fun st =>
        !m.cleansNext st.id || (stepAt c u m (.strand st.id)).isSome) &&
      (!Probe.Determinism.isFinal c u m || !races m.trace)

/-- `CleanupPremises` over the states of `c`, with the owed cleanup steps
defined, as they are where it holds (`CleanupPremises.defined`). -/
def cleanupPremisesB (c : C) (env : Env) : Bool :=
  cleanupPremisesAtHeadB c env && (openStates c env).all cleanupOwnedAt

/-- The premises a site's views give, over the states of `c`. -/
def viewsHold (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m => sitesAtChoice env J S c m && firstFrameChecks S c m && coveredInB S m

/-! ## The comparisons -/

/-- Two optional strands are the same but for their counts of steps. -/
def untimedSame (a b : Option (Strand P)) : Bool :=
  strandOptSame (a.map Strand.untimed) (b.map Strand.untimed)

/-- `Machine.AlikeButCleanup` decided; a walk is compared as `alikeB` compares
it. -/
def alikeButCleanupB (m n : Machine P) : Bool :=
  let ks := m.cleanupEvents
  let ks' := n.cleanupEvents
  sameStoreTest m.store n.store &&
    m.store.acts.all (n.store.acts.contains ·) && n.store.acts.all (m.store.acts.contains ·) &&
    m.endedBindings.all (n.endedBindings.contains ·) && n.endedBindings.all (m.endedBindings.contains ·) &&
    ((m.objects ++ n.objects).map (·.1)).all (fun o => m.obj? o == n.obj? o) &&
    ((m.walks ++ n.walks).map (·.1)).all (fun o => (m.walk? o).isSome == (n.walk? o).isSome) &&
    ((m.strands ++ n.strands).map (·.id)).all (fun s => untimedSame (m.strand? s) (n.strand? s)) &&
    ((m.origins ++ n.origins).map (·.1)).all (fun o =>
      Probe.Determinism.countsSame (m.counts o) (n.counts o)) &&
    m.members.all (n.members.contains ·) && n.members.all (m.members.contains ·) &&
    m.record == n.record && heldSame m.ended n.ended &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    ((m.trace.toList ++ n.trace.toList).map (·.strand)).all (fun s =>
      eventsAlikeB (m.ownEvents s) (n.ownEvents s)) &&
    (ks ++ ks').all fun k => ks.count k == ks'.count k

/-- `DrainedLabel.Alike` decided. -/
def drainedLabelAlikeB (x y : DrainedLabel) : Bool :=
  labelAlikeB x.toStepLabel y.toStepLabel && x.lastShared == y.lastShared

/-- `DrainedLabel.Apart` without its last clause, on the accesses of one word,
decided; it takes the condition on the last ends of shared objects' handles
when `last`. -/
def placesApartB (last : Bool) (x y : DrainedLabel) : Bool :=
  x.source.concerns != y.source.concerns &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b => !a.overlaps b || (!a.writes && !b.writes)
    | _, _ => true) &&
  x.events.all fun e => y.events.all fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, _), some (o', _) =>
      o != o' || (e.kind.useApart e'.kind &&
        (!last || (!x.lastShared.contains o && !y.lastShared.contains o)))
    | _, _ => true

/-- The last clause of `DrainedLabel.Apart` decided. -/
def wordsApartB (x y : DrainedLabel) : Bool :=
  x.events.all fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b =>
      match a.place.root with
      | .word w => b.place.root != .word w || (!a.claim && !b.claim)
      | _ => true
    | _, _ => true

/-- `DrainedLabel.MayExchange` decided but for the clause on the accesses of
one word; `last` as for `placesApartB`. -/
def placesMayExchangeB (last : Bool) (x y : DrainedLabel) : Bool :=
  placesApartB last x y && sparesB y.toStepLabel x.toStepLabel && sparesB x.toStepLabel y.toStepLabel

/-- `DrainedLabel.MayExchange` decided but for its condition on the last ends
of shared objects' handles, which it takes when `last`. -/
def mayExchangeB (last : Bool) (x y : DrainedLabel) : Bool :=
  placesMayExchangeB last x y && wordsApartB x y

/-- `DrainedLabel.MayPass` decided. -/
def mayPassB (x y : DrainedLabel) : Bool := mayExchangeB true x y.beforeEnd

/-- `Machine.Distinct` decided. -/
def distinctB (m : Machine P) : Bool :=
  (m.store.roots.map (·.1)).Nodup && m.store.acts.Nodup && (m.objects.map (·.1)).Nodup &&
    (m.strands.map (·.id)).Nodup

/-! ## The clauses -/

/-- The step of source `s` from `d` followed by `dr`, which is a drain but in
the guards that show what the forms reject, with its label. The host's
termination is one only where `host`, which no statement has. -/
def steppedFrom (dr : Machine P → Machine P) (c : C) (u : Env) (d : Machine P) (s : StepSource)
    (host : Bool := false) : Option (DrainedLabel × Machine P) :=
  if s == .terminate && !host then none
  else (stepAt c u d s).map fun d' => (drainedLabelOf d d' s, dr d')

/-- The drained step of source `s` from `d`, with its label. -/
def drainedFrom (c : C) (u : Env) (d : Machine P) (s : StepSource) (host : Bool := false) :
    Option (DrainedLabel × Machine P) :=
  steppedFrom Machine.drain c u d s host

/-- The drained steps from `d`. -/
def drainedSteps (c : C) (u : Env) (d : Machine P) (host : Bool := false) : List (DrainedLabel × Machine P) :=
  (Probe.Determinism.sources d).filterMap (drainedFrom c u d · host)

/-- The machine after strand `s`'s cleanup steps from `m`. -/
def cleanedBy (c : C) (u : Env) (s : StrandId) : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    if m.cleansNext s then
      match stepAt c u m (.strand s) with
      | some m' => cleanedBy c u s n m'
      | none => m
    else m

/-- `Machine.QuietTo` decided. -/
def quietB (m m₁ : Machine P) : Bool :=
  history m₁.trace == history m.trace &&
    m.strands.all fun st => (m₁.strand? st.id).map (·.completed) == some st.completed

/-- `CleanupExpands` at one machine, from its own drained form. -/
def expandsAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) : Bool :=
  distinctB (dr m) && ((Probe.Determinism.sources m).filterMap (steppedFrom dr c u (dr m))).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    distinctB d' && quietB m m₁ &&
      match steppedFrom dr c u m₁ l.source with
      | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
      | none => false

/-- `CleanupFinishes` at one machine. -/
def finishesAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := dr m
  !d.strands.all (·.pending.isEmpty) ||
    let m₁ := m.strands.foldl (fun x st => cleanedBy c u st.id 60 x) m
    quietB m m₁ && m₁.strands.all (·.pending.isEmpty) && alikeButCleanupB d m₁

/-- `CleanupProjects` at one machine. -/
def projectsAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) (host : Bool := false) : Bool :=
  let d := dr m
  (stepsFrom c u m).all fun (s, m') =>
    if s == .terminate && !host then true
    else if m.sourceCleans s then alikeButCleanupB d (dr m')
    else
      match steppedFrom dr c u d s host with
      | some (l, d') => drainedLabelAlikeB l (drainedLabelOf m m' s) && alikeButCleanupB (dr m') d'
      | none => false

/-- `DrainedStepsRespect` at two equivalent machines. -/
def drainedRespectsAt (c : C) (u : Env) (d e : Machine P) : Bool :=
  (drainedSteps c u d).all fun (l, d') =>
    match drainedFrom c u e l.source with
    | some (l', e') => drainedLabelAlikeB l' l && distinctB e' && alikeButCleanupB d' e'
    | none => false

/-- `Machine.LeavesShared` decided. -/
def leavesSharedB (d : Machine P) (x y : DrainedLabel) : Bool :=
  d.objects.all fun (o, ob) =>
    ob.kind != .shared || x.endsOf o == 0 || y.endsOf o == 0 || x.endsOf o + y.endsOf o < ob.handles

/-- `DrainedStepsPass` at the drained form of one machine: the host's
termination counts as a step where `host`, and the second clause takes
`Machine.LeavesShared` where `shared`. -/
def passesAt (c : C) (u : Env) (m : Machine P) (host : Bool := false) (shared : Bool := true) : Bool :=
  let d := m.drain
  let answers := fun (x : Machine P) (b : DrainedLabel) (e : Machine P) =>
    match drainedFrom c u x b.source host with
    | some (b', e') => drainedLabelAlikeB b' b && heldSame e'.ended e.ended
    | none => false
  let mayEnd := fun (a b : DrainedLabel) =>
    (List.range ((a.events ++ b.events).countP Event.host)).any fun i => terminatesBy u (d.hostDone + i)
  let steps := drainedSteps c u d host
  steps.all fun (a, d₁) =>
    (drainedSteps c u d₁ host).all (fun (b, e) => !mayPassB a b || answers d b e) &&
    steps.all fun (b, e) =>
      !mayPassB a b || mayEnd a b || (shared && !leavesSharedB d a b) || answers d₁ b e

/-- `DrainedStepsExchange` at the drained form of one machine, for the pairs
of labels `ok` admits and the comparison `alike`, with
`DrainedStepsRespect` at the two machines it reaches. -/
def drainedExchangesAt (ok : DrainedLabel → DrainedLabel → Bool) (alike : Machine P → Machine P → Bool)
    (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := m.drain
  (drainedSteps c u d).all fun (a, d₁) => (drainedSteps c u d₁).all fun (b, d₂) =>
    !ok a b ||
      match drainedFrom c u d b.source with
      | some (b', d₁') =>
        match drainedFrom c u d₁' a.source with
        | some (a', d₂') =>
          drainedLabelAlikeB b' b && drainedLabelAlikeB a' a && alike d₂ d₂' && drainedRespectsAt c u d₂ d₂'
        | none => false
      | none => false

/-- The six clauses of `CleanupTransfers` at every state of `c` that has not
ended, which is a script that meets their premises. No step leaves a state
that has. -/
def cleanupTransfersHold (c : C) (env : Env) : Bool :=
  let u := env.unordered
  cleanupPremisesB c env && (openStates c env).all fun m =>
    m.ended.isSome ||
      (expandsAt Machine.drain c u m && finishesAt Machine.drain c u m && projectsAt Machine.drain c u m &&
        drainedExchangesAt (mayExchangeB true) alikeButCleanupB c u m && passesAt c u m)

/-- Whether some two drained steps of `c` exchange that `ok` tells apart from
independent ones. -/
def exchangesBeyondIndependent (ok : DrainedLabel → DrainedLabel → Bool) (c : C) (env : Env) : Bool :=
  let u := env.unordered
  (openStates c env).any fun m => m.ended.isNone &&
    (drainedSteps c u m.drain).any fun (a, d₁) => (drainedSteps c u d₁).any fun (b, _) =>
      mayExchangeB true a b && ok a b && !independentB a.toStepLabel b.toStepLabel

/-- Two steps that both end a handle of one object. -/
def bothEnd (a b : DrainedLabel) : Bool :=
  a.events.any fun e => b.events.any fun e' =>
    match e.kind, e'.kind with
    | .handleEnd o, .handleEnd o' => o == o'
    | _, _ => false

/-- The premises of the members' views and on shared handles, in every order
of effects. -/
def premisesOf (S : Sites) (c : Script) : Bool :=
  viewsHold pathJudges S c takeAll && membersEndNoShared c takeAll && (openStates c takeAll).all frozenHoldsNoSharedAt

/-- Whether the exchange holds at every state of `c` that has not ended. -/
def exchangeOver (ok : DrainedLabel → DrainedLabel → Bool) (alike : Machine Pt → Machine Pt → Bool)
    (c : Script) (env : Env := takeAll) : Bool :=
  (openStates c env).all fun m => m.ended.isSome || drainedExchangesAt ok alike c env.unordered m

/-! ## The serial order of a taken site's members

`Confluence.Exchanges.rearrange` moves a step only past one that may be taken
in the other order. So the drained steps of an execution are brought to the
order in which each member takes its steps after the members before it, and
the late steps come last, exactly where the order of the steps that may not
exchange leaves room for it. -/

/-- A step of an execution: the strand it concerns, its number among that
strand's steps, and its label. -/
abbrev Taken := StrandId × Nat × DrainedLabel

/-- The drained steps of an execution, last first, with each pair, earlier
first, that may not exchange. -/
structure Ordered where
  last : Machine Pt
  steps : List Taken := []
  kept : List ((StrandId × Nat) × (StrandId × Nat)) := []

/-- `r` with one more step. -/
def Ordered.add (ok : DrainedLabel → DrainedLabel → Bool) (r : Ordered) (l : DrainedLabel)
    (d : Machine Pt) : Ordered :=
  let s := l.source.concerns
  let n := (r.steps.filter (·.1 == s)).length
  { last := d, steps := (s, n, l) :: r.steps,
    kept := (r.steps.filter fun x => !ok x.2.2 l).map (fun x => ((x.1, x.2.1), (s, n))) ++ r.kept }

/-- Two executions took the same steps and keep the same pairs in order, so
exchanges bring one to the other. -/
def Ordered.same (r t : Ordered) : Bool :=
  r.steps.length == t.steps.length && r.kept.length == t.kept.length &&
    r.steps.all (fun x => t.steps.any fun y => x.1 == y.1 && x.2.1 == y.2.1) && r.kept.all t.kept.contains

/-- The executions of drained steps from those of `level`, one of each class
of `Ordered.same`, without the step that ends one, which exchanges with none;
`none` when one takes more than `fuel` steps. -/
def orderedFrom (ok : DrainedLabel → DrainedLabel → Bool) (c : Script) (u : Env) :
    Nat → List Ordered → Option (List Ordered)
  | _, [] => some []
  | 0, _ => none
  | n + 1, level =>
    let next := level.flatMap fun r =>
      ((drainedSteps c u r.last).filter (·.2.ended.isNone)).map fun (l, d) => r.add ok l d
    (orderedFrom ok c u n (next.foldl (fun acc r => if acc.any r.same then acc else r :: acc) [])).map (level ++ ·)

/-- Whether the serial order takes a step of `p` before one of `q` at `m`:
they execute for an earlier and a later member of one taken site, or `q`'s is
late and `p`'s is not. -/
def serialBefore (m : Machine Pt) (p q : StrandId) : Bool :=
  (m.members.any fun (y, k) => k.taken && y.isPrefixOf p && m.members.any fun (z, l) =>
      l.origin == k.origin && l.site == k.site && k.index < l.index && z.isPrefixOf q) ||
    (!afterIncompleteB m p && afterIncompleteB m q)

/-- Whether some order of the steps `left` keeps each pair of `kept` and the
serial order: a step none of the rest must precede is taken off in turn. -/
def sorts (m : Machine Pt) (kept : List ((StrandId × Nat) × (StrandId × Nat))) :
    Nat → List (StrandId × Nat) → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, left =>
    match left.find? fun q => left.all fun p => p == q ||
        (!kept.contains (p, q) && !serialBefore m p.1 q.1) with
    | some q => sorts m kept n (left.filter (· != q))
    | none => false

/-- Every execution of drained steps of `c`, wherever it is cut short, is
brought to the serial order by the exchanges `ok` allows. -/
def serialByExchanges (ok : DrainedLabel → DrainedLabel → Bool) (c : Script) (env : Env := takeAll) : Bool :=
  match orderedFrom ok c env.unordered 60 [{ last := (Machine.start c).drain }] with
  | some rs => rs.all fun r => sorts r.last r.kept (r.steps.length + 1) (r.steps.map fun x => (x.1, x.2.1))
  | none => false

/-- `StepLabel.Independent` as a relation of drained labels. -/
def onlyIndependent (a b : DrainedLabel) : Bool := independentB a.toStepLabel b.toStepLabel

/-- As `mayExchangeB`, where two steps that use one object exchange only when
both of any two of their events that use it add a handle, or both end one. -/
def onlyEnds (a b : DrainedLabel) : Bool :=
  mayExchangeB true a b && a.events.all fun e => b.events.all fun e' =>
    match e.kind, e'.kind with
    | .handleEnd _, .handleEnd _ => true
    | k, k' =>
      match k.objectUse, k'.objectUse with
      | some (o, x), some (o', y) => o != o' || (x && y)
      | _, _ => true

end Probe.DrainedSteps
