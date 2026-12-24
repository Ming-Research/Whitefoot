import Whitefoot.ConcurrencyProof.CleanupMachines
import Fixtures.DrainedStepsMore

/-!
# Cleanups among themselves and beside a step, decided on scripts

The parts of the moved cleanup (`Whitefoot/ConcurrencyProof/CleanupMachines.lean`):
`CleanupsSettle`, `StepBesideCleanup` and `StepsIgnoreSpareHandles`. They speak
of machines some of whose owed cleanups are done, so each form runs at every
machine that cleanups of any strands in any order make of a state that has not
ended, of every execution of a script with every order open; and the first
also at every machine one step after such a one, and at altered ones. The guards at the end show
each form false of a cleanup done wrongly or of a script outside the premises.
-/

namespace Probe.CleanupMachines

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer Probe.DrainedSteps Probe.DrainedStepsMore

/-! ## The machines -/

/-- The machines `Machine.CleanedReaches` gives from those of `level` with
fewer than `fuel` cleanups, one of each class of `Machine.Alike` at each
number of them. -/
def cleanedFrom : Nat → List (Machine Pt) → List (Machine Pt)
  | _, [] => []
  | 0, _ => []
  | n + 1, level =>
    level ++ cleanedFrom n (distinctAlike (level.flatMap fun m =>
      m.strands.filterMap fun st => m.cleanObject st.id))

/-- The machines `Machine.CleanedReaches` gives from `m`: an object is cleaned
up once. -/
def cleanedOf (m : Machine Pt) : List (Machine Pt) := cleanedFrom (m.objects.length + 1) [m]

/-- The states of `c` that have not ended. -/
def liveStates (c : Script) (env : Env) : List (Machine Pt) := (openStates c env).filter (·.ended.isNone)

/-! ## The conditions on a machine -/

/-- `Machine.Cleanable` decided but for its last two clauses. -/
def cleanableButTraceB (n : Machine Pt) : Bool :=
  let queues := n.strands.flatMap (·.pending)
  distinctB n && handlesCountedAt n && frozenHoldsNoSharedAt n && cleanupOwnedAt n &&
    n.objects.all (fun (o, _) => !n.unshared o || queues.countP (n.cleans o) ≤ 1) &&
    n.strands.all fun st => (!st.completed || st.pending.isEmpty) &&
      (List.range st.pending.length).all fun i =>
        match st.pending[i]? with
        | some (.release p _) =>
          match p.root with
          | .frozen o | .word o =>
            n.cleanupObject? p == some o && (st.pending.take i).all (!n.cleanupEntry ·) &&
              (strandEvents n.trace st.id).getLast?.map (·.kind) == some (.endOfLife o false)
          | _ => true
        | _ => true

/-- The last two clauses of `Machine.Cleanable` decided. -/
def traceKeptB (n : Machine Pt) : Bool :=
  n.record && n.trace.all fun e =>
    match e.kind with
    | .endOfLife o _ => (n.obj? o).any (!·.live)
    | _ => true

/-- `Machine.Cleanable` decided. -/
def cleanableB (n : Machine Pt) : Bool := cleanableButTraceB n && traceKeptB n

/-- `MachinesSettle` at one machine but for its clause on two, with `clean`
for one step of a cleanup. -/
def settlesAt (clean : Machine Pt → StrandId → Option (Machine Pt)) (n : Machine Pt) : Bool :=
  let d := n.drain
  let ids := n.strands.map (·.id)
  let head := fun (m : Machine Pt) (s : StrandId) => (m.strand? s).bind (·.pending.head?)
  -- An end of life or a release by what it names; two walks are not compared.
  let named := fun (p : Option Pending) => p.map fun
    | .release p _ => (0, some p, none, none)
    | .endOfLife o r => (1, r, some o, none)
    | .drop a => (2, (none : Option Place), (none : Option ObjId), some a)
  cleanableB n &&
    ids.all (fun s => (clean n s).all fun n₁ => cleanableB n₁ && alikeButCleanupB d n₁.drain) &&
    (cleanedOf n).any (alikeB d) && d.strands.all (fun st => st.pending.all (!d.cleanupEntry ·)) &&
    ids.all fun t => (n.cleanObject t).all fun n₁ => ids.all fun s =>
      n.cleansNext s || (!n₁.cleansNext s && named (head n₁ s) == named (head n s))

/-- The clause of `MachinesSettle` on two equivalent machines, of `ms`. -/
def respectsAmong (ms : List (Machine Pt)) : Bool :=
  ms.all fun n => ms.all fun n' => !alikeButCleanupB n n' || alikeButCleanupB n.drain n'.drain

/-- The clause of `CleanupsSettle` on the end of the cleanups owed next, for
one strand and for all. -/
def endsAt (c : Script) (u : Env) (m : Machine Pt) : Bool :=
  let ids := m.strands.map (·.id)
  ids.all (fun s => !(cleanedBy c u s 60 m).cleansNext s) &&
    let all := ids.foldl (fun x s => cleanedBy c u s 60 x) m
    ids.all fun s => !all.cleansNext s

/-- The steps `StepBesideCleanup` speaks of. -/
def besideSteps (c : Script) (u : Env) (n : Machine Pt) : List (StepSource × Machine Pt) :=
  (stepsFrom c u n).filter fun (s, _) => s != .terminate && !n.sourceCleans s

/-- `CleanupsSettle` at the machines cleaned from the states of `c`, and at
those one step after one of them. -/
def cleanupsSettle (c : Script) (env : Env := takeAll) : Bool :=
  let u := env.unordered
  let ms := liveStates c env
  !ms.isEmpty && ms.all fun m => endsAt c u m && (cleanedOf m).all fun n =>
    settlesAt Machine.cleanAt n &&
      (besideSteps c u n).all fun (_, k) => k.ended.isSome || settlesAt Machine.cleanAt k

/-- The clause of `CleanupsSettle` on two machines, at the machines cleaned
from the states of `c` and one step after one of them. -/
def cleanupsRespect (c : Script) (env : Env := takeAll) : Bool :=
  let u := env.unordered
  let ns := (liveStates c env).flatMap cleanedOf
  respectsAmong (distinctAlike (ns ++ ns.flatMap fun n =>
    ((besideSteps c u n).map (·.2)).filter (·.ended.isNone)))

/-- A step that is no cleanup and one whole cleanup from `n`: the step is
taken before the cleanup exactly when it is taken after it, with labels alike,
to `Machine.Cleanable` machines with equivalent drained forms. The proof of
`StepBesideCleanup` compares the drained forms one cleanup at a time. -/
def besideAt (c : Script) (u : Env) (n : Machine Pt) : Bool :=
  n.strands.all fun t => (n.cleanObject t.id).all fun n₁ =>
    (Probe.Determinism.sources n).all fun s => s == .terminate || n.sourceCleans s ||
      match stepAt c u n s, stepAt c u n₁ s with
      | some k, some k₁ =>
        drainedLabelAlikeB (drainedLabelOf n₁ k₁ s) (drainedLabelOf n k s) && alikeButCleanupB k.drain k₁.drain &&
          (k.ended.isSome || (cleanableB k && cleanableB k₁))
      | none, none => true
      | _, _ => false

/-- `besideAt` at the machines cleaned from the states of `c`. -/
def stepsBeside (c : Script) (env : Env := takeAll) : Bool :=
  let ms := liveStates c env
  !ms.isEmpty && ms.all fun m => (cleanedOf m).all (besideAt c env.unordered)

/-- `StepBesideCleanup` at the states of `c`, for each number of cleanups. -/
def stepsBesideAll (c : Script) (env : Env := takeAll) : Bool :=
  let u := env.unordered
  let ms := liveStates c env
  !ms.isEmpty && ms.all fun m => (cleanedOf m).all fun n =>
    (Probe.Determinism.sources m).all fun s => s == .terminate || m.sourceCleans s ||
      match stepAt c u m s, stepAt c u n s with
      | some m', some n' =>
        drainedLabelAlikeB (drainedLabelOf n n' s) (drainedLabelOf m m' s) && alikeButCleanupB m'.drain n'.drain
      | none, none => true
      | _, _ => false

/-- `StepsIgnoreSpareHandles` at one machine, for one or two more handles of
the objects `inUse` admits. The two machines are compared as `alikeB` compares
them, their strands' records whole. -/
def spareAt (inUse : Machine Pt → ObjId → Bool) (c : Script) (u : Env) (n : Machine Pt) : Bool :=
  let extra := fun (o : ObjId) => 1 + o.2 % 2
  let ok := inUse n
  (stepsFrom c u n).all fun (s, k) =>
    match stepAt c u (n.withSpare ok extra) s with
    | some k' => alikeB k' ((k.withSpare ok extra).withoutEnds fun o => ok o && extra o != 0)
    | none => false

/-- `StepsIgnoreSpareHandles` at the machines cleaned from the states of
`c`. -/
def spareHandlesIgnored (c : Script) (env : Env := takeAll) : Bool :=
  let ms := liveStates c env
  !ms.isEmpty && ms.all fun m => (cleanedOf m).all (spareAt Machine.inUse c env.unordered)

/-! ## The statements hold -/

#guard cleanupsSettle flatRelease
#guard cleanupsSettle nestedRelease
#guard cleanupsSettle sharedFirst
#guard cleanupsSettle besideNested
#guard cleanupsSettle cutInCleanup
#guard cleanupsSettle twiceInside
#guard cleanupsSettle wordInFrozen {}
#guard cleanupsSettle tailReleases {}
#guard cleanupsSettle statementEndsState {}
#guard cleanupsSettle waitsForHost {}

#guard [flatRelease, nestedRelease, sharedFirst].all fun c => cleanupsRespect c

#guard stepsBeside flatRelease
#guard stepsBeside nestedRelease
#guard stepsBeside sharedFirst
#guard stepsBeside besideNested
#guard stepsBeside cutInCleanup
#guard stepsBeside twiceInside
#guard stepsBeside wordInFrozen {}
#guard stepsBeside tailReleases {}
#guard stepsBeside statementEndsState {}
#guard stepsBeside waitsForHost {}

#guard [flatRelease, nestedRelease, sharedFirst, besideNested, cutInCleanup, twiceInside].all fun c =>
  stepsBesideAll c
#guard [wordInFrozen, tailReleases, statementEndsState, waitsForHost].all fun c => stepsBesideAll c {}

#guard spareHandlesIgnored flatRelease
#guard spareHandlesIgnored nestedRelease
#guard spareHandlesIgnored sharedFirst
#guard spareHandlesIgnored sharesInside
#guard spareHandlesIgnored cutInCleanup
#guard spareHandlesIgnored twiceInside
#guard spareHandlesIgnored frozenLastHandle {}
#guard spareHandlesIgnored wordInFrozen {}
#guard spareHandlesIgnored waitsForHost {}

-- Some cleaned machine of `sharedFirst` is none that an execution reaches,
-- whatever the strands' counts of steps.
#guard
  let timeless := fun (m : Machine Pt) => { m with strands := m.strands.map Strand.untimed }
  let all := (openStates sharedFirst takeAll).map timeless
  (liveStates sharedFirst takeAll).any fun m => (cleanedOf m).any fun n => !all.any (alikeB (timeless n))

/-- At some machine cleaned from a state of `c`, a cleanup and a step beside
it end handles of one object, and the machines after the two orders are not
equivalent before the drain. -/
def ownerDiffers (c : Script) (env : Env := takeAll) : Bool :=
  let u := env.unordered
  (liveStates c env).any fun m => (cleanedOf m).any fun n => n.strands.any fun t =>
    (n.cleanObject t.id).any fun n₁ => (besideSteps c u n).any fun (s, k) =>
      (stepAt c u n₁ s).any fun k₁ => (k.cleanObject t.id).any fun k₂ => !alikeButCleanupB k₂ k₁

#guard [nestedRelease, besideNested].any fun c => ownerDiffers c

/-! ## Machines no execution makes

`MachinesSettle` speaks of every `Machine.Cleanable` machine. So its form runs
here at machines that come from those of a script by one change of the trace,
of an object or of a queue, where the condition holds of them. -/

/-- The end of object `o`'s life and the consumption of its root, as strand
`s`'s events. -/
def endAndConsume (s : StrandId) (o : ObjId) : List Event :=
  [{ strand := s, kind := .endOfLife o false, origin := s },
    { strand := s, kind := .access { kind := .consume, place := ⟨.frozen o, []⟩ }, origin := s }]

/-- `n` with one change. -/
def altered (n : Machine Pt) : List (Machine Pt) :=
  let es := n.trace.toList
  let size := es.length
  let traces := (List.range (min size 6)).flatMap fun j =>
    let i := size - 1 - j
    [es.eraseIdx i, es ++ (es.drop i).take 1, es.take i ++ ((es.drop i).take 2).reverse ++ es.drop (i + 2)]
  let named := n.strands.flatMap fun st => n.objects.flatMap fun (o, _) =>
    [endAndConsume st.id o ++ es, (endAndConsume st.id o).reverse ++ es]
  let objects := n.objects.flatMap fun (o, ob) =>
    [{ ob with live := !ob.live }, { ob with handles := ob.handles + 1 },
      { ob with handles := ob.handles - 1 }].map (n.setObj o)
  let queues := n.strands.flatMap fun st =>
    let q := st.pending
    [q.reverse, q.drop 1, q ++ q.take 1].map fun q' => n.setStrand { st with pending := q' }
  { n with record := false } :: (traces ++ named).map (fun t => { n with trace := t.toArray }) ++ objects ++ queues

/-- `MachinesSettle` at the machines `altered` makes, and between them and
the ones they come from, at the states of `c` that owe a cleanup. -/
def alteredSettle (c : Script) : Bool :=
  let ns := ((liveStates c takeAll).filter fun m => m.strands.any fun st => st.pending.any m.cleanupEntry).flatMap
    cleanedOf
  let kept := ns.map fun n => (n, (altered n).filter cleanableB)
  kept.any (!·.2.isEmpty) && kept.all fun (n, ks) => ks.all (settlesAt Machine.cleanAt) && respectsAmong (n :: ks)

#guard [flatRelease, nestedRelease].all alteredSettle

/-! ## What the proof of `StepBesideCleanup` rests on

Which strand owes a cleanup, and where in its queue, does not matter to the
drained form; and the two orders of a cleanup and a step beside it make
machines that differ in nothing else. -/

/-- Whether `p` is the owed end of life of an object that is not shared. -/
def owedLife (n : Machine Pt) : Pending → Option ObjId
  | .endOfLife o _ => if n.unshared o then some o else none
  | _ => none

/-- `m` and `n` agree but for which strand owes each end of an unshared
object's life, and where in its queue. -/
def alikeButOwnerB (m n : Machine Pt) : Bool :=
  let owed := fun (x : Machine Pt) => x.strands.flatMap fun st => st.pending.filterMap (owedLife x)
  let stripped := fun (x : Machine Pt) =>
    { x with strands := x.strands.map fun st =>
        { st with pending := st.pending.filter fun p => (owedLife x p).isNone } }
  (owed m ++ owed n).all (fun o => (owed m).count o == (owed n).count o) &&
    alikeButCleanupB (stripped m) (stripped n)

/-- `n` with one owed end of an unshared object's life at any place of any
strand's queue. -/
def ownerMoved (n : Machine Pt) : List (Machine Pt) :=
  n.strands.flatMap fun st => (List.range st.pending.length).flatMap fun i =>
    match st.pending[i]? with
    | some p => if (owedLife n p).isNone then [] else
        let taken := n.setStrand { st with pending := st.pending.eraseIdx i }
        taken.strands.flatMap fun to => (List.range (to.pending.length + 1)).map fun j =>
          taken.setStrand { to with pending := to.pending.take j ++ p :: to.pending.drop j }
    | none => []

/-- The drained form of each machine cleaned from the states of `c` stays the
same where an owed cleanup is moved. -/
def ownerIgnored (c : Script) (env : Env := takeAll) : Bool :=
  let moved := ((liveStates c env).flatMap cleanedOf).map fun n => (n, (ownerMoved n).filter cleanableB)
  moved.any (fun (n, ks) => ks.any (!alikeButCleanupB n ·)) &&
    moved.all fun (n, ks) => ks.all fun k => alikeButOwnerB n k && alikeButCleanupB n.drain k.drain

/-- The first cleanup strand `t` owes at `n`, done at `k`, where a step may
have put other cleanups before it. -/
def cleanSame (n k : Machine Pt) (t : StrandId) : Option (Machine Pt) := do
  let p ← (← n.strand? t).pending.find? n.cleanupEntry
  let st ← k.strand? t
  match owedLife n p with
  | none => k.cleanObject t
  | some o =>
    let mine := fun q => owedLife k q == some o
    let rest := st.pending.eraseP mine
    let i := rest.findIdx k.cleanupEntry
    let e ← st.pending.find? mine
    (k.setStrand { st with pending := rest.take i ++ e :: rest.drop i }).cleanObject t

/-- The two orders of a whole cleanup and a step beside it agree but for the
owner. -/
def ordersAgree (c : Script) (env : Env := takeAll) : Bool :=
  let u := env.unordered
  (liveStates c env).all fun m => (cleanedOf m).all fun n => n.strands.all fun t =>
    (n.cleanObject t.id).all fun n₁ => (besideSteps c u n).all fun (s, k) => k.ended.isSome ||
      match stepAt c u n₁ s, cleanSame n k t.id with
      | some k₁, some k₂ => alikeButOwnerB k₁ k₂
      | _, _ => false

/-- Only the last entry of a queue drops an activation, and only the first
releases the root of an object that is not shared. -/
def queuesShaped (c : Script) (env : Env := takeAll) : Bool :=
  (liveStates c env).all fun m => (cleanedOf m).all fun n => n.strands.all fun st =>
    (List.range st.pending.length).all fun i =>
      match st.pending[i]? with
      | some (.drop _) => i + 1 == st.pending.length
      | some (.release p _) => i == 0 || (n.cleanupObject? p).isNone
      | _ => true

#guard [flatRelease, nestedRelease, sharedFirst, besideNested, twiceInside].all fun c => ownerIgnored c
#guard [flatRelease, nestedRelease, sharedFirst, besideNested, cutInCleanup, twiceInside].all fun c => ordersAgree c
#guard [wordInFrozen, tailReleases, statementEndsState, waitsForHost].all fun c => ordersAgree c {}
#guard [flatRelease, nestedRelease, sharedFirst, besideNested, cutInCleanup, twiceInside].all fun c => queuesShaped c
#guard [wordInFrozen, tailReleases, statementEndsState, waitsForHost].all fun c => queuesShaped c {}

/-! ## What the forms refuse -/

-- Without the last two clauses of `Machine.Cleanable` its machines do not
-- settle. Where nothing is recorded, the release owed after an end of life
-- does not follow one in the trace.
#guard (liveStates flatRelease takeAll).any fun m => m.strands.any fun st =>
  let blank := { m with record := false, trace := #[] }
  cleanableButTraceB blank && !traceKeptB blank && (blank.cleanAt st.id).any (!cleanableButTraceB ·)
-- Where the trace names the end of a life not ended yet, the drain makes a
-- cleanup of the consumption after it and not of one before it.
#guard (liveStates flatRelease takeAll).any fun m => m.strands.any fun st => m.objects.any fun (o, _) =>
  let after := { m with trace := (endAndConsume st.id o).toArray ++ m.trace }
  let before := { m with trace := (endAndConsume st.id o).reverse.toArray ++ m.trace }
  cleanableButTraceB after && cleanableButTraceB before && !traceKeptB after && !traceKeptB before &&
    alikeButCleanupB after before && !alikeButCleanupB after.drain before.drain

/-- The first owed cleanup of strand `s` taken off its queue and not done. -/
def leftUndone (n : Machine Pt) (s : StrandId) : Option (Machine Pt) :=
  (n.strand? s).bind fun st =>
    if st.pending.any n.cleanupEntry then
      some (n.setStrand { st with pending := st.pending.eraseP n.cleanupEntry })
    else none

#guard !(liveStates flatRelease takeAll).all (settlesAt leftUndone)

-- Strand `[0]` owes the shared object's end of life before the frozen one's.
-- Where only the end of life of the frozen object is done, and the strand
-- then takes its own step, the release no longer follows that end of life.
#guard
  let u := takeAll.unordered
  (liveStates sharedFirst takeAll).any fun m => m.strands.any fun st =>
    !m.cleansNext st.id && (m.cleanAt st.id).any fun n => cleanableB n &&
      (stepAt sharedFirst u n (.strand st.id)).any fun k => !cleanableB k &&
        (stepAt sharedFirst u m (.strand st.id)).any fun k' => !alikeButCleanupB k.drain k'.drain

-- A read of a frozen value that nothing orders before the release.
#guard !stepsBeside racyRead {}
#guard !stepsBesideAll racyRead {}

-- Where a count may start from zero, the end of life owed has no step.
#guard !(liveStates flatRelease takeAll).all
  (spareAt (fun n o => (n.obj? o).any fun ob => ob.live && ob.kind != .shared) flatRelease takeAll.unordered)

end Probe.CleanupMachines
