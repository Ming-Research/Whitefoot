import Fixtures.CleanupMachines

/-!
# Handle counts and moved ends of life, decided on scripts

Two facts the exchange of two drained steps rests on (`DrainedStepsExchange`
and `DrainedStepsPass`, `Whitefoot/CleanupTransfers.lean`), run at every
machine cleaned from a state of a script.

* A step reads the count of an object in use only to end its handles: with any
  other count that is not zero and covers the ends the step makes, it is the
  same step, and it owes the object's end of life exactly where it leaves
  none. This holds of shared objects too, and with fewer handles as with more
  (`StepsIgnoreSpareHandles` speaks of more, of the other two kinds).
* Which strand owes the end of life of a frozen or one-word object, and where
  in its queue, does not change the drained form.
-/

namespace Probe.ExchangeCounts

open Kernel Probe Probe.Concurrency Probe.ConcurrencyCounterexamples Probe.ConcurrencyLemmas
  Probe.CleanupTransfer Probe.DrainedSteps Probe.DrainedStepsMore Probe.CleanupMachines

/-- `n` with `h` handles counted of object `o`. -/
def withHandles (n : Machine Pt) (o : ObjId) (h : Nat) : Machine Pt :=
  match n.obj? o with
  | some ob => n.setObj o { ob with handles := h }
  | none => n

/-- The handles counted of object `o`. -/
def handlesOf (n : Machine Pt) (o : ObjId) : Nat := ((n.obj? o).map (·.handles)).getD 0

/-- How often the strands owe the end of object `o`'s life. -/
def endsOwed (n : Machine Pt) (o : ObjId) : Nat :=
  (n.strands.flatMap (·.pending)).countP fun
    | .endOfLife o' _ => o' == o
    | _ => false

/-- A step from `n`, an object in use there, how many of its handles the step
ends, and another count of them that is not zero. -/
structure Recount where
  source : StepSource
  after : Machine Pt
  object : ObjId
  ends : Nat
  count : Nat

/-- The steps from `n` with each object in use and each count up to two more
than it has. -/
def recounts (c : Script) (u : Env) (n : Machine Pt) : List Recount :=
  (stepsFrom c u n).flatMap fun (s, k) => (n.objects.filter fun (_, ob) => ob.live && ob.handles != 0).flatMap
    fun (o, ob) => (List.range (ob.handles + 2)).map fun h =>
      ⟨s, k, o, (stepEvents n k).countP (·.kind == .handleEnd o), h + 1⟩

/-- With the count `r` gives, the step is taken exactly where the count covers
the ends, and is then the same but for the count and the end of life owed. -/
def sameStepAt (c : Script) (u : Env) (n : Machine Pt) (r : Recount) : Bool :=
  let o := r.object
  match stepAt c u (withHandles n o r.count) r.source with
  | some k =>
    r.ends ≤ r.count && handlesOf k o + handlesOf n o == handlesOf r.after o + r.count &&
      endsOwed k o == (if handlesOf k o == 0 then 1 else 0) &&
      alikeB ((withHandles k o (handlesOf r.after o)).withoutEnds (· == o)) (r.after.withoutEnds (· == o))
  | none => r.count < r.ends

/-- The machines cleaned from the states of `c` that have not ended. -/
def cleanedStates (c : Script) (env : Env) : List (Machine Pt) := (liveStates c env).flatMap cleanedOf

/-- `sameStepAt` for every step and count at the machines cleaned from the
states of `c`. -/
def countsIgnored (c : Script) (env : Env := takeAll) : Bool :=
  let ns := cleanedStates c env
  !ns.isEmpty && ns.all fun n => (recounts c env.unordered n).all (sameStepAt c env.unordered n)

/-- Some step of `c` ends handles of an object of kind `kind`, not its last,
and with a smaller count ends the last. -/
def becomesLast (kind : ObjKind) (c : Script) (env : Env := takeAll) : Bool :=
  (cleanedStates c env).any fun n => (recounts c env.unordered n).any fun r =>
    (n.obj? r.object).any (·.kind == kind) && r.ends != 0 && r.count == r.ends &&
      r.ends < handlesOf n r.object

#guard countsIgnored flatRelease
#guard countsIgnored nestedRelease
#guard countsIgnored sharedFirst
#guard countsIgnored sharesInside
#guard countsIgnored twiceInside
#guard countsIgnored closesSee
#guard countsIgnored frozenLastHandle {}
#guard countsIgnored closeDuringStatement {}
#guard countsIgnored twoHandlesInOne {}
#guard countsIgnored wordInFrozen {}

#guard becomesLast .frozen flatRelease
#guard becomesLast .shared closesSee
#guard becomesLast .shared closeDuringStatement {}

/-! ## Moved ends of life -/

/-- `n` without the owed step at place `i` of strand `s`'s queue. -/
def unowed (n : Machine Pt) (s : StrandId) (i : Nat) : Machine Pt :=
  match n.strand? s with
  | some st => n.setStrand { st with pending := st.pending.eraseIdx i }
  | none => n

/-- Whether an owed step ends the life of a frozen or one-word object. -/
def endsUnshared (n : Machine Pt) : Pending → Bool
  | .endOfLife o _ => n.unshared o
  | _ => false

/-- The ends of life of frozen and one-word objects the strands owe, each with
its strand and its place in the queue. -/
def owedEnds (n : Machine Pt) : List (StrandId × Nat × Pending) :=
  n.strands.flatMap fun st => (st.pending.zipIdx.filter fun (p, _) => endsUnshared n p).map fun (p, i) =>
    (st.id, i, p)

/-- The `Cleanable` machines that owe one end of life elsewhere: in any queue,
at any place of it. -/
def movedEnds (n : Machine Pt) : List (Machine Pt) :=
  (owedEnds n).flatMap fun (s, i, p) =>
    let m := unowed n s i
    (m.strands.flatMap fun st => (List.range (st.pending.length + 1)).map fun j =>
      m.setStrand { st with pending := st.pending.take j ++ p :: st.pending.drop j }).filter cleanableB

/-- Machines that differ in who owes one end of life have equivalent drained
forms, at the machines cleaned from the states of `c`. -/
def ownerIgnored (c : Script) (env : Env := takeAll) : Bool :=
  let ns := (cleanedStates c env).filter fun n => !(owedEnds n).isEmpty
  ns.any (fun n => (movedEnds n).any fun n' => !alikeButCleanupB n n') &&
    ns.all fun n => (movedEnds n).all fun n' => alikeButCleanupB n.drain n'.drain

#guard ownerIgnored flatRelease
#guard ownerIgnored nestedRelease
#guard ownerIgnored sharedFirst
#guard ownerIgnored besideNested
#guard ownerIgnored twiceInside

-- An end of life that no strand owes any more changes the drained form.
#guard (cleanedStates nestedRelease takeAll).any fun n => (owedEnds n).any fun (s, i, _) =>
  !alikeButCleanupB n.drain (unowed n s i).drain

end Probe.ExchangeCounts
