import Whitefoot.Arrivals
import Whitefoot.StateCode

/-!
# The strands that execute a row next, and the arrivals that reach them (part L8)

STATE-1 is owed at each arrival of each execution. This file states it
machine by machine: at each machine an execution passes through,
each strand whose next step executes its running frame's row (`Ready`) is
read as an arrival at that frame's point, from the records of the arrivals
before it (`readyArrivals`), and `CoveredRuns` says that the state part L8
derives for that point covers each of them, a point with no state covering
none. Two statements say that this reading leaves no arrival out and adds
none: each arrival is a ready strand of the machine it arrives in
(`ArrivalReady`), and each ready strand arrived at its frame at some step and
its record has not changed since (`ReadySinceArrival`), a repeated arrival
counting as another. `ArrivalsCovered` concludes that where `CoveredRuns`
holds, every arrival `arrivalsOf` reads is covered. `Describes` states, over
the same ready strands, that a symbolic code is faithful to the machine: each
is reached by a symbolic run of its activation, whose steps by other sources
leave what its state reads untouched (`SymRun.others`). With part L8's
`StepStaysCovered` it gives `CoveredRuns` (`DescribedRunsCovered`).

The statements read an execution's machines through `fromStart` and only
here; their proofs are in `ReadyArrivalsProof.lean`, which this file does
not import, so a statement that reads these definitions needs none of part
L12's proofs.
-/

namespace Kernel

/-- Strand `s` of machine `m` executes the row of its running frame `f` next:
the execution has not ended, and the strand has not completed, owes no
release or end of life, and is in the mode that executes rows. -/
def Ready {P : Type} (m : Machine P) (s : StrandId) (f : Frame P) : Prop :=
  m.ended = none ∧ ∃ st, m.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
    st.mode = .run ∧ ∃ rest, st.frames = f :: rest

/-- The strands of a machine that execute a row next, each with its running
frame. -/
def readyOf {P : Type} (m : Machine P) : List (StrandId × Frame P) :=
  if m.ended.isSome then []
  else
    m.strands.filterMap fun st =>
      if st.completed || !st.pending.isEmpty then none
      else
        match st.mode, st.frames with
        | .run, f :: _ => some (st.id, f)
        | _, _ => none

/-- Each ready strand of each machine of an execution whose machines `l` lists
from its start, as an arrival at its frame's point, read as `arrivalsOf`
reads an arrival, from the records after that machine's step. -/
def readyArrivals {P : Type} [BEq P] [PointReading P] (σ : StateSetting) (hist : Array Event → σ.History)
    (joinOf : P → Option String) (preds : P → List P) (opens : P → List (String × String)) (referent : String → Option String)
    (l : List (Machine P)) : List (P × ArrivalAt σ) :=
  let records := arrivalRecords joinOf preds opens l
  (List.range l.length).flatMap fun i =>
    match l[i]? with
    | some m => (readyOf m).map fun (s, f) => (f.point, arrivalRead σ hist referent records[i]? s f m)
    | none => []

/-- Each ready strand of each machine of one execution `ms` is covered by the
state the symbolic code `sym` derives at its point, `pointOf` naming the
symbolic point of a machine point; a point with no state covers nothing
[STATE-1]. -/
def ArrivalsCoveredIn {C P P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [BEq P'] [PointReading P'] (sym : C)
    (derives : State σ → Obligation → Bool) (hist : Array Event → σ.History) (joinOf : P' → Option String)
    (preds : P' → List P') (opens : P' → List (String × String)) (referent : String → Option String) (pointOf : P' → P) (ms : List (Machine P')) : Prop :=
  ∀ x ∈ readyArrivals σ hist joinOf preds opens referent (fromStart ms),
    ∃ st, stateAt sym derives (pointOf x.1) = some st ∧ Covers σ st x.2

/-- Every execution of `code` under `env` has its ready strands covered. -/
def CoveredRuns {C P C' P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [Code C' P'] [BEq P'] [PointReading P']
    (sym : C) (code : C') (env : Env) (derives : State σ → Obligation → Bool)
    (hist : Array Event → σ.History) (joinOf : P' → Option String) (preds : P' → List P') (opens : P' → List (String × String))
    (referent : String → Option String) (pointOf : P' → P) : Prop :=
  ∀ ms, Execution code env ms → ArrivalsCoveredIn σ sym derives hist joinOf preds opens referent pointOf ms

/-- Each ready strand of each machine of one execution `ms`, read as an
arrival, is reached by a symbolic run at the point `pointOf` names. -/
def ArrivalsDescribedIn {C P P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [BEq P'] [PointReading P'] (sym : C)
    (derives : State σ → Obligation → Bool) (hist : Array Event → σ.History) (joinOf : P' → Option String)
    (preds : P' → List P') (opens : P' → List (String × String)) (referent : String → Option String) (pointOf : P' → P) (ms : List (Machine P')) : Prop :=
  ∀ x ∈ readyArrivals σ hist joinOf preds opens referent (fromStart ms),
    ∃ inputs, SymRun σ sym derives (pointOf x.1) x.2 inputs

-- spec STATE-1 6b86ef172e8ca499
/-- A symbolic code describes a program's code when, at every machine of every
execution of `code` under `env`, each strand that executes a row next, read
as an arrival as `CoveredRuns` reads it, is reached by a symbolic run at the
point `pointOf` names: the arrival's activation, its store, the iteration of
each enclosing loop and the edges it took are what the run gives. An
execution takes the steps of every source (`Execution`), so another strand's
step and the host's production of an outcome reach a run only by
`SymRun.others`, which leaves what the state at the run's point reads as it
was. A run's entry takes its requirements as holding and a run's
continuation its callee's postconditions, so this is a conclusion of its own,
by induction on the execution, which SAFE-2's composition takes as a premise
for each kind of execution (`StatePremises`, `SafetyPremises.lean`). -/
def Describes {C P C' P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [Code C' P'] [BEq P'] [PointReading P']
    (sym : C) (code : C') (env : Env) (derives : State σ → Obligation → Bool)
    (hist : Array Event → σ.History) (joinOf : P' → Option String) (preds : P' → List P') (opens : P' → List (String × String))
    (referent : String → Option String) (pointOf : P' → P) : Prop :=
  ∀ ms, Execution code env ms → ArrivalsDescribedIn σ sym derives hist joinOf preds opens referent pointOf ms

/-- Each arrival of an execution is a ready strand of the machine it arrives
in, at the frame it arrives in. -/
def ArrivalReady : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (ms : List (Machine P)), Execution c env ms →
    ∀ x ∈ arrivalSteps (fromStart ms), Ready x.2 x.1.strand x.1.frame

/-- Each ready strand of a machine of an execution arrived at its frame at a
step at or before that machine, and its record is the same at every machine
from that step's to this one. -/
def ReadySinceArrival : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (ms : List (Machine P)), Execution c env ms →
    ∀ (i : Nat) (m : Machine P) (s : StrandId) (f : Frame P), (fromStart ms)[i]? = some m → Ready m s f →
      ∃ j, j ≤ i ∧ (∃ a ∈ arrivalsAt (fromStart ms) j, a.strand = s ∧ a.frame = f) ∧
        ∀ k, j ≤ k → k ≤ i → ((fromStart ms)[k]?).bind (·.strand? s) = m.strand? s

/-- Where every ready strand of every execution is covered, so is every
arrival `arrivalsOf` reads. -/
def ArrivalsCovered : Prop :=
  ∀ (C P C' P' : Type) (σ : StateSetting) [BEq P] [SymCode C P σ] [Code C' P'] [BEq P'] [PointReading P'] (sym : C)
    (code : C') (env : Env) (derives : State σ → Obligation → Bool) (hist : Array Event → σ.History)
    (joinOf : P' → Option String) (preds : P' → List P') (opens : P' → List (String × String)) (referent : String → Option String)
    (pointOf : P' → P),
    CoveredRuns σ sym code env derives hist joinOf preds opens referent pointOf →
    ∀ ms, Execution code env ms → ∀ x ∈ arrivalsOf σ hist joinOf preds opens referent (fromStart ms),
      ∃ st, stateAt sym derives (pointOf x.1) = some st ∧ Covers σ st x.2

end Kernel
