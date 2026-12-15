import Whitefoot.Interpreter
import Whitefoot.State

/-!
# The arrivals of an execution

STATE-1 is stated of each arrival at a point (`ArrivalAt`, `Describes`). This
file says which steps of the machine are arrivals and what an arrival holds,
from the machines an execution passes through, for any code: the step that
brings a strand's running frame to a point with no release left to execute
on the way, by a transfer of its activation, by a call or a strand's start,
or by a return to the caller. The state monitor of `lake exe runs` takes its
arrivals from `stepArrivals`, and the statement of the first concurrent case
(`FirstCase.lean`) from `arrivalsOf`.
-/

namespace Kernel

/-- How a step brings a strand's running frame to a point: by an edge of the
activation, its row's or the end of a join, an atomic statement's point or a
host call; by beginning an activation, a call's or a started strand's; or by
a return, at the caller's continuation. -/
inductive ArriveBy where
  | transfer
  | enter
  | back
  deriving DecidableEq, Repr

/-- An arrival a step makes: the strand, the frame it arrives in, how, and
the frame that took the step, none for a strand the step starts. -/
structure StepArrival (P : Type) where
  strand : StrandId
  frame : Frame P
  how : ArriveBy
  stepped : Option (Frame P)

/-- The arrivals of one step from `m` to `m'`: each strand that stepped, or
that the step started, whose running frame in `m'` executes its row next,
with no release owed before it [EXEC-6]. A step that only begins a join, an
atomic statement or a host call, that leaves releases to execute, that
completes a strand or that ends the execution arrives nowhere. -/
def stepArrivals {P : Type} (m m' : Machine P) : List (StepArrival P) :=
  if m'.ended.isSome then []
  else
    m'.strands.filterMap fun st' =>
      if st'.completed || !st'.pending.isEmpty then none
      else
        match st'.mode, st'.frames with
        | .run, g :: rest =>
          match m.strand? st'.id with
          | none => some { strand := st'.id, frame := g, how := .enter, stepped := none }
          | some st =>
            if st.steps == st'.steps then none
            else
              match st.frames with
              | f :: callers =>
                let how : ArriveBy :=
                  if rest.length == callers.length then .transfer
                  else if rest.length > callers.length then .enter
                  else .back
                some { strand := st'.id, frame := g, how, stepped := some f }
              | [] => none
        | _, _ => none

/-- The arrivals of an execution's start: each strand's running frame. -/
def startArrivals {P : Type} (m : Machine P) : List (StepArrival P) :=
  m.strands.filterMap fun st =>
    st.frames.head?.map fun g => { strand := st.id, frame := g, how := .enter, stepped := none }

/-- The arrivals of an execution given as the machines it passes through, in
order from its start, each with the machine it arrives in. -/
def arrivalSteps {P : Type} (ms : List (Machine P)) : List (StepArrival P × Machine P) :=
  match ms with
  | [] => []
  | m₀ :: rest =>
    (startArrivals m₀).map (·, m₀) ++
      ((ms.zip rest).flatMap fun (m, m') => (stepArrivals m m').map (·, m'))

/-- The arrivals of an execution, each with its point and what STATE-1 reads
of it [STATE-1]: the store there; the store at its activation's first
arrival, the activation's entry; the history `hist` reads of the trace; the
place of each root of the activation, its binding; and for each join point
of the activation, named by `joinOf`, the index among that point's
predecessors (`preds`) of the point the activation came from at its latest
arrival there. -/
def arrivalsOf {P : Type} [BEq P] (σ : StateSetting) (hist : Array Event → σ.History)
    (joinOf : P → Option String) (preds : P → List P) (ms : List (Machine P)) : List (P × ArrivalAt σ) :=
  let all : List (StepArrival P × Machine P) := arrivalSteps ms
  all.zipIdx.map fun ((a, m), i) =>
    let act := a.frame.act
    let mine : List (P × Machine P) :=
      ((all.take (i + 1)).filter (·.1.frame.act == act)).map fun (x, mx) => (x.frame.point, mx)
    let entry := (mine.head?.map (·.2.store)).getD m.store
    let pts : List P := mine.map (·.1)
    let took : String → Option Nat := fun j =>
      let hits := (List.range pts.length).filter fun k =>
        k ≥ 1 && ((pts.drop k).head?.bind joinOf) == some j
      match hits.getLast? with
      | some k =>
        match (pts.drop k).head?, (pts.drop (k - 1)).head? with
        | some here, some before => (preds here).findIdx? (· == before)
        | _, _ => none
      | none => none
    (a.frame.point,
      ({ store := m.store, entry, history := hist m.trace,
         place := fun r => some (Place.binding act r), took } : ArrivalAt σ))

end Kernel
