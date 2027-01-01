module

public import Whitefoot.PointReading
public import Whitefoot.State

/-!
# The arrivals of an execution

STATE-1 is stated of each arrival at a point (`ArrivalAt`). This file says
which steps of the machine are arrivals and what an arrival holds, from the
machines an execution passes through, for any code: the step that
brings a strand's running frame to a point with no release left to execute
on the way, by a transfer of its activation, by a call or a strand's start,
or by a return to the caller. `Execution` lists an execution's machines
newest first, and every statement reads them from the start through
`fromStart`. What an arrival reads of the arrivals before it, its
activation's entry store, the edges its joins took and the places of the
states its atomic statements opened, is kept in one pass
over the machines (`arrivalRecords`), by strand and activation. A member of an
overlap site is a statement of the activation that reached the site, so its
arrivals are that activation's (`PointReading`). The state
monitor of `lake exe runs` takes its arrivals from `stepArrivals` and keeps
its own records as it runs; the statement of the first concurrent case
(`FirstCase.lean`) reads its arrivals from `arrivalsOf`, and
`ReadyArrivals.lean` states that they are the strands of each machine that
execute a row next.
-/

@[expose] public section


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

/-- The machines of an execution in order from its start. `Execution` lists
them newest first; this is the one place a statement reverses that list. -/
def fromStart {P : Type} (ms : List (Machine P)) : List (Machine P) := ms.reverse

/-- The arrivals of step `j` of an execution whose machines `l` lists from its
start: the start's at `j = 0`, and those of the step from machine `j - 1` to
machine `j` after it. -/
def arrivalsAt {P : Type} (l : List (Machine P)) : Nat → List (StepArrival P)
  | 0 =>
    match l[0]? with
    | some m => startArrivals m
    | none => []
  | j + 1 =>
    match l[j]?, l[j + 1]? with
    | some m, some m' => stepArrivals m m'
    | _, _ => []

/-- The arrivals of an execution whose machines `l` lists from its start, step
by step, each with the machine it arrives in. -/
def arrivalSteps {P : Type} (l : List (Machine P)) : List (StepArrival P × Machine P) :=
  (List.range l.length).flatMap fun j =>
    match l[j]? with
    | some m => (arrivalsAt l j).map (·, m)
    | none => []

/-- Whether a binding's name is one a statement declares, which carries the
statement's position (`binderName`), and no parameter's, which is the source
name alone: `@` is in no source name. -/
def declaredInBody (x : String) : Bool := x.toList.contains '@'

/-- The place the reference the binding `x` of activation `act` holds in
`store` points to, for a run of elements the place it was taken of [REF-4],
and none where the binding holds no reference. -/
def referredPlace (store : Store) (act : ActId) (x : String) : Option Place :=
  match store.get? (Place.binding act x) with
  | some (.ref q _) => some q
  | some (.range b _ _) => some b
  | _ => none

/-- The place of each root of activation `act`, whose entry store is `entry`.
A root that stands for what a reference of the activation points to is named
by `referent` with the binding that holds that reference. Such a root keeps
one place, whatever the body assigns to the binding later, since an assignment
moves no object [REF-1]. A reference parameter's referent is where that
reference pointed at the activation's entry [STATE-6]. The state an atomic
statement's handle reaches is where the statement's binding pointed as its
block was entered, which `opened` gives by the root's name [SHARE-2]. Any
other root is the activation's binding of its name; no state has a root of the
name `referent` gives any other binding. -/
def placesAt (entry : Store) (opened : List (String × Place)) (act : ActId) (referent : String → Option String)
    (r : String) : Option Place :=
  match referent r with
  | some x =>
    match opened.lookup r with
    | some p => some p
    | none => if declaredInBody x then some (Place.binding act r) else referredPlace entry act x
  | none => some (Place.binding act r)

/-- An activation keeps its entry store and latest machine point. For each
symbolic join, `took` keeps the most recently selected input index. A single
machine edge can select inputs at several joins without stopping at them.
For each root opened by an atomic statement, `opened` keeps its place since
the last entry into the statement's block. -/
structure ArrivalRecord (P : Type) where
  entry : Store
  last : P
  took : List (String × Nat)
  opened : List (String × Place)

/-- The key of a frame's record: the strand and the activation the frame's
arrival is read in, for an overlap member the one that reached the site. Every
lookup of a frame's record takes it from here. -/
def recordKey {P : Type} [PointReading P] (s : StrandId) (f : Frame P) : StrandId × ActId := (s, f.readAct)

/-- The records of an execution's arrivals so far, by strand and activation,
each pair once, in the order of their first arrivals. -/
abbrev ArrivalState (P : Type) := List ((StrandId × ActId) × ArrivalRecord P)

/-- The record at a key, if that activation has arrived. -/
def ArrivalState.get {P : Type} (w : ArrivalState P) (key : StrandId × ActId) : Option (ArrivalRecord P) :=
  (w.find? fun e => e.1 == key).map (·.2)

/-- The records with the one at a key set to `r`: in place where the key has
one, after the others where it has none. -/
def ArrivalState.put {P : Type} (w : ArrivalState P) (key : StrandId × ActId) (r : ArrivalRecord P) :
    ArrivalState P :=
  if w.any fun e => e.1 == key then w.map fun e => if e.1 == key then (key, r) else e
  else w ++ [(key, r)]

/-- The edges joins took with join `j`'s set to the index `i`, none where
`i` is none: in place where `j` has one, after the others where it has
none. -/
def setTook (took : List (String × Nat)) (j : String) : Option Nat → List (String × Nat)
  | some i => if took.any (·.1 == j) then took.map fun e => if e.1 == j then (j, i) else e
    else took ++ [(j, i)]
  | none => took.filter (·.1 != j)

/-- Events in order between two machine points. A read observes the
choices so far, including those retained from earlier transitions. -/
inductive EdgeEvent where
  | choose (selector : String) (input : Nat)
  | read (pos : List Nat)
  deriving DecidableEq, Repr

abbrev Choices := List (String × Nat)

def EdgeEvent.advance (taken : Choices) : EdgeEvent → Choices
  | .choose j i => setTook taken j (some i)
  | .read _ => taken

def recordEdge (taken : Choices) (events : List EdgeEvent) : Choices :=
  events.foldl EdgeEvent.advance taken

/-- Each read paired with the record it observes. Keep occurrences in
order even when two reads have the same choices. -/
def edgeReads (taken : Choices) : List EdgeEvent → List (List Nat × Choices)
  | [] => []
  | .choose j i :: rest => edgeReads (setTook taken j (some i)) rest
  | .read pos :: rest => (pos, taken) :: edgeReads taken rest

theorem edgeReads_append (taken : Choices) (xs ys : List EdgeEvent) :
    edgeReads taken (xs ++ ys) = edgeReads taken xs ++ edgeReads (recordEdge taken xs) ys := by
  induction xs generalizing taken with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, edgeReads, ih, recordEdge, List.foldl_cons, EdgeEvent.advance]

theorem edgeReads_prefix (taken : Choices) (xs ys : List EdgeEvent) (pos : List Nat) :
    (edgeReads taken (xs ++ .read pos :: ys))[(edgeReads taken xs).length]? =
      some (pos, recordEdge taken xs) := by
  rw [edgeReads_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, edgeReads]
  rfl

/-- An edge's itinerary lists its symbolic choices and reads in order.
Only when the itinerary is absent does `JoinMap.record` consult `terminal`
and look up the source in the destination's predecessor list. -/
structure JoinMap (P : Type) where
  terminal : P → Option String
  itinerary : P → P → Option (List EdgeEvent) := fun _ _ => none

instance {P : Type} : CoeFun (JoinMap P) (fun _ => P → Option String) := ⟨JoinMap.terminal⟩

def JoinMap.record {P : Type} [BEq P] (joins : JoinMap P) (preds : P → List P)
    (src dst : P) (taken : Choices) : Choices :=
  match joins.itinerary src dst with
  | some events => recordEdge taken events
  | none =>
    match joins.terminal dst with
    | some j => setTook taken j ((preds dst).findIdx? (· == src))
    | none => taken

/-- The places of the roots atomic statements opened, `opened`, after
activation `act` enters a block in `store`: `pairs` lists each root the
statement opens with the statement's binding, and the root is where that
binding points then. -/
def openedAfter (store : Store) (act : ActId) (pairs : List (String × String)) (opened : List (String × Place)) :
    List (String × Place) :=
  pairs.foldl (fun os (r, x) => (referredPlace store act x).toList.map (r, ·) ++ os.filter (·.1 != r)) opened

/-- The point whose join an arrival at `here` from the latest point `last`
takes. The points of one member are its statement's, and a join there was
recorded where the activation came to the statement. So the first member's entry
and a member's return ask of their own points, where no join is. A member's return leaves by its statement's edge,
which leads to the next member's statement, and that member's entry stands for
it. -/
def joinPoint {P : Type} [BEq P] [PointReading P] (last here : P) : P :=
  if PointReading.statement here == PointReading.statement last then here else PointReading.statement here

/-- The first arrival for a strand and activation (`recordKey`) saves the
entry store. On later arrivals the previous point's statement and `joinPoint`
identify the machine edge, accounting for overlap members. `JoinMap.record`
replays its itinerary in order. Each choice updates that join's input and
each read sees the choices so far. Even an empty itinerary is complete.
Only if there is no itinerary and the destination has a terminal join does
the source's position in `preds` supply the index. A missing source then
clears that join's choice. `openedAfter` records the places opened by the
previous statement. The current point becomes the latest. -/
def arrivalStep {P : Type} [BEq P] [PointReading P] (joinOf : JoinMap P) (preds : P → List P) (opens : P → List (String × String))
    (w : ArrivalState P) (a : StepArrival P) (m : Machine P) : ArrivalState P :=
  let here := a.frame.point
  let next : ArrivalRecord P :=
    match w.get (recordKey a.strand a.frame) with
    | none => { entry := m.store, last := here, took := [], opened := [] }
    | some r =>
      { entry := r.entry, last := here,
        took := joinOf.record preds (PointReading.statement r.last) (joinPoint r.last here) r.took,
        opened := openedAfter m.store a.frame.readAct (opens (PointReading.statement r.last)) r.opened }
  w.put (recordKey a.strand a.frame) next

/-- The records after the arrivals `as` of one step, into machine `m`, in
order. -/
def arrivalsInto {P : Type} [BEq P] [PointReading P] (joinOf : JoinMap P) (preds : P → List P) (opens : P → List (String × String))
    (w : ArrivalState P) (as : List (StepArrival P)) (m : Machine P) : ArrivalState P :=
  as.foldl (fun w a => arrivalStep joinOf preds opens w a m) w

/-- A guard return that gives up its reservation goes back to the waiting
mode. A successful return instead proceeds into the block. Only one strand
can return in a step. This test needs neither trace events nor fresh ids. -/
def retiredAttempt? {P : Type} (m n : Machine P) : Option (GuardAttempt P) :=
  m.strands.findSome? fun st => do
    let a ← st.attempt
    let next ← n.strand? st.id
    let .atomic .. := next.mode | none
    guard next.attempt.isNone
    return a

/-- An overlapped member can read its starter's activation. Retire its
strand key even when that activation belongs to the suspended caller. -/
def GuardAttempt.ownsRecord {P : Type} (a : GuardAttempt P) (key : StrandId × ActId) : Bool :=
  a.child key.1 || a.localAct key.2

def ArrivalState.surviving {P : Type} (w : ArrivalState P) (m n : Machine P) : ArrivalState P :=
  match retiredAttempt? m n with
  | none => w
  | some a => w.filter fun e => !a.ownsRecord e.1

/-- Lookup after retirement keeps the complete previous record of every
unrelated activation, including the caller. No uniqueness premise is needed. -/
theorem ArrivalState.get_surviving {P : Type} (w : ArrivalState P) (m n : Machine P)
    (key : StrandId × ActId) :
    (w.surviving m n).get key =
      if (retiredAttempt? m n).any (·.ownsRecord key) then none else w.get key := by
  unfold surviving
  cases retiredAttempt? m n with
  | none => rfl
  | some a =>
    induction w with
    | nil => simp [get]
    | cons e rest ih =>
      by_cases same : e.1 = key
      · cases h : a.ownsRecord key <;> simp [get, same, h, List.find?_cons, Option.any] at ih ⊢
        exact ih
      · cases h : a.ownsRecord e.1 <;> simp [get, same, h, List.find?_cons] at ih ⊢ <;> exact ih

/-- The records after each step of an execution, from machine `m` on to the
machines `rest`, from the records `w` after the step into `m`. -/
def recordsAfter {P : Type} [BEq P] [PointReading P] (joinOf : JoinMap P) (preds : P → List P) (opens : P → List (String × String)) :
    ArrivalState P → Machine P → List (Machine P) → List (ArrivalState P)
  | _, _, [] => []
  | w, m, m' :: rest =>
    let w' := arrivalsInto joinOf preds opens (w.surviving m m') (stepArrivals m m') m'
    w' :: recordsAfter joinOf preds opens w' m' rest

/-- The records of an execution whose machines `l` lists from its start, in
one pass over it: at index `j`, those after the arrivals of steps `0` to
`j`. -/
def arrivalRecords {P : Type} [BEq P] [PointReading P] (joinOf : JoinMap P) (preds : P → List P) (opens : P → List (String × String)) :
    List (Machine P) → List (ArrivalState P)
  | [] => []
  | m₀ :: rest =>
    let w₀ := arrivalsInto joinOf preds opens [] (startArrivals m₀) m₀
    w₀ :: recordsAfter joinOf preds opens w₀ m₀ rest

/-- What STATE-1 reads of an arrival of strand `s` in frame `f` at machine `m`
[STATE-1], from the records `w` after `m`'s step: the store there; the
activation's entry store; the history `hist` reads of the trace; the place
of each root (`placesAt`); and the edges its joins took. Roots and record are
those of the activation the frame's arrival is read in (`Frame.readAct`). An
activation with no
record has `m`'s store as its entry, has taken no edge and has opened no
state. -/
def arrivalRead {P : Type} [PointReading P] (σ : StateSetting) (hist : Array Event → σ.History)
    (referent : String → Option String) (w : Option (ArrivalState P)) (s : StrandId) (f : Frame P)
    (m : Machine P) : ArrivalAt σ :=
  let r := w.bind fun w => w.get (recordKey s f)
  let entry := (r.map (·.entry)).getD m.store
  { store := m.store, entry, history := hist m.trace,
    place := placesAt entry ((r.map (·.opened)).getD []) f.readAct referent, took := fun j => r.bind fun r => r.took.lookup j }

/-- The arrivals of an execution whose machines `l` lists from its start, each
with its point and what STATE-1 reads of it, from the records after its
step. -/
def arrivalsOf {P : Type} [BEq P] [PointReading P] (σ : StateSetting) (hist : Array Event → σ.History)
    (joinOf : JoinMap P) (preds : P → List P) (opens : P → List (String × String)) (referent : String → Option String)
    (l : List (Machine P)) : List (P × ArrivalAt σ) :=
  let records := arrivalRecords joinOf preds opens l
  (List.range l.length).flatMap fun j =>
    match l[j]? with
    | some m =>
      (arrivalsAt l j).map fun a => (a.frame.point, arrivalRead σ hist referent records[j]? a.strand a.frame m)
    | none => []

end Kernel
