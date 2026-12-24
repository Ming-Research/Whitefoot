import Whitefoot.RaceByEvents
import Fixtures.MemberOrigins

/-!
# The statements under race freedom, decided at one step

A test for each statement that `ConcurrencyProof/RaceFree.lean` composes and
for the two its parts share, over one step of an execution, and two walks
that ask them of every step: of each interleaving, and of one schedule. The
tests do not ask whether the execution meets the statements' premises, so on
an execution that does not they can fail. `Fixtures/RacePartCases.lean` runs
them; they are in a module of their own so that its guards run compiled code.
-/

namespace Probe.RaceParts

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises

variable {C P : Type} [Code C P]

/-- An activation some step began: the strand the step concerned, and the
length of the trace after it. -/
structure Birth where
  act : ActId
  by' : StrandId
  size : Nat

/-- A step of an execution, with the activations begun up to its end. -/
structure Step (P : Type) where
  before : Machine P
  after : Machine P
  births : List Birth

/-- Whether event `i` happens before event `j`. The first test answers for one
strand what `hb` answers more slowly. -/
def ordered (t : Array Event) (i j : Nat) : Bool :=
  decide (i < j) && ((match t[i]?, t[j]? with
    | some e, some e' => e.strand == e'.strand
    | _, _ => false) || hb t i j)

/-- Whether `p` holds of every two events, the later one at `first` or after. -/
def everyPair (t : Array Event) (first : Nat) (p : Nat → Nat → Event → Event → Bool) : Bool :=
  (List.range t.size).all fun j => j < first || (List.range j).all fun i =>
    match t[i]?, t[j]? with
    | some e, some e' => p i j e e'
    | _, _ => true

/-- `StrandsOrdered` at the machine after a step. -/
def strandsOrdered (s : Step P) : Bool :=
  let m := s.after
  let contexts := (m.strands.filter fun st => !st.member && st.id != []).map (·.id)
  everyPair m.trace 0 fun i j e e' =>
    !e.kind.isUse || !e'.kind.isUse || e.strand == e'.strand ||
      contexts.any (fun x => x.isPrefixOf e.strand != x.isPrefixOf e'.strand) ||
      apartB m e.origin e'.origin || ordered m.trace i j

/-- `ActivationsOrdered` for each activation begun so far and each access the
last step made. An access of an earlier step was tested at that step, and what
happens before it has not changed since (`transGen_of_prefix`). -/
def activationsOrdered (s : Step P) : Bool :=
  everyPair s.after.trace s.before.trace.size fun i j e e' =>
    match e'.kind with
    | .access a =>
      match a.place.root with
      | .binding act _ => s.births.all fun b =>
          b.act != act || b.size <= i || e.strand != b.by' || !e.kind.isUse || ordered s.after.trace i j
      | _ => true
    | _ => true

/-- `ConflictsOrdered` for a class of roots. -/
def conflictsOrdered (r : Root → Bool) (s : Step P) : Bool :=
  everyPair s.after.trace s.before.trace.size fun i j e e' =>
    match e.kind with
    | .access a => !r a.place.root || !conflictE e e' || ordered s.after.trace i j
    | _ => true

/-- What `BindingsOrdered` concludes. -/
def bindingsOrdered (s : Step P) : Bool :=
  conflictsOrdered (fun | .binding _ _ | .constant _ => true | _ => false) s

/-- What `StatesOrdered` concludes. -/
def statesOrdered (s : Step P) : Bool :=
  conflictsOrdered (fun | .state _ => true | _ => false) s

/-- What `FrozenWordsOrdered` concludes. -/
def frozenWordsOrdered (s : Step P) : Bool :=
  conflictsOrdered (fun | .frozen _ | .word _ => true | _ => false) s

/-- What `HandlesOrdered` concludes: `HandlesInOrder` after the step. -/
def handlesOrdered (s : Step P) : Bool :=
  let t := s.after.trace
  everyPair t 0 fun i j e e' =>
    (match e.kind with
     | .create o => !e'.kind.usesObject o || ordered t i j
     | _ => true) &&
    (match e'.kind with
     | .endOfLife o _ => !e.kind.usesObject o || ordered t i j
     | _ => true)

/-- All six. -/
def allOrdered (s : Step P) : Bool :=
  strandsOrdered s && activationsOrdered s && bindingsOrdered s && statesOrdered s &&
    handlesOrdered s && frozenWordsOrdered s

/-- The step from `m` to `m'` by `a`, after the births `bs`. -/
def stepOf (m m' : Machine P) (a : StepSource) (bs : List Birth) : Step P :=
  { before := m, after := m'
    births := (m'.store.acts.filter fun act => !m.store.acts.contains act).map
      (fun act => ⟨act, a.concerns, m'.trace.size⟩) ++ bs }

/-- Whether `p` holds of every step of every interleaving from `m`; `false`
where one is longer than the bound. -/
def everyStepFrom (p : Step P → Bool) (c : C) (env : Env) : Nat → Machine P → List Birth → Bool
  | 0, m, _ => Probe.Determinism.isFinal c env m
  | n + 1, m, bs => (Probe.Determinism.sources m).all fun a =>
    match stepAt c env m a with
    | none => true
    | some m' =>
      let s := stepOf m m' a bs
      p s && everyStepFrom p c env n m' s.births

/-- Whether `p` holds of every step of every execution of `c`. -/
def everyStep (p : Step P → Bool) (c : C) (env : Env) : Bool :=
  everyStepFrom p c env 80 (Machine.start c) []

/-- The steps of one schedule from the start; `none` where one is not allowed. -/
def stepsAlong (c : C) (env : Env) (sched : List StrandId) : Option (List (Step P)) :=
  (sched.foldl (fun acc y => acc.bind fun (m, bs, steps) =>
      (stepBy c env m y).map fun m' =>
        let s := stepOf m m' (.strand y) bs
        (m', s.births, s :: steps))
    (some (Machine.start c, [], []))).map fun r => r.2.2.reverse

/-- A step whose two traces lose the events `gone` names. -/
def without (gone : EvKind → Bool) (s : Step P) : Step P :=
  let kept := fun (m : Machine P) => { m with trace := m.trace.filter fun e => !gone e.kind }
  { s with before := kept s.before, after := kept s.after }

/-! ## A frozen object handed through a shared object's state -/

/-- Whether a guard's test finds a handle in the object's state. -/
def holdsHandle (o : ObjId) : Atomic :=
  { test := fun _ => .read ⟨.state o, []⟩ fun x =>
      .result (match x with
        | .owned (.handle _) => true
        | _ => false) }

/-- The root starts context `[0]` with a handle of a shared object, then
creates a frozen object and moves its only handle into the shared object's
state. The context waits for the handle, takes it out, passes a second one to
a function that reads the frozen value and ends that handle, reads the value
itself and ends the last handle. No start orders the creation before the
context's reads, only the two statements on the shared object. -/
def frozenThroughState : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 2))),
    fun a => .consume (v a "s1") fun h => .finish (.start (1, 0) [("s", h)] none (0, 3)),
    fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 5))),
    fun a => .read (v a "s") (handleOf fun o => .consume (v a "f") fun h =>
      .write ⟨.state o, []⟩ h (.finish (.atomicEnd (0, 6)))),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o (holdsHandle o) (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .consume ⟨.state o, []⟩ fun h =>
      .write (v a "f") h (.write ⟨.state o, []⟩ (.owned (u8 0)) (.finish (.atomicEnd (1, 2))))),
    fun a => .read (v a "f") (handleOf fun o => .finish (.share o (v a "g") (1, 3))),
    fun a => .consume (v a "g") fun h => .finish (.call (2, 0) [("h", h)] [] (1, 4)),
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ =>
      .finish (.scopeExit [] [(v a "f", Owned.handles), (v a "s", Owned.handles)] (1, 5))),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ =>
      .finish (.scopeExit [] [(v a "h", Owned.handles)] (2, 1))),
    fun _ => .finish (.ret []) ]
]⟩

/-- The frozen object of `frozenThroughState`, the root's second creation. -/
def handedObject : ObjId := ([], 1)

/-! ## Scripts that break a premise -/

/-- The root writes `X` between two starts and passes nothing. The first
context reads the second one's parameter by its name, so no start orders the
root's write before that read. -/
def foreignParameter : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun a => .write (v a "X") (.owned (u8 1)) (.finish (.goto (0, 2))),
    fun _ => .finish (.start (2, 0) [("x", .owned (u8 2))] none (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => .read (Place.binding ([1], 0) "x") fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The two members of a site in a statement write one element of the object's
state, which no permission admits. -/
def sharedElement : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.overlap
      [((1, 0), [("r", .ref ⟨.state o, [0]⟩), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref ⟨.state o, [0]⟩), ("x", .owned (u8 2))])] [] (0, 3))),
    fun _ => .finish (.atomicEnd (0, 4)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

end Probe.RaceParts
