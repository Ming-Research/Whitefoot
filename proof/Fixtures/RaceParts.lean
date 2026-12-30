import Whitefoot.RaceByEvents
import Fixtures.MemberOrigins

/-!
# The statements under race freedom, decided at one step

A test for each statement that `ConcurrencyProof/RaceFree.lean` composes, for
the two its parts share, and for those the handles' part rests on, over one
step of an execution, and two walks
that ask them of every step: of each interleaving, and of one schedule. The
tests do not ask whether the execution meets the statements' premises, so on
an execution that does not they can fail. `Fixtures/RacePartCases.lean` runs
them; they are in a module of their own so that its guards run compiled code.
-/

namespace Probe.RaceParts

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.MemberOrigins

variable {C P : Type} [Code C P]

/-- An activation some step began: the strand the step concerned, and the
length of the trace after it. -/
structure Birth where
  act : ActId
  by' : StrandId
  size : Nat

/-- What one step left in the trace: the strand it concerned, its events, those
from `first` up to `upto`, and, where it read a word for a guard, the word's
object with the places that held a handle of it and that the guard's frame
selected. -/
structure Made where
  by' : StrandId
  first : Nat
  upto : Nat
  guard : Option (ObjId × List Place)

/-- A step of an execution, with the length of the trace the execution starts
with, the activations begun up to the step's end, what each step up to it
made, and for each event the set of the events that happen
before it, as the bits of a number. -/
structure Step (P : Type) where
  before : Machine P
  after : Machine P
  source : StepSource
  started : Nat
  births : List Birth
  made : List Made
  earlier : Array Nat

/-- Whether event `i` happens before event `j`, read from the sets. -/
def Step.ordered (s : Step P) (i j : Nat) : Bool :=
  (s.earlier[j]!).testBit i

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
      apartB m e.origin e'.origin || s.ordered i j

/-- `ActivationsOrdered` for each activation begun so far and each access the
last step made. An access of an earlier step was tested at that step, and what
happens before it has not changed since (`transGen_of_prefix`). -/
def activationsOrdered (s : Step P) : Bool :=
  everyPair s.after.trace s.before.trace.size fun i j e e' =>
    match e'.kind with
    | .access a =>
      match a.place.root with
      | .binding act _ => s.births.all fun b =>
          b.act != act || b.size <= i || e.strand != b.by' || !e.kind.isUse || s.ordered i j
      | _ => true
    | _ => true

/-- `ConflictsOrdered` for a class of roots. -/
def conflictsOrdered (r : Root → Bool) (s : Step P) : Bool :=
  everyPair s.after.trace s.before.trace.size fun i j e e' =>
    match e.kind with
    | .access a => !r a.place.root || !conflictE e e' || s.ordered i j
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
     | .create o => !e'.kind.usesObject o || s.ordered i j
     | _ => true) &&
    (match e'.kind with
     | .endOfLife o _ => !e.kind.usesObject o || s.ordered i j
     | _ => true)

/-- All six of the statements above. -/
def allOrdered (s : Step P) : Bool :=
  strandsOrdered s && activationsOrdered s && bindingsOrdered s && statesOrdered s &&
    handlesOrdered s && frozenWordsOrdered s

/-! ## The orders a handle carries -/

/-- The sets of earlier events of `t`, from those of the events before
`sets.size`. -/
def earlierSets (t : Array Event) (sets : Array Nat) : Array Nat :=
  (List.range' sets.size (t.size - sets.size)).foldl (fun sets j =>
    sets.push ((List.range j).foldl (fun acc i =>
      match t[i]?, t[j]? with
      | some e, some e' => if directE e e' then acc ||| sets[i]! ||| (1 <<< i) else acc
      | _, _ => acc) 0)) sets

/-- `AtOrBefore`, read from the sets. -/
def atOrBefore (s : Step P) (i k : Nat) : Bool :=
  i == k || s.ordered i k

/-- The indices of a step's events that satisfy `p`. -/
def Made.where' (d : Made) (t : Array Event) (p : EvKind → Bool) : List Nat :=
  (List.range' d.first (d.upto - d.first)).filter fun k => (t[k]?).any (p ·.kind)

/-- The step's leading uses (`LeadingUse`). -/
def Made.leading (d : Made) (t : Array Event) : List Nat :=
  let firsts := d.where' t (fun | .create _ | .atomicEnd _ => true | _ => false)
  (d.where' t fun k => k.isUse && (match k with | .handleEnd _ => false | _ => true)).filter fun k =>
    firsts.all (k ≤ ·)

/-- The second half of `StepConflictsOrdered` for a class of roots, over the
uses of a step that `uses` gives. -/
def stepUsesOrdered (r : Root → Bool) (uses : Made → Array Event → List Nat) (s : Step P) : Bool :=
  let t := s.after.trace
  s.made.all fun d =>
    (d.where' t fun | .access a => r a.place.root | _ => false).all fun i =>
      (List.range' s.before.trace.size (t.size - s.before.trace.size)).all fun j =>
        i ≥ j || (match t[i]?, t[j]? with
          | some e, some e' => !conflictE e e' || (uses d t).all fun k => s.ordered k j
          | _, _ => true)

/-- What `StatementUsesOrdered` concludes. -/
def statementUsesOrdered (s : Step P) : Bool :=
  statesOrdered s && stepUsesOrdered (fun | .state _ => true | _ => false) Made.leading s

/-- The same of every use of the earlier step, not only the leading ones. -/
def everyStatementUseOrdered (s : Step P) : Bool :=
  stepUsesOrdered (fun | .state _ => true | _ => false) (fun d t => d.where' t EvKind.isUse) s

/-- The same as `statementUsesOrdered` of the accesses to bindings. -/
def bindingUsesOrdered (s : Step P) : Bool :=
  bindingsOrdered s && stepUsesOrdered (fun | .binding _ _ => true | _ => false) Made.leading s

/-- The paths to the handles under a value, to a bounded depth. -/
def handlePaths : Nat → Owned → List (Path × ObjId)
  | 0, _ => []
  | n + 1, v =>
    match v with
    | .handle o => [([], o)]
    | .agg _ _ ps => ps.toList.zipIdx.flatMap fun (w, i) =>
      match w with
      | some w => (handlePaths n w).map fun (p, o) => (i :: p, o)
      | none => []
    | .keyed s => (s.cells 0).flatMap fun (i, _) =>
      match s.get i with
      | some w => (handlePaths n w).map fun (p, o) => (i :: p, o)
      | none => []
    | _ => []

/-- The places that hold a handle of `o`. -/
def handlePlaces (m : Machine P) (o : ObjId) : List Place :=
  m.store.roots.flatMap fun (r, h) =>
    match h with
    | .owned v => (handlePaths 8 v).filterMap fun (p, o') => if o' == o then some ⟨r, p⟩ else none
    | _ => []

/-- The holders of a handle of `o` (`Machine.heldAt`). -/
def holders (m : Machine P) (o : ObjId) : List HandleHolder :=
  let ofStrands := m.strands.flatMap fun st => [HandleHolder.result st.id, HandleHolder.statement st.id]
  ((handlePlaces m o).map HandleHolder.place ++ ofStrands ++ [HandleHolder.status]).filter fun h => m.heldAt o h

/-- Whether the places found are all that the store's values count. -/
def placesCounted (m : Machine P) (o : ObjId) : Bool :=
  (handlePlaces m o).all (fun p => m.heldAt o (.place p)) &&
    (handlePlaces m o).length == (m.store.roots.flatMap fun x => x.2.handleList).count o

/-- What `HandlesMove` concludes, of each object after the step. -/
def handlesMove (s : Step P) : Bool :=
  let m := s.before
  let m' := s.after
  let makes := fun (p : EvKind → Bool) => (stepEvents m m').any (p ·.kind)
  m'.objects.all fun (o, _) =>
    let old := holders m o
    let new := holders m' o
    let puts := m.puts m' s.source o
    let takes := m.takes m' s.source o
    placesCounted m' o &&
    (!m'.liveAt o || new.all fun h => m.heldAt o h || puts h) &&
    (!m.liveAt o || old.all fun h => m'.heldAt o h || takes h) &&
    (!m'.liveAt o || !new.any puts || old.any takes ||
      makes fun k => k == .create o || k == .share o || k == .atomicBegin o) &&
    (!m.liveAt o || !m'.liveAt o || !old.any takes || new.any puts || makes (· == .handleEnd o)) &&
    ((m.obj? o).isNone || (stepEvents m m').zipIdx.all fun (e, j) =>
      !(e.kind == .handleEnd o || e.kind == .close o) ||
        m.liveAt o && (m.heldAt o (.statement s.source.concerns) ||
          ((stepEvents m m').take j).any fun d => match d.kind with
            | .access a => a.writes && old.any fun
              | .place p => a.place.covers p
              | _ => false
            | _ => false))

/-- `BeforeUseOf`. -/
def beforeUseOf (s : Step P) (x : StrandId) (i : Nat) : Bool :=
  s.after.trace.toList.zipIdx.any fun (e, k) => e.strand == x && e.kind.isUse && atOrBefore s i k

/-- `BeforeAccessOf`. -/
def beforeAccessOf (s : Step P) (by' : Access → Bool) (p : Place) (i : Nat) : Bool :=
  let t := s.after.trace
  s.made.any fun d =>
    !(d.where' t fun | .access a => by' a && a.place.covers p | _ => false).isEmpty &&
      (d.leading t).any (atOrBefore s i)

/-- `BeforeActivation`. -/
def beforeActivation (s : Step P) (act : ActId) (i : Nat) : Bool :=
  s.births.any fun b => b.act == act && (List.range b.size).any fun k =>
    (s.after.trace[k]?).any (fun e => e.strand == b.by' && e.kind.isUse) && atOrBefore s i k

/-- `BeforeGuardRead`. -/
def beforeGuardRead (s : Step P) (o : ObjId) (p : Place) (i : Nat) : Bool :=
  s.made.any fun d => d.guard.any fun (w, ps) =>
    w == o && ps.contains p && (d.where' s.after.trace EvKind.isUse).any (atOrBefore s i)

/-- `SettledFor`. -/
def settledFor (s : Step P) (i : Nat) : HandleHolder → Bool
  | .place p =>
    (match p.root with
    | .binding act _ => beforeAccessOf s Access.writes p i || beforeActivation s act i
    | .state _ => beforeAccessOf s Access.writes p i
    | .frozen t | .word t =>
      s.after.trace.toList.zipIdx.any fun (e, k) => e.kind == .create t && atOrBefore s i k
    | .constant _ => false)
  | .result x | .statement x => beforeUseOf s x i
  | .status => false

/-- `SeenAt`. -/
def seenAt (s : Step P) (o : ObjId) (i : Nat) : HandleHolder → Bool
  | .place p =>
    (match p.root with
    | .binding act _ => beforeAccessOf s (fun _ => true) p i || beforeActivation s act i ||
        beforeGuardRead s o p i
    | .state _ => beforeAccessOf s (fun _ => true) p i
    | .frozen t | .word t => s.made.any fun d =>
        !(d.where' s.after.trace (EvKind.usesObject t)).isEmpty &&
          (d.leading s.after.trace).any (atOrBefore s i)
    | .constant _ => false)
  | .result x | .statement x => beforeUseOf s x i
  | .status => false

/-- Whether `p` holds of each object that lives after the step, where the
execution has not ended. -/
def everyLive (p : ObjId → Bool) (s : Step P) : Bool :=
  s.after.ended.isSome || s.after.objects.all fun (o, _) => !s.after.liveAt o || p o

/-- Whether each object's creation at index `low` or after is settled for its
holders. -/
def creationsSettledFrom (low : Nat) (s : Step P) : Bool :=
  everyLive (fun o =>
    (s.after.trace.toList.zipIdx.filter fun (e, i) => low ≤ i && e.kind == .create o).all fun (_, i) =>
      (holders s.after o).all (settledFor s i)) s

/-- The first half of `HoldersKeepOrder`: the creation of each object a step
made is settled for its holders. -/
def creationsSettled (s : Step P) : Bool :=
  creationsSettledFrom s.started s

/-- The second half: each leading use of a step that used the object is seen
at a holder or comes before the end of a handle. -/
def usesSeen (s : Step P) : Bool :=
  let t := s.after.trace
  everyLive (fun o =>
    let ends := t.toList.zipIdx.filterMap fun (e, k) => if e.kind == .handleEnd o then some k else none
    let held := holders s.after o
    s.made.all fun d => (d.where' t (EvKind.usesObject o)).isEmpty || (d.leading t).all fun i =>
      held.any (seenAt s o i) || ends.any (atOrBefore s i)) s

/-- The statements the handles' part rests on. -/
def handlesCarried (s : Step P) : Bool :=
  statementUsesOrdered s && bindingUsesOrdered s && handlesMove s && creationsSettled s && usesSeen s

/-- Every test of this file. -/
def allHold (s : Step P) : Bool :=
  allOrdered s && handlesCarried s

/-! ## The walks -/

/-- The word a strand's next step reads for the guard of a statement it has
begun, with the places `BeforeGuardRead` names. -/
def guardRead (m : Machine P) : StepSource → Option (ObjId × List Place)
  | .strand x => do
    let st ← m.strand? x
    let f ← st.frames.head?
    match st.pending, st.mode with
    | [], .atomic _ h seen _ =>
      let q ← h.words[seen.length]?
      match q.root with
      | .word w =>
        let targets := m.store.roots.flatMap fun (r, h) =>
          match r with
          | .binding act _ => if act == f.act then h.targets.getD [] else []
          | _ => []
        some (w, (handlePlaces m w).filter fun p =>
          (match p.root with | .binding act _ => act == f.act | _ => false) || targets.any (·.covers p))
      | _ => none
    | _, _ => none
  | _ => none

/-- The step from `m` to `m'` by `a`, after what `last`, the step before it,
holds. -/
def stepOf (m m' : Machine P) (a : StepSource) (last : Option (Step P)) : Step P :=
  { before := m, after := m', source := a
    started := (last.map (·.started)).getD m.trace.size
    births := (m'.store.acts.filter fun act => !m.store.acts.contains act).map
      (fun act => ⟨act, a.concerns, m'.trace.size⟩) ++ (last.map (·.births)).getD []
    made := ⟨a.concerns, m.trace.size, m'.trace.size, guardRead m a⟩ :: (last.map (·.made)).getD []
    earlier := earlierSets m'.trace ((last.map (·.earlier)).getD #[]) }

/-- Whether `p` holds of every step of every interleaving from `m`; `false`
where one is longer than the bound. -/
def everyStepFrom (p : Step P → Bool) (c : C) (env : Env) : Nat → Machine P → Option (Step P) → Bool
  | 0, m, _ => Probe.Determinism.isFinal c env m
  | n + 1, m, last => (Probe.Determinism.sources m).all fun a =>
    match stepAt c env m a with
    | none => true
    | some m' =>
      let s := stepOf m m' a last
      p s && everyStepFrom p c env n m' (some s)

/-- Whether `p` holds of every step of every execution of `c`. -/
def everyStep (p : Step P → Bool) (c : C) (env : Env) : Bool :=
  everyStepFrom p c env 80 (Machine.start c) none

/-- The steps of one schedule from the start; `none` where one is not allowed. -/
def stepsAlong (c : C) (env : Env) (sched : List StrandId) : Option (List (Step P)) :=
  (sched.foldl (fun acc y => acc.bind fun (m, steps) =>
      (stepBy c env m y).map fun m' => (m', stepOf m m' (.strand y) steps.head? :: steps))
    (some (Machine.start c, []))).map fun r => r.2.reverse

/-- A step whose traces lose the events `gone` names, with the indices of what
earlier steps made moved to match. -/
def without (gone : EvKind → Bool) (s : Step P) : Step P :=
  let kept := fun (m : Machine P) => { m with trace := m.trace.filter fun e => !gone e.kind }
  let at' := fun (n : Nat) => ((s.after.trace.toList.take n).filter fun e => !gone e.kind).length
  { s with
    before := kept s.before, after := kept s.after
    started := at' s.started
    births := s.births.map fun b => { b with size := at' b.size }
    made := s.made.map fun d => { d with first := at' d.first, upto := at' d.upto }
    earlier := earlierSets (kept s.after).trace #[] }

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

/-! ## Other ways a handle travels -/

/-- The root's statement reads the handle of a frozen object in a shared
object's state, claims a word, then reads the frozen value. The context's
statement takes the handle out of the state, and the context ends it. Where the
root's statement is first, the shared effects order its read of the state
before the context's, and only its completion orders its read of the frozen
value. Where the context's is first, the root finds no handle. -/
def frozenAfterClaim : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .consume (v a "f") fun h =>
      match h with
      | .owned x => .finish (.create .shared Owned.handles x (v a "s") (0, 2))
      | _ => .outside "not a handle",
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 3)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 4))),
    fun a => .consume (v a "s1") fun h => .finish (.start (1, 0) [("s", h)] none (0, 5)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 6))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      match x with
      | .owned (.handle t) => .read (v a "w") (handleOf fun w =>
          .claim ⟨.word w, []⟩ (claimWith 1) fun _ => .read ⟨.frozen t, []⟩ fun _ =>
            .finish (.atomicEnd (0, 7)))
      | _ => .finish (.atomicEnd (0, 7))),
    fun _ => .finish (.join (0, 8)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (0, 9)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .consume ⟨.state o, []⟩ fun h =>
      .write (v a "f") h (.write ⟨.state o, []⟩ (.owned (u8 0)) (.finish (.atomicEnd (1, 2))))),
    fun a => .finish (.scopeExit [] [(v a "f", Owned.handles), (v a "s", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

/-- Read the frozen value whose handle the value of a frozen object is,
through a handle of the outer object, then end that handle. -/
def readNested (a : ActId) (name : String) (next : Pt) : Row Pt :=
  .read (v a name) (handleOf fun t => .read ⟨.frozen t, []⟩ (handleOf fun o =>
    .read ⟨.frozen o, []⟩ fun _ => .finish (.scopeExit [] [(v a name, Owned.handles)] next)))

/-- A frozen object holds the only handle of another. The root and a context
each read the inner value through a handle of the outer object and end that
handle, and whichever is last ends both objects. -/
def nestedFrozen : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .consume (v a "f") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "t") (0, 2))
      | _ => .outside "not a handle",
    fun a => .read (v a "t") (handleOf fun o => .finish (.share o (v a "t1") (0, 3))),
    fun a => .consume (v a "t1") fun h => .finish (.start (1, 0) [("t", h)] none (0, 4)),
    fun a => readNested a "t" (0, 5),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => readNested a "t" (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- The objects of `nestedFrozen`, created before the entry's call: the entry
receives the handle of the outer one. The two then read and end as there. -/
def broughtNested : Script := ⟨[
  [ fun a => .read (v a "t") (handleOf fun o => .finish (.share o (v a "t1") (0, 1))),
    fun a => .consume (v a "t1") fun h => .finish (.start (1, 0) [("t", h)] none (0, 2)),
    fun a => readNested a "t" (0, 3),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => readNested a "t" (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

def broughtStart : EntryStart :=
  { args := [("t", .owned (.handle ([], 1)))]
    objects := [⟨.frozen, 1, u8 7, Owned.handles⟩, ⟨.frozen, 1, .handle ([], 0), Owned.handles⟩] }

/-- A handle goes to a context as an argument and comes back as its result,
each of the two reading the frozen value on the way. -/
def handleReturned : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .consume (v a "f") fun h => .finish (.start (1, 0) [("h", h)] (some (v a "r")) (0, 2)),
    fun a => .finish (.joinOne (v a "r") (0, 3)),
    fun a => .read (v a "r") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ =>
      .finish (.scopeExit [] [(v a "r", Owned.handles)] (0, 4))),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 1))),
    fun a => .consume (v a "h") fun h =>
      match h with
      | .owned x => .finish (.ret [x])
      | _ => .outside "not a handle" ]
]⟩

/-- Two members of a site read one binding that holds a handle, and each reads
the frozen value it names. -/
def handleReadByMembers : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "f"))]), ((1, 0), [("r", .ref (v a "f"))])] [] (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "f", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The views of `handleReadByMembers`: each member reads the binding and the
frozen value. -/
def handleReaders : Sites :=
  { oneSite (List.replicate 2 { accesses := [rd ["f"], rd ["F"]] }) with
    place := fun _ _ _ q => if q == ["F"] then some objectValue else rootPlace q }

/-- The root and a context each read the handle in a shared object's state in
a statement of its own and share it; no statement takes it out. -/
def handleReadInTurn : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .consume (v a "f") fun h =>
      match h with
      | .owned x => .finish (.create .shared Owned.handles x (v a "s") (0, 2))
      | _ => .outside "not a handle",
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 3))),
    fun a => .consume (v a "s1") fun h => .finish (.start (1, 0) [("s", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 5))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, []⟩ (handleOf fun t =>
      .finish (.share t (v a "g") (0, 6)))),
    fun _ => .finish (.atomicEnd (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun a => .finish (.scopeExit [] [(v a "g", Owned.handles), (v a "s", Owned.handles)] (0, 9)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, []⟩ (handleOf fun t =>
      .finish (.share t (v a "g") (1, 2)))),
    fun _ => .finish (.atomicEnd (1, 3)),
    fun a => .finish (.scopeExit [] [(v a "g", Owned.handles), (v a "s", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ]
]⟩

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
