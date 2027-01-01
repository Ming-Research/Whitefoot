module

public import Whitefoot.OwnProofs.ExitFacts

/-!
# Part L4, block E: the stacks at a scope exit

The row before a scope exit can write an object's state. To transport
the other stacks across the row, the objects their frames need must be
held by those strands, exclusively [SHARE-3].
-/

@[expose] public section


namespace Kernel

/-- In a body with atomic events, a backedge from a labelled node carries
its output to the head, including the case of a closed statement. -/
theorem Body.openAfter_backedge {Ty : Type} {b : Body Ty} {j k : Nat} {node : Node Ty}
    {o : Option String} (closed : b.atomicsClosed = true) (atomic : b.hasAtomic = true)
    (atNode : b.nodes[j]? = some node) (label : (b.opensOnEntry[j]?).bind id = some o)
    (back : node.back = some k) :
    ∃ out, node.openAfter o = some out ∧ (b.opensOnEntry[k]?).bind id = some out := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
  have check := List.all_eq_true.mp closed j (List.mem_range.mpr lt)
  simp only [label, atNode, Option.bind_some, back] at check
  cases ho : node.openAfter o with
  | none => simp [ho] at check
  | some out =>
    refine ⟨out, rfl, ?_⟩
    cases hk : (b.opensOnEntry[k]?).bind id with
    | none => simp [ho, hk, atomic] at check
    | some head =>
      simp only [ho, hk, Bool.and_eq_true, beq_iff_eq] at check
      rw [check.2]

namespace ExitFacts

/-- The bindings `ys` of activation `act` reference the states of `objects`,
the target's `x` the first's, and each of `objects` is one of theirs: two
bindings may name one object. A strand writes the first object it holds alone
(`StrandReach.writeHolding`). -/
structure NamesAll (store : Store) (act : ActId) (x : String) (ys : List String) (objects : List ObjId) : Prop where
  target : ∃ o, objects.head? = some o ∧ store.root? (.binding act x) = some (.ref ⟨.state o, []⟩)
  each : ∀ y ∈ ys, ∃ o ∈ objects, store.root? (.binding act y) = some (.ref ⟨.state o, []⟩)
  all : ∀ o ∈ objects, ∃ y ∈ ys, store.root? (.binding act y) = some (.ref ⟨.state o, []⟩)

/-- A begin the control `controlMatches` admits ends a node whose last event begins the
statement, whose target's binding references the target and whose bindings name the
objects the statement holds. -/
theorem begin_ctl {P Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId}
    {o : ObjId} {hd : Atomic} {n : P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act (.atomicBegin o hd n) = true) :
    ∃ x h g, evs.getLast? = some (Ev.atomicBegin x h g) ∧
      NamesAll store act x (Ev.atomicBegin x h g).begun (hd.held o) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases hl : evs.getLast? with
  | none => simp [hl] at hc
  | some e =>
    cases e
    case atomicBegin x h g =>
      simp only [hl, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, ⟨⟨root, _⟩, len, zips⟩, _⟩ := hc
      have fellow : ∀ {y q i}, ((y, q), i) ∈ g.beside.zip hd.beside →
          store.root? (.binding act y) = some (.ref ⟨.state i, []⟩) := by
        intro y q i mem
        have both := List.all_eq_true.mp zips _ mem
        simp only [Bool.and_eq_true, beq_iff_eq] at both
        exact both.1
      refine ⟨x, h, g, rfl, ⟨o, rfl, root⟩, fun y hy => ?_, fun i hi => ?_⟩
      · rcases Ev.mem_begun.mp hy with rfl | ⟨q, mem⟩
        · exact ⟨o, hd.target_mem_held o, root⟩
        · obtain ⟨i, hi, both⟩ := zip_of_left len mem
          exact ⟨i, Atomic.mem_held.mpr (.inr hi), fellow both⟩
      · rcases Atomic.mem_held.mp hi with rfl | mem
        · exact ⟨x, Ev.target_begun x h g, root⟩
        · obtain ⟨⟨y, q⟩, hy, both⟩ := zip_of_right len mem
          exact ⟨y, Ev.mem_begun.mpr (.inr ⟨q, hy⟩), fellow both⟩
    all_goals simp [hl] at hc

/-- Read the label at each frame's current point, including a caller's
resume point. A frame with an open statement accounts for all the strand
holds, the objects the statement's bindings name, and leaves none for older frames. A closed frame or a body
without atomic events passes the holding down to its callers, and so does a
frame of a library body, whose points have no node. -/
def stackHolding {C P Ty : Type} (R : SeqRun C P Ty) (store : Store) :
    List (Frame P) → List ObjId → Prop
  | [], objects => objects = []
  | f :: rest, objects =>
    (R.nodeOf f.point = none ∧ stackHolding R store rest objects) ∨
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      if b.hasAtomic then
        match (b.opensOnEntry[j]?).bind id with
        | none => False
        | some none => stackHolding R store rest objects
        | some (some x) =>
          NamesAll store f.act x (b.statementBinders x) objects ∧ stackHolding R store rest []
      else stackHolding R store rest objects

/-- The origin of a state selection is a held object. Binding origins
and their activation order are separate facts in `ExitStackOrigins`. -/
def stateHeld (objects : List ObjId) : Root → Prop
  | .state o => o ∈ objects
  | _ => True

/-- Include the captured base of a range even when it has no elements, and
the key sets the reference depends on. -/
def selectionHeld (store : Store) (objects : List ObjId) (act : ActId) (x : String) : Prop :=
  ∀ held ts, store.root? (.binding act x) = some held → held.targets = some ts →
    rootsOf ts held.support (stateHeld objects)

/-- The selections read by frame agreement at a node. Entry copies are
read for parameters reached by the row. -/
def frameStatesHeld {Ty : Type} (store : Store) (objects : List ObjId) (act : ActId)
    (b : Body Ty) (a : AState Ty) : Prop :=
  let held := selectionHeld store objects act
  (∀ h ∈ a.holders, h.invalid = none → held h.name) ∧
  ∀ x t, (x, t, .ref) ∈ b.params → b.inRow x = true → held (entryName x)

end ExitFacts

/-- A waiting guard is still at the begin node. Its binder already names
the object, but the strand acquires it only on taking effect. After the
end, the binding may remain in the store until its scope exits [SHARE-2].
Only the open statement owns the holding, exclusive across strands. -/
def AtomicStackHolds : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) {now : Prop} {K : Machine P → Prop}
    (m : Machine P) (s : StrandId) (st : Strand P),
    R.ReachedOver now K m → m.ended = none → m.strand? s = some st →
    ExitFacts.stackHolding R m.store st.frames st.holding ∧
    (∀ o h seen next, st.mode = .atomic o h seen next → st.holding = []) ∧
    ∀ t other, t ≠ s → m.strand? t = some other → ∀ o ∈ st.holding, o ∉ other.holding

/-- Each running or waiting frame uses only its strand's held states for
its valid references, entry and argument selections and saved destinations
(including the return of an in-place update). -/
def StateRootsHeld : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) {now : Prop} {K : Machine P → Prop}
    (m : Machine P) (s : StrandId) (st : Strand P),
    R.ReachedOver now K m → m.ended = none → m.strand? s = some st →
    ∀ f ∈ st.frames,
      (∀ d ∈ f.dests, ExitFacts.stateHeld st.holding d.root) ∧
      ExitFacts.atFrame R f (ExitFacts.frameStatesHeld m.store st.holding f.act)

/-- The place the outcome of a host call goes to is in no state but one the
strand that waits for it holds [HOST-2, SHARE-2]. -/
def AwaitedStatesHeld : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (m : Machine P) (s : StrandId) (st : Strand P),
    R.Reached m → m.ended = none → m.strand? s = some st →
    ∀ d ∈ st.awaited, ExitFacts.stateHeld st.holding d.root

/-- The acting row and scope end preserve the running and waiting frames
of every other strand, with the releases it actually owes. -/
def OtherExitStacksAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List String) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) →
    m'.ended = none → ∀ t other, t ≠ s → m'.strand? t = some other →
      R.StackAgrees m' other.awaited (pendingPlaces other.pending) other.frames

end Kernel
