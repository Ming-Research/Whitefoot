import Whitefoot.OwnProofs.Interface

/-!
# Part L4, block E: the origins of references and pending work

The two step proofs use these statements about a realized execution. At a
step they have agreement at its source (`StepFrom`). The intermediate store
and trace after a row belong to `afterRow`, before the control takes effect.
-/

namespace Kernel
namespace ExitFacts

/-- A reference selects its targets and, even for an empty range, its base.
It also depends on the key sets that selected its entries, which a scope
end of their roots ends as well (`RefSupport.endedBy`) [REF-2, PRE-1]. The
predicate on roots applies to all of them. -/
def rootsOf (ts : List Place) (support : RefSupport) (allowed : Root → Prop) : Prop :=
  (∀ q ∈ ts, allowed q.root) ∧ ∀ q ∈ support.places, allowed q.root

/-- The last binding of `r` records the selection now held there. The lower
bound on its index distinguishes a new handoff from a previous binding of
the very same reference. -/
def recorded (trace : History) (start : Nat) (r : Root) (ts : List Place) (support : RefSupport) : Prop :=
  ∃ i, start ≤ i ∧ lastBind trace r = some (i, ts, support) ∧
    ∃ e, trace[i]? = some e ∧ e.kind = .refBind r ts support

/-- For each holder still valid in the analysis, relate its actual selection
to the record that `refValid` checks. Both the holder and its selection must
lie in the allowed roots. -/
def records {Ty : Type} (store : Store) (trace : History) (act : ActId) (a : AState Ty)
    (allowed : Root → Prop) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none →
    let r := Root.binding act h.name
    allowed r ∧ ∀ held ts, store.root? r = some held → held.targets = some ts →
      recorded trace 0 r ts held.support ∧ rootsOf ts held.support allowed

/-- An activation can reach its own bindings and those of older activations
the same strand runs, named constants and shared state [SHARE-2]. This bound
on roots does not establish the lifetime of a shared object. -/
def accessible (ord : ActOrder) (act : ActId) : Root → Prop
  | .binding a _ => ord.home a.1 = ord.home act.1 ∧ (a = act ∨ ord.rank a < ord.rank act)
  | .constant _ | .state _ => True
  | _ => False

theorem accessible.self {ord : ActOrder} {act : ActId} {x : String} : accessible ord act (.binding act x) :=
  ⟨rfl, .inl rfl⟩

/-- No binding an activation can reach has a greater rank. -/
theorem accessible.le {ord : ActOrder} {a act : ActId} {x : String} (h : accessible ord act (.binding a x)) :
    ord.rank a ≤ ord.rank act := by
  rcases h.2 with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt lt

/-- An activation can reach what an older one of its strand can. -/
theorem accessible.up {ord : ActOrder} {b act : ActId} {r : Root} (h : accessible ord b r)
    (home : ord.home b.1 = ord.home act.1) (lt : ord.rank b < ord.rank act) : accessible ord act r := by
  cases r with
  | binding a x => exact ⟨h.1.trans home, .inr (Nat.lt_of_le_of_lt h.le lt)⟩
  | _ => exact h

/-- A reference parameter's entry target and its next argument at a self
transfer can reach only older bindings, constants or shared state [FN-10].
This includes each key set the reference depends on [PRE-1]. -/
def parameterRoots {Ty : Type} (ord : ActOrder) (store : Store) (act : ActId) (b : Body Ty) : Prop :=
  ∀ (i : Nat) x t, b.params[i]? = some (x, t, .ref) →
    ∀ name ∈ [entryName x, tempName "arg" i], ∀ held ts,
      store.root? (.binding act name) = some held → held.targets = some ts →
      rootsOf ts held.support (fun r => accessible ord act r ∧ ∀ y, r ≠ .binding act y)

/-- Read the analysis at a frame's current node, including the resume node
of a caller and the destination of an exit with releases still pending. -/
def atFrame {C P Ty : Type} [DecidableEq Ty] (R : SeqRun C P Ty) (f : Frame P)
    (fact : Body Ty → AState Ty → Prop) : Prop :=
  ∀ fn j b a, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    R.stateAt fn j = some a → fact b a

/-- A pending binding release leaves the frame's live values, reference
bindings and selections, entry targets and argument temporaries alone.
When it consumes only a part, another release still covers that root for
`ownersLive`. -/
def bindingRelease {C P Ty : Type} [DecidableEq Ty] (R : SeqRun C P Ty) (store : Store)
    (f : Frame P) (p : Place) (tail : List Pending) : Prop :=
  ∃ x, p.root = .binding f.act x ∧
    (∀ y, x ≠ entryName y) ∧ (∀ i, x ≠ tempName "arg" i) ∧
    (p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root) ∧
    atFrame R f fun _ a =>
      x ∉ a.live ∧ ∀ h ∈ a.holders, h.invalid = none → h.name ≠ x ∧
        ∀ held ts, store.root? (.binding f.act h.name) = some held → held.targets = some ts →
          rootsOf ts held.support (· ≠ p.root)

end ExitFacts

/-- The strand has no redirects. The stack is newest first, and a waiting
frame's references cannot name bindings of a frame above it. -/
def ExitStackOrigins : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (m : Machine P) (s : StrandId) (st : Strand P),
    R.Reached m → m.ended = none → m.strand? s = some st →
    st.redirect = [] ∧ st.frames.Pairwise (fun f g => R.order.rank g.act < R.order.rank f.act) ∧
    ∀ f ∈ st.frames, ExitFacts.atFrame R f fun b a =>
      ExitFacts.parameterRoots R.order m.store f.act b ∧
      ExitFacts.records m.store m.trace f.act a (ExitFacts.accessible R.order f.act)

/-- After the row, the output state's surviving holders and the waiting
frames' holders have matching records disjoint from the coming scope end.
The running frame is still at the source point here. -/
def ScopeExitRecords : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (fn j : Nat) (o : AState Ty) (store : Store) (evs : List RowEvent) (ends : List String)
    (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.Reached m → R.Running m s st f → st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → R.outAt fn j = some o →
    R.result m st f = .ok store evs (.scopeExit ends rs n) →
    let trace := (m.afterRow s store evs).trace
    ExitFacts.records store trace f.act o (· ∉ ends.map (Root.binding f.act)) ∧
      ∀ g ∈ callers, ExitFacts.atFrame R g fun _ a =>
        ExitFacts.records store trace g.act a (· ∉ ends.map (Root.binding f.act))

/-- A self transfer binds each reference parameter again in this row.
Every earlier scope end precedes this binding, even for an unchanged target. -/
def TransferRecords : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat)
    (b : Body Ty) (node : Node Ty) (store : Store) (evs : List RowEvent) (n : P),
    R.Reached m → R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    R.prog[fn]? = some b → b.nodes[j]? = some node → node.transfers = true →
    R.result m st f = .ok store evs (.goto n) →
    let trace := (m.afterRow s store evs).trace
    ∀ (x : String) (t : Ty), (x, t, BindMode.ref) ∈ b.params →
      let r := Root.binding f.act x
      ∃ held ts, store.root? r = some held ∧ held.targets = some ts ∧
        ExitFacts.recorded trace m.trace.size r ts held.support ∧ refValid trace r = true

/-- Only the head of the work due matters for this step. Ends of life owe
no write to a receiver. Object releases consume whole object roots. A
context a whole statement started, returning a result no binding receives,
has no frame left: it releases that result, and the retirement of its last
activation is the last work it owes [WAIT-3]. A realized transfer is a jump,
so no other step queues a retirement. -/
def PendingHeadOrigin : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (m : Machine P) (s : StrandId) (st : Strand P) (head : Pending) (tail : List Pending),
    R.Reached m → m.ended = none → m.strand? s = some st → st.pending = head :: tail →
    match head with
    | .endOfLife _ receiver => receiver = none
    | .release p _ =>
      (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) ∨
      (∃ f callers, st.frames = f :: callers ∧ ExitFacts.bindingRelease R m.store f p tail) ∨
      ∃ a : ActId, st.frames = [] ∧ R.order.home a.1 = s ∧ p = discardedResultPlace a ∧ tail = [.drop a]
    | .drop a => st.frames = [] ∧ R.order.home a.1 = s ∧ tail = []

end Kernel
