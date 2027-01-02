module

public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.AttemptsRealized
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.SharesReached

/-!
# A row executed partway (part L4)

The proofs of the frame invariant speak of a row up to a cut between two events
of its node, which may have more events (`RowRun`), or of one that completed
(`RowWhole`). A row that is stuck completed only its first accesses, and what
the machine left there decides whether the next one is defined.
`RowPart` is a row cut after some of its accesses: the machine before it, the
store and the records at the cut, what the row does from there, and what it
attempted up to there and attempts next (`attemptRealizes`). Every cut of a
completed row that claims nothing but cells' words gives one (`RowPart.ofRun`), and so does
every cut of any row under `RowsAttemptTheirNode` (`RowPart.ofPrefix`), so
what is proved of a `RowPart` holds of both.

The three statements at the end give `RowStopsExcluded` once a row's first
access of an event is known to be defined from what the store holds before the
event: what it holds there (`PartBoundariesHold`), an
event's accesses past its first (`LaterAccessesDefined`) and a guard's reads
(`GuardReadsDefined`).
`OwnProofs/RowStops.lean` composes them. `OwnProofs/PartBoundaries.lean` proves
what the store holds, `OwnProofs/LaterAccesses.lean` an event's later accesses
and `OwnProofs/GuardReads.lean` a guard's. None says that the row completes.
-/

@[expose] public section


namespace Kernel

/-! ## Cuts of a row -/

section
variable {P : Type} {r : StrandReach} {start row next : Row P} {initial s t : Store} {acc added : List RowEvent}
  {a : Access}

/-- A row runs as what is left of it does after its first access. -/
theorem RowAdvance.runs (h : RowAdvance r row s a added next t) (acc : List RowEvent) :
    execRow r row s acc = execRow r next t (acc ++ added) := by
  cases h with
  | read ha hd hg => subst a; simp only [execRow, hd, hg]
  | consume ha hd hg hp => subst a; simp only [execRow, hd, hg, hp]
  | write ha hd hp => subst a; simp only [execRow, hd, hp]
  | claim ha hd hg hu hp =>
    subst a
    rw [execRow]
    simp only [hd, hg, hu]
    split at hp
    · cases hp; rfl
    · dsimp only at hp ⊢
      rw [hp]

/-- An access the row made is the one it attempted, and a write that is no
claim leaves the value attempted. -/
theorem RowAdvance.attempted (move : RowAdvance r row s a added next t) :
    ∃ value, row.attempt r = .access a value ∧
      (a.kind = .write → a.claim = false → ∃ v, value = some v ∧ s.put a.place (some v) = some t) := by
  cases move with
  | read ha hd hg =>
    subst ha
    exact ⟨none, rfl, fun k => by simp at k⟩
  | consume ha hd hg hp =>
    subst ha
    exact ⟨none, rfl, fun k => by simp at k⟩
  | write ha hd hp =>
    subst ha
    exact ⟨some _, rfl, fun _ _ => ⟨_, rfl, hp⟩⟩
  | claim ha hd hg hu hp =>
    subst ha
    exact ⟨none, rfl, fun _ c => by simp at c⟩

/-- What a store keeps through every access of a row it keeps to a cut. -/
theorem RowPrefix.keeps {Q : Store → Prop} (path : RowPrefix r start initial row s acc) (entry : Q initial)
    (step : ∀ {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent},
      RowAdvance r row s a added next t → Q s → Q t) : Q s := by
  induction path with
  | entry => exact entry
  | step _ move ih => exact step move ih

/-- A check of all a row attempts holds of all that is left of it at a cut. -/
theorem RowPrefix.attemptsAll {check : Row P → Store → List RowEvent → Bool}
    (path : RowPrefix r start initial row s acc) (h : start.attemptsAll r check initial [] = true) :
    row.attemptsAll r check s acc = true := by
  induction path with
  | entry => exact h
  | step _ move ih =>
    cases move with
    | read ha hd hg =>
      subst ha
      simp only [Row.attemptsAll, hd, hg, Bool.and_eq_true] at ih
      exact ih.2
    | consume ha hd hg hp =>
      subst ha
      simp only [Row.attemptsAll, hd, hg, hp, Bool.and_eq_true] at ih
      exact ih.2
    | write ha hd hp =>
      subst ha
      simp only [Row.attemptsAll, hd, hp, Bool.and_eq_true] at ih
      exact ih.2
    | claim ha hd hg hu hp =>
      subst ha
      simp only [Row.attemptsAll, hd, hg, hu, Bool.and_eq_true] at ih
      split at hp
      · cases hp
        exact ih.2
      · dsimp only at hp ih
        rw [hp] at ih
        exact ih.2

/-- It holds at the cut itself. -/
theorem Row.attempts_here {check : Row P → Store → List RowEvent → Bool}
    (h : row.attemptsAll r check s acc = true) : check row s acc = true := by
  cases row <;> simp only [Row.attemptsAll] at h <;> first
    | exact h
    | exact (Bool.and_eq_true_iff.mp h).1

/-- Whether what row `row` does first is defined in store `s`: an access goes
on, and a reason the row gives is none of chapter 7's. -/
def Row.StartsDefined (r : StrandReach) (row : Row P) (s : Store) : Prop :=
  match row.attempt r with
  | .access a _ => ∃ added next t, RowAdvance r row s a added next t
  | .outside why => stuckOwner why ≠ some .ownership
  | .finish => True

/-- A preparation can advance through all its reads. The target of
the saved reference need not be accessible through it. -/
inductive Row.Prepared {P : Type} (r : StrandReach) (s : Store) : Row P → Prop where
  | finish (ctl : Control P) : Prepared r s (.finish ctl)
  | read {p : Place} {k : Held → Row P} {v : Held}
      (allowed : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding = true)
      (found : s.get? (p.redirectBy r.redirect) = some v)
      (ref : v.targets.isSome = true) (rest : Prepared r s (k v)) : Prepared r s (.read p k)

theorem Row.Prepared.advance {x : Row P} (h : Row.Prepared r s x)
    (move : RowAdvance r x s a added next t) : Row.Prepared r t next := by
  cases h with
  | finish => cases move
  | read _ got _ rest =>
    cases move with
    | read eq _ lookup =>
      subst eq
      obtain rfl := Option.some.inj (got.symm.trans lookup)
      exact rest

theorem Row.Prepared.starts (h : Row.Prepared r initial start)
    (path : RowPrefix r start initial row s acc) : row.StartsDefined r s := by
  have remaining : Row.Prepared r s row := by
    induction path with
    | entry => exact h
    | step _ move ih => exact ih.advance move
  cases remaining with
  | finish => exact True.intro
  | read allowed found _ _ => exact ⟨_, _, _, RowAdvance.read rfl allowed found⟩

/-- What is left of a row runs as the row does. -/
theorem RowPrefix.runs (path : RowPrefix r start initial row s acc) :
    execRow r start initial [] = execRow r row s acc := by
  induction path with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

/-- A row each of whose cuts goes on comes to its end, or gives a reason of its
own. -/
theorem Row.comes_to_end (goes : ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix r start initial row s acc → row.StartsDefined r s) :
    ∀ (row : Row P) (s : Store) (acc : List RowEvent), RowPrefix r start initial row s acc →
      ∃ last t all, RowPrefix r start initial last t all ∧
        ((∃ ctl, last = .finish ctl) ∨ ∃ why, last = .outside why) := by
  intro row
  induction row with
  | read p k ih =>
    intro s acc path
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.read p k) s _ added next t := goes _ _ _ path
    have path' := RowPrefix.step path move
    cases move with
    | read => exact ih _ _ _ path'
  | consume p k mark ih =>
    intro s acc path
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.consume p k mark) s _ added next t :=
      goes _ _ _ path
    have path' := RowPrefix.step path move
    cases move with
    | consume => exact ih _ _ _ path'
  | write p v next ih =>
    intro s acc path
    obtain ⟨added, next', t, move⟩ : ∃ added next' t, RowAdvance r (.write p v next) s _ added next' t :=
      goes _ _ _ path
    have path' := RowPrefix.step path move
    cases move with
    | write => exact ih _ _ path'
  | claim p u k ih =>
    intro s acc path
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.claim p u k) s _ added next t := goes _ _ _ path
    have path' := RowPrefix.step path move
    cases move with
    | claim => exact ih _ _ _ path'
  | outside w => exact fun _ _ path => ⟨_, _, _, path, .inr ⟨w, rfl⟩⟩
  | finish c => exact fun _ _ path => ⟨_, _, _, path, .inl ⟨c, rfl⟩⟩

/-- A row each of whose cuts goes on is stuck for no reason of chapter 7's. -/
theorem Row.not_stuck (goes : ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix r start initial row s acc → row.StartsDefined r s) :
    ∀ (row : Row P) (s : Store) (acc : List RowEvent), RowPrefix r start initial row s acc →
      ∀ why, execRow r row s acc = .stuck why → stuckOwner why ≠ some .ownership := by
  intro row
  induction row with
  | read p k ih =>
    intro s acc path why stuck
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.read p k) s _ added next t := goes _ _ _ path
    rw [move.runs acc] at stuck
    have path' := RowPrefix.step path move
    cases move with
    | read => exact ih _ _ _ path' why stuck
  | consume p k mark ih =>
    intro s acc path why stuck
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.consume p k mark) s _ added next t :=
      goes _ _ _ path
    rw [move.runs acc] at stuck
    have path' := RowPrefix.step path move
    cases move with
    | consume => exact ih _ _ _ path' why stuck
  | write p v next ih =>
    intro s acc path why stuck
    obtain ⟨added, next', t, move⟩ : ∃ added next' t, RowAdvance r (.write p v next) s _ added next' t :=
      goes _ _ _ path
    rw [move.runs acc] at stuck
    have path' := RowPrefix.step path move
    cases move with
    | write => exact ih _ _ path' why stuck
  | claim p u k ih =>
    intro s acc path why stuck
    obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance r (.claim p u k) s _ added next t := goes _ _ _ path
    rw [move.runs acc] at stuck
    have path' := RowPrefix.step path move
    cases move with
    | claim => exact ih _ _ _ path' why stuck
  | outside w =>
    intro s acc path why stuck
    simp only [execRow, RowResult.stuck.injEq] at stuck
    subst stuck
    exact goes _ _ _ path
  | finish c =>
    intro s acc _ why stuck
    simp [execRow] at stuck

end

/-! ## A node's accesses, event by event -/

section
variable {Ty : Type} [DecidableEq Ty]

/-- The accesses of a run of events are those of its first events, then those
of the rest in the state the first leave. -/
theorem nodeAccessesFrom_append (kw : ReadWidths) (c : Ctx Ty) : ∀ (xs ys : List (Ev Ty)) (k : Nat) (st : AState Ty),
    nodeAccessesFrom kw c k st (xs ++ ys) = nodeAccessesFrom kw c k st xs ++
      nodeAccessesFrom kw c (k + xs.length) (xs.foldl (fun s e => (evStep c s e).1) st) ys
  | [], _, _, _ => rfl
  | x :: xs, ys, k, st => by
    rw [List.cons_append, nodeAccessesFrom, nodeAccessesFrom, nodeAccessesFrom_append kw c xs ys, List.append_assoc,
      List.length_cons, List.foldl_cons, show k + 1 + xs.length = k + (xs.length + 1) by omega]

/-- The event an access of a node belongs to, and its place among the event's
accesses. -/
theorem nodeAccesses_at (kw : ReadWidths) (c : Ctx Ty) : ∀ (es : List (Ev Ty)) (k : Nat) (st : AState Ty) (n : Nat) (sa : SAccess Ty),
    (nodeAccessesFrom kw c k st es)[n]? = some sa →
    ∃ pre e post left right, es = pre ++ e :: post ∧
      evAccesses kw c (pre.foldl (fun s e => (evStep c s e).1) st) (k + pre.length) e = left ++ sa :: right ∧
      n = (nodeAccessesFrom kw c k st pre).length + left.length
  | [], _, _, _, _, h => by simp [nodeAccessesFrom] at h
  | e :: es, k, st, n, sa, h => by
    rw [nodeAccessesFrom] at h
    by_cases lt : n < (evAccesses kw c st k e).length
    · rw [List.getElem?_append_left lt] at h
      obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp h
      refine ⟨[], e, es, (evAccesses kw c st k e).take n, (evAccesses kw c st k e).drop (n + 1), rfl, ?_, ?_⟩
      · rw [← eq]
        simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
        rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
      · simp only [nodeAccessesFrom, List.length_nil, Nat.zero_add, List.length_take]
        omega
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨pre, x, post, left, right, split, inside, count⟩ := nodeAccesses_at kw c es (k + 1) _ _ _ h
      refine ⟨e :: pre, x, post, left, right, by rw [split]; rfl, ?_, ?_⟩
      · rw [List.foldl_cons, List.length_cons, show k + (pre.length + 1) = k + 1 + pre.length by omega]
        exact inside
      · rw [nodeAccessesFrom, List.length_append]
        omega

end

/-! ## A row cut after some of its accesses -/

/-- A row of a realized run up to a cut: the machine it starts in, with the
analysis's state on entry to its node, and the store, the records and the
rest of the row at the cut. `attempts` is of the whole row, completed or
stuck. -/
structure RowPart (C P Ty : Type) [Code C P] [DecidableEq Ty] where
  R : SeqRun C P Ty
  m : Machine P
  strand : StrandId
  st : Strand P
  f : Frame P
  fn : Nat
  j : Nat
  b : Body Ty
  node : Node Ty
  input : AState Ty
  row : Row P
  store : Store
  events : List RowEvent
  reached : R.Reached m
  running : R.Running m strand st f
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  atNode : b.nodes[j]? = some node
  state : R.stateAt fn j = some input
  path : RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row store events
  attempts : (Code.rowAt R.code f.point f.act).attemptsAll st.reach
    (attemptRealizes (ctxAt R.tc (R.pr fn) b j) R.prog R.nodeOf st.reach st.frames (R.val m f) m.store f.act
      (rowStoreBefore R.code m st f) input node) m.store [] = true
  agrees : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] input = true
  shared : ∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G input
  history : R.AgreedRun m

namespace RowPart

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The same row cut elsewhere. -/
def cut (d : RowPart C P Ty) {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) : RowPart C P Ty :=
  { d with row, store := s, events := acc, path }

/-- A cut of a completed row that claims nothing but cells' words. -/
def ofRun (d : RowDone C P Ty) (marked : ∀ (i : Nat) x sa, (RowEvent.accesses d.events)[i]? = some x →
      (nodeAccesses (keyWidths (d.R.val d.m d.f)) (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs)[i]? = some sa →
        x.claim = true → sa.isWord = true)
    {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) : RowPart C P Ty where
  R := d.R
  m := d.m
  strand := d.strand
  st := d.st
  f := d.f
  fn := d.fn
  j := d.j
  b := d.b
  node := d.node
  input := d.input
  row := row
  store := s
  events := acc
  reached := d.reached
  running := d.running
  point := d.point
  body := d.body
  atNode := d.atNode
  state := d.state
  path := path
  attempts := by
    have at_ := d.nodeAtRow
    rw [d.full] at at_
    exact attempts_of_realized d.R d.reached d.running d.point at_ d.ran marked
  agrees := d.agrees
  shared := d.shared
  history := d.history

variable {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
  {b : Body Ty} {node : Node Ty} {input : AState Ty} {row : Row P} {u : Store} {acc : List RowEvent}

/-- A running frame is at a node the analysis reached. -/
theorem node_of (reached : R.Reached m) (run : R.Running m s st f) :
    ∃ fn j b node input, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      R.stateAt fn j = some input := by
  obtain ⟨fn, j, point, real⟩ := realizes_at reached.1 run
  have there : ∃ c a node, nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    unfold stepRealizes stepRealizesAt at real
    cases h : nodeAt? R.tc R.prog R.pr fn j with
    | none => simp [h] at real
    | some x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩
  obtain ⟨c, a, node, here⟩ := there
  obtain ⟨b, body, entry, atNode, _⟩ := nodeAt?_some here
  exact ⟨fn, j, b, node, a, point, body, atNode, Realized.stateAt_of body entry⟩

/-- The attempts of this row alone, including attempts before a stop. -/
def FrameAttempts (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) : Prop :=
  ∀ fn j c a node,
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach st.frames (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node) m.store [] = true

/-- A cut of a row that attempts what its node does, whether or not it
completes. -/
def ofFramePrefix (reached : R.Reached m) (attempt : FrameAttempts R m st f) (run : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : R.stateAt fn j = some input)
    (path : RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row u acc) : RowPart C P Ty where
  R := R
  m := m
  strand := s
  st := st
  f := f
  fn := fn
  j := j
  b := b
  node := node
  input := input
  row := row
  store := u
  events := acc
  reached := reached
  running := run
  point := point
  body := body
  atNode := atNode
  state := state
  path := path
  attempts := attempt fn j (ctxAt R.tc (R.pr fn) b j) input node point
    (by simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt])
  agrees := by
    obtain ⟨callers, frames⟩ := run.2.2.2.2.2
    exact (SharesKept.agrees_top (allAgree_of_agreeing returnAgrees R m reached).agree run frames point body state).1
  shared := SeqRun.shares_of_running (allAgree_of_agreeing returnAgrees R m reached).share run point body state
  history := allAgree_of_agreeing returnAgrees R m reached

def ofPrefix (reached : R.Reached m) (attempt : R.RowsAttemptTheirNode) (run : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : R.stateAt fn j = some input)
    (path : RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row u acc) : RowPart C P Ty :=
  ofFramePrefix reached (fun k i c a nd => attempt m s st f k i c a nd run) run point body atNode state path

/-- The context the node's events are judged in. -/
def context (d : RowPart C P Ty) : Ctx Ty := ctxAt d.R.tc (d.R.pr d.fn) d.b d.j

/-- The number of reads of each key a subscript names, by the frame's values
(`keyWidths`). -/
abbrev widths (d : RowPart C P Ty) : ReadWidths := keyWidths (d.R.val d.m d.f)

/-- The analysis's state after the events `pre` of the node. -/
def after (d : RowPart C P Ty) (pre : List (Ev Ty)) : AState Ty :=
  pre.foldl (fun s e => (evStep d.context s e).1) d.input

/-- How many accesses the row has made at the cut. -/
def made (d : RowPart C P Ty) : Nat := (RowEvent.accesses d.events).length

/-- The cut is after the accesses of the events `pre` and before any of the
next event that makes one. -/
def At (d : RowPart C P Ty) (pre : List (Ev Ty)) : Prop :=
  pre <+: d.node.evs ∧ d.made = (nodeAccesses d.widths d.context d.input pre).length

variable (d : RowPart C P Ty)

theorem nodeAtRow : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, context, ctxAt]

theorem formed : nodeFormed d.context d.input d.node.evs = true :=
  nodeFormed_of_programFormed d.reached.1.2.1 d.nodeAtRow

/-- An event of the node is accepted in the state before it. -/
theorem clean {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) :
    (evStep d.context (d.after pre) e).2 = [] :=
  event_not_rejected d.reached.1.1 d.nodeAtRow pre e post split

/-- What the row does next is its node's next access, or a reason not of
chapter 7's, or its end. -/
theorem here : attemptRealizes d.context d.R.prog d.R.nodeOf d.st.reach d.st.frames (d.R.val d.m d.f) d.m.store
    d.f.act (rowStoreBefore d.R.code d.m d.st d.f) d.input d.node d.row d.store d.events = true :=
  Row.attempts_here (d.path.attemptsAll d.attempts)

/-- The node's access the next one of the row realizes. Only an access of a
cell's word is a claim [SHARE-3]. -/
theorem next {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value) :
    ∃ sa, (a.claim = true → sa.isWord = true) ∧
      (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store d.store d.f.act [a.place] a sa = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
        a sa = true ∧
      value.all (fun v => (nodeWriteAt d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f)
        (RowEvent.accesses d.events) 0 0 d.input d.node.evs d.made).any (·.stores d.R.tc v)) = true ∧
      (d.row.claimed d.st.reach d.store).all (fun v => (nodeWriteAt d.widths d.context
        (rowStoreBefore d.R.code d.m d.st d.f) (RowEvent.accesses d.events) 0 0 d.input d.node.evs d.made).any
          (·.stores d.R.tc v)) = true := by
  have h := d.here
  unfold attemptRealizes at h
  simp only [starts, Bool.and_eq_true] at h
  obtain ⟨sa, at_, fits⟩ := any_witness h.2
  simp only [Bool.and_eq_true] at fits
  obtain ⟨⟨⟨⟨mark, matched⟩, held⟩, stores⟩, claims⟩ := fits
  exact ⟨sa, fun claim => by simpa [claim] using mark, at_, matched, held, stores, claims⟩

omit [DecidableEq Ty] in
/-- An access that realizes one of storage is no claim. -/
theorem _root_.Kernel.unclaimed {a : Access} {sa : SAccess Ty} (marked : a.claim = true → sa.isWord = true)
    (plain : sa.isWord = false) : a.claim = false :=
  Bool.eq_false_iff.mpr fun claim => by
    rw [marked claim] at plain
    cases plain

theorem outside {why : String} (starts : d.row.attempt d.st.reach = .outside why) :
    stuckOwner why ≠ some .ownership := by
  have h := d.here
  unfold attemptRealizes at h
  simp only [starts, Bool.and_eq_true] at h
  simpa using h.2

/-- The selections whose operand the row has read took their variants. -/
theorem variants : variantsHeldTo d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f) (RowEvent.accesses d.events)
    0 0 d.input d.node.evs = true := by
  have h := d.here
  unfold attemptRealizes at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem consts : ConstantsKept.ConstsSame d.m.store d.store :=
  d.path.keeps (Q := ConstantsKept.ConstsSame d.m.store) (ConstantsKept.ConstsSame.refl _) fun move h => h.trans (RowFormedStep.advance_consts move)

/-- A constant has its type's shape at the cut. -/
theorem constant_fit {x : String} {t : Ty} (ty : d.R.rootTy d.st.frames d.store (.constant x) = some t) :
    holdsFitExcept d.R.tc d.store t ⟨.constant x, []⟩ [] = true :=
  constantsHeld_fit (constantsHeld_same d.consts (d.reached.2.2.1.constantsHeld d.reached.2.2.2.1)) ty

theorem acts : d.store.acts = d.m.store.acts :=
  d.path.keeps (Q := fun s => s.acts = d.m.store.acts) rfl fun move h => (RowFormedStep.advance_acts move).trans h

/-- The analysis's state at an event boundary of a node names live
owners and declared references alone. -/
theorem inv {pre : List (Ev Ty)} (inside : pre <+: d.node.evs) :
    RowOwners.RInv d.context (d.after pre) := by
  obtain ⟨entry, ok⟩ := RowOwners.node_facts d.reached.1 d.body d.atNode d.state
  exact entry.events (prog := d.R.prog) (fn := d.fn) fun e he =>
    ok e (inside.subset he)

/-- What the store holds at the boundary after the events `pre`: a value of
its type's shape in each live binding, each reached entry target and the
state of the statement open on entry; and, for each reference variable the
analysis holds valid, a reference one of its locations selects, of places
that exist and are parts of its type, or a descriptor word where it may name
one (`holderTyped`), with live key sets, valid by the trace. A
selected place that is a slot of a storage in the activation, or lies strictly
under a reached entry target or the open state, is one the storage counts
filled: a place exists where its slot is empty too [WIN-1]. Elsewhere outside
the activation the selection has its type's shape already (`selectedIn`). -/
structure Boundary (pre : List (Ev Ty)) : Prop where
  live : liveFit d.R.tc d.store d.b d.f.act [] (d.after pre) = true
  entries : entryTargetsFit d.R.tc d.store d.b d.f.act [] = true
  opened : ∀ x t q, x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) →
    boundState d.m.store d.f.act x = some q → holdsFitExcept d.R.tc d.store t q [] = true
  held : ∀ h ∈ (d.after pre).holders, h.invalid = none → ∃ w : RowSelection Ty,
    selectedIn d.R.tc (d.R.val d.m d.f) d.store (d.m.afterRow d.strand d.store d.events).trace
      (d.R.rootTy d.st.frames d.store) d.b d.f.act (rowEntryTargets d.m.store d.b d.f.act d.j) h w = true ∧
    w.held.qualified d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b h = true ∧
    w.loc.knownTyped d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.f.act = true ∧
    selectorRootsLive d.store w.held = true ∧
    ∀ q ∈ w.targets, OccupancyAsked d.m.store d.b d.f.act d.j q →
      slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true

/-- Every boundary of the row before an event that an execution of it reaches
holds what `Boundary` says. -/
def BoundariesHold : Prop :=
  ∀ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)), d.node.evs = pre ++ e :: post →
    ∀ (row : Row P) (s : Store) (acc : List RowEvent)
      (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc),
      (d.cut path).At pre → (d.cut path).Boundary pre

end

end RowPart

/-- Whether each read an evaluation of a guard's test makes in store `s` is
defined there, for a statement that holds `holding`, and none is of a one-word
cell, at which the evaluation would end. -/
def Test.ReadsDefined (holding : List ObjId) : Test → Store → Prop
  | .read p k, s => (∀ w, p.root ≠ .word w) ∧
      ∃ h, ({ kind := .read, place := p } : Access).defined s holding = true ∧ s.get? p = some h ∧
        ReadsDefined holding (k h) s
  | .result _, _ => True
  | .outside _, _ => True

/-- A guard whose reads are defined, and which gives no reason of chapter 7's
itself, is stuck for none. -/
theorem Test.not_stuck {holding : List ObjId} {check : Test → List Access → Bool}
    (own : ∀ why acc, check (.outside why) acc = true → stuckOwner why ≠ some .ownership) :
    ∀ (t : Test) (s : Store) (acc : List Access), t.attemptsAll holding check s acc = true →
      t.ReadsDefined holding s → ∀ why, evalTest holding t s acc = .error why → stuckOwner why ≠ some .ownership := by
  intro t
  induction t with
  | read p k ih =>
    intro s acc all reads why stuck
    obtain ⟨cell, h, defined, get, rest⟩ := reads
    cases root : p.root with
    | word w => exact absurd root (cell w)
    | _ =>
      simp only [evalTest, root, defined, get] at stuck
      simp only [Test.attemptsAll, root, defined, get, Bool.and_eq_true] at all
      exact ih h s _ all.2 rest why stuck
  | result b =>
    intro s acc _ _ why stuck
    simp [evalTest] at stuck
  | outside w =>
    intro s acc all _ why stuck
    simp only [evalTest, Except.error.injEq] at stuck
    subst stuck
    exact own _ _ (by simpa [Test.attemptsAll] using all)

/-! ## The parts of the rows' group -/

/-- OWN-1, OWN-17, REF-1, REF-2 and WIN-1: wherever a row has made the
accesses of the events before one of its node, whether or not it completes,
the store holds what the analysis says there (`RowPart.Boundary`). -/
def PartBoundariesHold : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowPart C P Ty),
    programPlacesNamed d.R.tc d.R.pr d.R.prog = true → d.BoundariesHold

/-- OWN-1, OWN-17, REF-2, WIN-1 and SHARE-2: each access of an event past its
first is defined, given what the store holds before each event. Its earlier
accesses may have emptied or written what it reads. A strand may write a
state only under a header that says so, which `HeadersMatchTheirStatements`
ties to the statement's handle. -/
def LaterAccessesDefined : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowPart C P Ty) (pre post : List (Ev Ty)) (e : Ev Ty),
    d.R.HeadersMatchTheirStatements →
    programPlacesNamed d.R.tc d.R.pr d.R.prog = true →
    readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true → d.BoundariesHold →
    d.node.evs = pre ++ e :: post → (nodeAccesses d.widths d.context d.input pre).length < d.made →
    d.made < (nodeAccesses d.widths d.context d.input (pre ++ [e])).length → d.row.StartsDefined d.st.reach d.store

/-- SHARE-2, OWN-17 and REF-2: where an atomic statement's guard is evaluated,
each of its reads is of a place that exists, holds a value and admits it, and
none is of a one-word cell. -/
def GuardReadsDefined : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId) (h : Atomic) (seen : List (Held × Nat))
    (next : P),
    R.Reached m → R.HeadersMatchTheirStatements →
    programPlacesNamed R.tc R.pr R.prog = true → m.ended = none → R.Calm m →
    m.strand? s = some st → st.pending = [] →
    st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers → (h.test (seen.map (·.1))).ReadsDefined (h.held o) m.store

end Kernel
