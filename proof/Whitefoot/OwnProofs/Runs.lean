module

public import Whitefoot.StatementHeaders
public import Whitefoot.Determinism

/-!
# The runs the invariants of part L4 are proved over

Chapter 7 reads a member that runs in order as the statement of the activation
that launched it [PAR-1]: in what it says of a run, that activation's own frame
goes from the launch to the first member's call, on to the next, and past the
last. The machine gives each member a frame and an activation of its own. So
the invariants are proved over a run (`SeqRun`) that gives its steps itself
(`SeqRun.Goes`): one path of an execution, each of its machines read so.

What the run's machines and steps are to the machine's own is `SeqRun.Sound`,
which each fact about a machine of the run carries (`SeqRun.At`). The
definitions below are those of `Realizes.lean`, `OwnStatements.lean`,
`StatementHeaders.lean` and `StopStatements.lean`, asked at the machines of the
run alone; `RunStops.lean` has those that speak of attempts and stops.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel

/-- How a run orders the activations of its machines. The machine names an
activation by an origin and a number of that origin. -/
structure ActOrder where
  /-- The strand that runs the activations of an origin. -/
  home : StrandId → StrandId
  /-- A number that grows up the stack of a strand. -/
  rank : ActId → Nat
  /-- None is below the first of the root context, which the entry's caller
  runs where it lends storage. -/
  first : ∀ a : ActId, rank ([], 0) ≤ rank a

/-- The order of the machine's own runs: each strand runs the activations of
its own origin, and their numbers grow up its stack. -/
def ActOrder.machine : ActOrder := ⟨id, (·.2), fun _ => Nat.zero_le _⟩

/-- The later activations of one origin have the greater ranks. The first
activation of an origin another strand runs is a member's, which no frame of a
stack runs, and nothing is said of it. -/
structure ActOrder.Lawful (ord : ActOrder) : Prop where
  rises : ∀ (s : StrandId) {j k : Nat}, j < k → (0 < j ∨ ord.home s = s) → ord.rank (s, j) < ord.rank (s, k)

theorem ActOrder.Lawful.mono {ord : ActOrder} (law : ord.Lawful) (s : StrandId) {j k : Nat} (le : j ≤ k)
    (some_ : 0 < j) : ord.rank (s, j) ≤ ord.rank (s, k) := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact Nat.le_of_lt (law.rises s lt (.inl some_))
  · exact Nat.le_refl _

/-- What a proof about a run is given: what `Realized` gives, the order of the
run's activations, the points at which it executes no row, and the steps of the
run. -/
structure SeqRun (C P Ty : Type) extends Realized C P Ty where
  order : ActOrder
  /-- Whether a frame at a point waits for the run to move it on: it is at the
  node whose statement follows, whose row runs at another point. -/
  idle : P → Bool
  /-- Whether a frame at a point is between two machines of the execution: the
  run puts several steps where the machine takes one, and its machines between
  them are none of the execution's. -/
  moving : P → Bool
  /-- The run goes from a machine to the next by a step of a source. -/
  Goes : Machine P → StepSource → Machine P → Prop

/-- Machines joined by steps `goes`. -/
inductive StepPath {P : Type} (goes : Machine P → StepSource → Machine P → Prop) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : StepPath goes m m
  | step (m m' m'' : Machine P) (src : StepSource) : goes m src m' → StepPath goes m' m'' → StepPath goes m m''

theorem StepPath.tail {P : Type} {goes : Machine P → StepSource → Machine P → Prop} {a b d : Machine P}
    {src : StepSource} (path : StepPath goes a b) : goes b src d → StepPath goes a d := by
  induction path with
  | refl m => exact fun h => .step m d d src h (.refl d)
  | step m m₁ m₂ t first _ ih => exact fun h => .step m m₁ d t first (ih h)

/-- `StepPath` of steps after each of which strand `s` has more than `d` frames
(`ReachesAbove`). -/
inductive PathAbove {P : Type} (goes : Machine P → StepSource → Machine P → Prop) (s : StrandId) (d : Nat) :
    Machine P → Machine P → Prop where
  | refl (m : Machine P) : PathAbove goes s d m m
  | step (m m' n : Machine P) (src : StepSource) :
      goes m src m' → (∀ st, m'.strand? s = some st → d < st.frames.length) →
      PathAbove goes s d m' n → PathAbove goes s d m n

/-- The frozen objects of which the caller of the run's entry keeps a handle in
storage the entry does not write (`lentObjects`). -/
noncomputable def Realized.lent {C P Ty : Type} [Code C P] (R : Realized C P Ty) : ObjId → Bool :=
  lentObjects R.prog[0]? (Code.entryStart (P := P) R.code)

namespace SeqRun

section
variable {C P Ty : Type}

noncomputable abbrev lent [Code C P] (R : SeqRun C P Ty) : ObjId → Bool :=
  R.toRealized.lent

/-- The run goes from one machine to another. -/
def Passes (R : SeqRun C P Ty) : Machine P → Machine P → Prop := StepPath R.Goes

/-- The run goes from one machine to another with strand `s` deeper than `d`
frames all the way. -/
def PassesAbove (R : SeqRun C P Ty) (s : StrandId) (d : Nat) : Machine P → Machine P → Prop :=
  PathAbove R.Goes s d

variable [Code C P]

/-- No strand is between two machines of the execution. -/
def Calm (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ x ∈ m.strands, ∀ (f : Frame P) (rest : List (Frame P)), x.frames = f :: rest → R.moving f.point = false

/-- The reason the row of a point at which a run executes none is not defined. -/
def whyIdle : String := "a point at which a run executes no row"

/-- What holds of the points at which a run executes no row: no row is defined
there, for a reason that is none of the machine's, each is at a node of the
program, and the program is not entered at one. -/
structure Idles (R : SeqRun C P Ty) : Prop where
  row : ∀ (pt : P) (act : ActId), R.idle pt = true → Code.rowAt R.code pt act = .outside whyIdle
  node : ∀ pt : P, R.idle pt = true →
    ∃ fn j b, R.nodeOf pt = some (fn, j) ∧ R.prog[fn]? = some b ∧ j < b.nodes.length
  entry : R.idle (Code.entry R.code) = false
  moves : ∀ pt : P, R.moving pt = true → R.idle pt = true

/-- An internal name refers directly to a binding. A named copy instead
holds the reference read from the starter, including its full selection.
Copying it does not by itself license a read through it. -/
def MemberInput (store : Store) (a : ActId) (z : String × Held) : Prop :=
  (∃ y, z.2 = .ref (Place.binding a y)) ∨
  (store.root? (.binding a z.1) = some z.2 ∧ z.2.targets.isSome = true ∧
    ∀ r, rangeHeldOk (r, z.2) = true)

theorem MemberInput.reference {store : Store} {a : ActId} {z : String × Held}
    (h : MemberInput store a z) : z.2.targets.isSome = true := by
  rcases h with ⟨y, eq⟩ | copied
  · rw [eq]
    rfl
  · exact copied.2.1

theorem MemberInput.ranged {store : Store} {a : ActId} {z : String × Held}
    (h : MemberInput store a z) (r : Root) : rangeHeldOk (r, z.2) = true := by
  rcases h with ⟨y, eq⟩ | copied
  · rw [eq]
    rfl
  · exact copied.2.2 r

/-- What a step of the run that is no step of the machine does, for the
running frame `f` of strand `s`, above the frames `rest`: the frame goes on in
`origin`, and `base` is the machine but for the strand's record. -/
inductive Shifts (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (f : Frame P) (rest : List (Frame P)) :
    StrandId → Machine P → Prop where
  /-- The frame goes on in another origin that its strand runs. -/
  | turn (origin : StrandId) (home : R.order.home origin = s)
      (used : ∀ o i, o ++ [i] <+: origin → i < (m.counts o).started) (under : s <+: origin)
      (longest : ∀ y ∈ m.strands, y.id <+: origin → y.id <+: s)
      (above : ∀ g ∈ f :: rest, R.order.rank g.act < R.order.rank (origin, (m.counts origin).acts)) :
      Shifts R m s f rest origin m
  /-- The origin counts one more overlap site and the machine notes its
  launch. -/
  | note (pt : P) :
      Shifts R m s f rest f.origin
        ((m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }).noteLaunch
          f.origin (m.counts f.origin).sites pt)
  /-- The new member receives direct bindings and copies of outer references. -/
  | begins (entry : P) (site i : Nat) (args : List (String × Held)) (names : (args.map (·.1)).Nodup)
      (refs : ∀ z ∈ args, MemberInput m.store f.act z)
      (home : R.order.home (f.origin ++ [(m.counts f.origin).started]) = s)
      (above : ∀ g ∈ f :: rest,
        R.order.rank g.act < R.order.rank (f.origin ++ [(m.counts f.origin).started], 0)) :
      Shifts R m s f rest f.origin
        ((inOrderMembers m f.origin site i [(entry, args)]).1.emit s
          (bindEvents (f.origin ++ [(m.counts f.origin).started], 0) args))
  /-- The activation of a member that has ended is dropped: no frame runs it
  and no strand owes its drop, and its bindings hold nothing whose release does
  work. -/
  | retires (member : f.origin ≠ s) (home : R.order.home f.origin = s) (there : (f.origin, 0) ∈ m.store.acts)
      (unheld : ∀ y ∈ m.strands, (∀ g ∈ y.frames, g.act ≠ (f.origin, 0)) ∧ Pending.drop (f.origin, 0) ∉ y.pending)
      (clean : (m.store.activation (f.origin, 0)).any Held.releaseWork = false)
      (above : ∀ g ∈ f :: rest, R.order.rank g.act < R.order.rank (f.origin, 0)) :
      Shifts R m s f rest f.origin
        ((m.emit s (activationEnd m (f.origin, 0))).dropActivation (f.origin, 0))

/-- A step of the run that is no step of the machine: the running frame of a
strand, at a point at which the run executes no row, goes on at a point of the
same node, and what else changes is what `Shifts` says. -/
structure Shift (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (m' : Machine P) where
  st : Strand P
  f : Frame P
  rest : List (Frame P)
  pt : P
  origin : StrandId
  base : Machine P
  live : m.ended = none
  found : m.strand? s = some st
  going : st.completed = false
  pending : st.pending = []
  mode : st.mode = .run
  frames : st.frames = f :: rest
  waits : R.idle f.point = true
  node : R.nodeOf pt = R.nodeOf f.point
  shifts : R.Shifts m s f rest origin base
  after : m' = base.setStrand { st with frames := { f with point := pt, origin } :: rest, pending := [],
                                        steps := st.steps + 1 }

/-- A step of a run: the machine's, or a shift of a strand. -/
inductive Steps (R : SeqRun C P Ty) (m : Machine P) : StepSource → Machine P → Prop where
  | honest {src : StepSource} {m' : Machine P} (step : stepAt R.code R.env m src = some m') : Steps R m src m'
  | shift {s : StrandId} {m' : Machine P} (shift : R.Shift m s m') : Steps R m (.strand s) m'

/-- Between the steps of a split launch or return, only the strand at an
idle point changes. A strand with a row to run is still at a machine of the
execution, where realization gives its node. -/
def Between (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  m.exhausted R.env = true ∧
    ∀ s st, m.strand? s = some st → ∀ f rest, st.frames = f :: rest → R.idle f.point = false →
      ∃ n, R.Passes (Machine.start R.code) n ∧ R.Passes n m ∧ R.Calm n ∧ n.ended = none ∧ n.strand? s = some st

/-- A self-tail transfer replaces a frame in its own origin. A member
running in a different origin can only make an ordinary call. For a run
without shifts, equality of the two homes already gives this equality. -/
def TailOrigins (R : SeqRun C P Ty) : Prop :=
  ∀ m : Machine P, R.Passes (Machine.start R.code) m → R.Calm m → m.ended = none →
    ∀ s st, m.strand? s = some st → st.pending = [] → st.mode = .run →
      ∀ f rest, st.frames = f :: rest → R.order.home f.origin = R.order.home f.act.1 →
        ∀ u es entry args rel, R.result m st f = .ok u es (.tail entry args rel) → f.origin = f.act.1

/-- What the run's machines and steps are to the machine's own: each strand
there runs the activations of its own origin, every step the run takes from
there is the machine's or a shift, and the machine's own step is one of a
machine of the execution. -/
def Sound (R : SeqRun C P Ty) : Prop :=
  (R.order.Lawful ∧ R.Idles ∧ R.TailOrigins) ∧ ∀ m : Machine P, R.Passes (Machine.start R.code) m →
    ((∀ x ∈ m.strands, R.order.home x.id = x.id) ∧ (R.Calm m ∨ R.Between m)) ∧
      ∀ src m', R.Goes m src m' → R.Steps m src m'

/-- `m` is a machine of the run. -/
def At (R : SeqRun C P Ty) (m : Machine P) : Prop := R.Sound ∧ R.Passes (Machine.start R.code) m

/-- `PassesThrough` of the run: it goes to `m` through its machine `m₀`. -/
def PassesThrough (R : SeqRun C P Ty) (m m₀ : Machine P) : Prop := R.At m₀ ∧ R.Passes m₀ m

/-- A machine the run stepped from before it reached `m` (`Kernel.StrictlyBefore`). -/
def StrictlyBefore (R : SeqRun C P Ty) (m u : Machine P) : Prop :=
  R.At u ∧ ∃ v src, R.Goes u src v ∧ R.Passes v m

/-- The machines of the run stepped from before `m` was reached and, where
`now` holds, `m` itself (`Kernel.PassedBy`). -/
def PassedBy (R : SeqRun C P Ty) (now : Prop) (m u : Machine P) : Prop :=
  R.StrictlyBefore m u ∨ (now ∧ u = m)

/-- Every machine on a path of the run to `m`, `m` included. -/
abbrev UpTo (R : SeqRun C P Ty) (m u : Machine P) : Prop := R.PassedBy True m u

/-- An edge on a path of the run to `m` (`Kernel.Crossed`). -/
def Crossed (R : SeqRun C P Ty) (m u : Machine P) (src : StepSource) (v : Machine P) : Prop :=
  R.At u ∧ R.Goes u src v ∧ R.Passes v m

theorem UpTo.of_path {R : SeqRun C P Ty} {m u : Machine P} (reach : R.At u) (path : R.Passes u m) : R.UpTo m u := by
  cases path with
  | refl => exact Or.inr ⟨trivial, rfl⟩
  | step _ v _ src step rest => exact Or.inl ⟨reach, v, src, step, rest⟩

omit [Code C P] in
theorem Passes.trans {R : SeqRun C P Ty} {a b d : Machine P} (first : R.Passes a b) (then_ : R.Passes b d) :
    R.Passes a d := by
  change StepPath R.Goes a b at first
  induction first with
  | refl => exact then_
  | step a b _ src step _ ih => exact .step _ _ _ src step (ih then_)

/-- The machine a step of the run leads to is one of the run. -/
theorem At.tail {R : SeqRun C P Ty} {m m' : Machine P} {src : StepSource} (h : R.At m) (goes : R.Goes m src m') :
    R.At m' :=
  ⟨h.1, h.2.tail goes⟩

theorem At.start {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) : R.At (Machine.start R.code) :=
  ⟨h.1, .refl _⟩

/-- The root context runs the activations of its own origin. -/
theorem At.root {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) : R.order.home [] = [] :=
  (h.1.2 _ (.refl _)).1.1 _ List.mem_cons_self

theorem At.lawful {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) : R.order.Lawful := h.1.1.1

theorem At.idles {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) : R.Idles := h.1.1.2.1

/-- A point whose row is defined is one at which the run executes rows. -/
theorem At.busy_row {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) {pt : P} {act : ActId} {reach : StrandReach}
    {s u : Store} {acc evs : List RowEvent} {ctl : Control P}
    (res : execRow reach (Code.rowAt R.code pt act) s acc = .ok u evs ctl) : R.idle pt = false := by
  cases idle : R.idle pt with
  | false => rfl
  | true =>
    rw [h.idles.row pt act idle] at res
    cases res

/-- A strand that owes nothing and steps from a point executes the row there. -/
theorem At.busy {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) {s : StrandId} {st : Strand P} {f : Frame P}
    {rest : List (Frame P)} (step : stepBy R.code R.env m s = some m') (found : m.strand? s = some st)
    (pending : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: rest) :
    R.idle f.point = false := by
  cases idle : R.idle f.point with
  | false => rfl
  | true =>
    have row := h.idles.row f.point f.act idle
    obtain ⟨_, _, next⟩ := stepBy_next step
    unfold stepStrand at next
    split at next
    · cases next
    · rw [found] at next
      dsimp only at next
      split at next
      · cases next
      · split at next
        · cases next
        · simp [pending, mode, rowStep, frames, row, execRow] at next

/-- A strand of a machine of the run runs the activations of its own origin. -/
theorem At.home {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) {x : Strand P} (mem : x ∈ m.strands) :
    R.order.home x.id = x.id :=
  (h.1.2 m h.2).1.1 x mem

/-- A machine of the run that has met no exhaustion is one of the execution. -/
theorem At.calm {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) (room : m.exhausted R.env = false) : R.Calm m := by
  rcases (h.1.2 m h.2).1.2 with calm | ⟨full, _⟩
  · exact calm
  · rw [room] at full
    cases full

/-- The run starts at a machine of the execution. -/
theorem At.calm_start {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) : R.Calm (Machine.start R.code) := by
  intro x mem f rest frames
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
  subst mem
  cases frames
  cases moves : R.moving (Code.entry R.code) with
  | false => rfl
  | true => exact absurd (h.idles.moves _ moves) (by rw [h.idles.entry]; exact Bool.false_ne_true)

/-- `busy`, and the machine is one of the execution. -/
theorem At.still {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) {s : StrandId} {st : Strand P} {f : Frame P}
    {rest : List (Frame P)} (step : stepBy R.code R.env m s = some m') (found : m.strand? s = some st)
    (pending : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: rest) :
    R.idle f.point = false ∧ R.Calm m := by
  obtain ⟨_, _, next⟩ := stepBy_next step
  exact ⟨h.busy step found pending mode frames, h.calm (stepStrand_next_shape next).2.2⟩

/-- A step of the run is the machine's or a shift. -/
theorem At.steps {R : SeqRun C P Ty} {m m' : Machine P} {src : StepSource} (h : R.At m) (goes : R.Goes m src m') :
    R.Steps m src m' :=
  (h.1.2 m h.2).2 src m' goes

/-- `ReachableWellFormed` of the machines of every run. -/
def MachinesWellFormed : Prop :=
  ∀ (C P Ty : Type) [Code C P] (R : SeqRun C P Ty) (m : Machine P), R.At m → m.WellFormed

/-- What the run's start has and its steps keep holds at its machines. -/
theorem At.invariant {R : SeqRun C P Ty} (Q : Machine P → Prop) (start : Q (Machine.start R.code))
    (keep : ∀ (m m' : Machine P) (src : StepSource), R.At m → Q m → R.Goes m src m' → Q m') {m : Machine P}
    (h : R.At m) : Q m := by
  obtain ⟨sound, path⟩ := h
  have key : ∀ {a b : Machine P}, StepPath R.Goes a b → R.At a → Q a → Q b := by
    intro a b path
    induction path with
    | refl => exact fun _ q => q
    | step a b d src first _ ih => exact fun here q => ih (here.tail first) (keep a b src here q first)
  exact key path ⟨sound, .refl _⟩ start

/-- `At.invariant` where a step may use that `on` holds of the machine it starts
from and of each the run stepped from before. -/
theorem At.invariant_past {R : SeqRun C P Ty} {on : Machine P → Prop} (Q : Machine P → Prop)
    (start : Q (Machine.start R.code))
    (keep : ∀ (m m' : Machine P) (src : StepSource), R.At m → (R.At m → on m) →
      (∀ u, R.StrictlyBefore m u → on u) → Q m → R.Goes m src m' → Q m') {m : Machine P}
    (h : R.At m) (past : ∀ u, R.StrictlyBefore m u → on u) : Q m := by
  obtain ⟨sound, path⟩ := h
  have key : ∀ {a b : Machine P}, StepPath R.Goes a b → R.At a → (∀ u, R.StrictlyBefore b u → on u) → Q a → Q b := by
    intro a b path
    induction path with
    | refl => exact fun _ _ q => q
    | step a b d src first rest ih =>
      intro here past q
      refine ih (here.tail first) past (keep a b src here (fun _ => past a ⟨here, b, src, first, rest⟩)
        (fun u old => ?_) q first)
      obtain ⟨start, v, src', step, path⟩ := old
      exact past u ⟨start, v, src', step, Passes.trans path (.step _ _ _ src first rest)⟩
  exact key path ⟨sound, .refl _⟩ past start

/-- A machine of the run is its start or one its last step leads to. -/
theorem At.last {R : SeqRun C P Ty} {m : Machine P} (h : R.At m) :
    m = Machine.start R.code ∨ ∃ u src, R.At u ∧ R.Goes u src m := by
  refine h.invariant (fun m => m = Machine.start R.code ∨ ∃ u src, R.At u ∧ R.Goes u src m) (.inl rfl) ?_
  exact fun u _ src here _ goes => .inr ⟨u, src, here, goes⟩

/-- `RunningFrame` at a machine of the execution the run is of, for a frame
that runs a row. -/
def Running (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  (R.At m ∧ R.idle f.point = false ∧ R.Calm m) ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧ ∃ rest, st.frames = f :: rest

/-- An active head has a machine at which its row is judged, this one or one
the run stepped from before it. -/
theorem At.running {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {rest : List (Frame P)} (h : R.At m) (live : m.ended = none) (found : m.strand? s = some st)
    (pending : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: rest)
    (active : R.idle f.point = false) : ∃ n, R.UpTo m n ∧ R.Running n s st f := by
  rcases (h.1.2 m h.2).1.2 with calm | between
  · exact ⟨m, .inr ⟨trivial, rfl⟩, ⟨h, active, calm⟩, live, found, pending, mode, rest, frames⟩
  · obtain ⟨n, path, on, calm, alive, there⟩ := between.2 s st found f rest frames active
    exact ⟨n, .of_path ⟨h.1, path⟩ on, ⟨⟨h.1, path⟩, active, calm⟩, alive, there, pending, mode, rest, frames⟩

/-- The host's steps of a run are the machine's. -/
theorem At.host {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) {s : StrandId} (goes : R.Goes m (.host s) m') :
    stepAt R.code R.env m (.host s) = some m' := by
  cases h.steps goes with
  | honest step => exact step

/-- The end by the host of a run is the machine's. -/
theorem At.terminate {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) (goes : R.Goes m .terminate m') :
    stepAt R.code R.env m .terminate = some m' := by
  cases h.steps goes with
  | honest step => exact step

/-- A step of a strand is the machine's unless its running frame waits for the
run to move it on. -/
theorem At.own {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) {s : StrandId} {st : Strand P}
    (goes : R.Goes m (.strand s) m') (found : m.strand? s = some st)
    (busy : st.pending = [] → st.mode = .run → ∀ f rest, st.frames = f :: rest → R.idle f.point = false) :
    stepBy R.code R.env m s = some m' := by
  cases h.steps goes with
  | honest step => exact step
  | shift sh =>
    obtain rfl := Option.some.inj (sh.found.symm.trans found)
    have off := busy sh.pending sh.mode sh.f sh.rest sh.frames
    rw [sh.waits] at off
    cases off

/-- The step of a strand whose frame runs a row is the machine's. -/
theorem At.ran {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (run : R.Running m s st f) (goes : R.Goes m (.strand s) m') : stepBy R.code R.env m s = some m' := by
  obtain ⟨⟨here, busy, _⟩, _, found, _, _, _, frames⟩ := run
  refine here.own goes found fun _ _ g rest stack => ?_
  rw [← (List.cons.inj (frames.symm.trans stack)).1]
  exact busy

variable [DecidableEq Ty]

/-- `CreationsWalkAt` at a machine of the run. -/
def creationsWalkAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.Running m s st f →
    execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.create k w v d n) →
    ∃ t, R.nodeOf.creationType R.prog f.point k = some t ∧ w = releaseWalk R.tc t

/-- `HostValuesFitAt` at a machine of the run. -/
def hostValuesFitAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P) (fn j : Nat) (b : Body Ty) (node : Node Ty),
    R.Running m s st f → st.completed = false →
    execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl →
    R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
    controlValuesFit R.env { tc := R.tc, pr := R.pr fn, body := b, node := j, counted := countedAt b j }
      (R.val m f) R.prog node store m f ctl = true

/-- `Kernel.CreatedAs` of a creation the run made on the way to `m`, or of an
object that exists before the entry starts. -/
def CreatedAs (R : SeqRun C P Ty) (m : Machine P) (o : ObjId) (t : Ty) : Prop :=
  StartedAs R.code R.nodeOf o t ∨
  ∃ (before next : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (store : Store) (es : List RowEvent) (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place)
    (n : P),
    R.Running before s st f ∧
    execRow st.reach (Code.rowAt R.code f.point f.act) before.store [] = .ok store es (.create k w v d n) ∧
    R.nodeOf.creationType R.prog f.point k = some t ∧
    o = (f.origin, (before.counts f.origin).creations) ∧ R.Goes before (.strand s) next ∧
    R.Passes next m

omit [DecidableEq Ty] in
/-- A further step of the run keeps what an object was created as. -/
theorem CreatedAs.later {R : SeqRun C P Ty} {m m' : Machine P} {o : ObjId} {t : Ty} {src : StepSource}
    (h : R.CreatedAs m o t) (goes : R.Goes m src m') : R.CreatedAs m' o t := by
  rcases h with start | ⟨before, next, s, st, f, store, es, k, w, v, d, n, run, row,
    origin, key, taken, path⟩
  · exact .inl start
  · exact .inr ⟨before, next, s, st, f, store, es, k, w, v, d, n, run, row, origin, key, taken, path.tail goes⟩

/-- A step of the run that goes from or to a machine that is none of the
execution's, and leaves the frames of strand `t`, which is `st`, at their nodes:
it is a step of another strand, or a shift. -/
def Stays (R : SeqRun C P Ty) (m m' : Machine P) (src : StepSource) (t : StrandId) (st : Strand P) : Prop :=
  ¬ (R.Calm m ∧ R.Calm m') ∧
    (src ≠ .strand t ∨
      (st.pending = [] ∧ st.mode = .run ∧ ∃ f rest, st.frames = f :: rest ∧ R.idle f.point = true))

omit [DecidableEq Ty] in
/-- The machine's own step of a strand moves its frame on. -/
theorem At.goes_on {R : SeqRun C P Ty} {m m' : Machine P} (h : R.At m) {s : StrandId} {st : Strand P}
    (step : stepBy R.code R.env m s = some m') (found : m.strand? s = some st) :
    ¬ R.Stays m m' (.strand s) s st := by
  rintro ⟨_, other | ⟨pending, mode, f, rest, frames, idle⟩⟩
  · exact other rfl
  · rw [h.busy step found pending mode frames] at idle
    cases idle

/-- `CapturesKeptOn` of a step of the run. A step that leaves a frame at its
node, beside a machine that is none of the execution's (`Stays`), may leave the
frame its valuation. -/
def capturesKeptOn (R : SeqRun C P Ty) (m m' : Machine P) (src : StepSource) : Prop :=
  ∀ (t t' : StrandId) (st st' : Strand P) (g g' : Frame P),
    R.At m → src ≠ .terminate → R.Goes m src m' →
    m.strand? t = some st → g ∈ st.frames → m'.strand? t' = some st' → g'.act = g.act →
    (∀ rest, st'.frames = g' :: rest → (R.Stays m m' src t st ∧ R.val m' g' = R.val m g) ∨
      ∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
      HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store (stackRootTy R.prog R.nodeOf st'.frames m'.store) g'.act) ∧
    (∀ rest g0 rest', st.frames = g :: rest → st'.frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
      HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store (stackRootTy R.prog R.nodeOf st'.frames m'.store) g'.act) ∧
    (∀ g0 rest g1 rest', st.frames = g0 :: rest → g ∈ rest → st'.frames = g1 :: rest' → g' ∈ rest' →
      R.val m' g' = R.val m g)

/-- `OutsideState` at a machine of the run. -/
def outsideState (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), R.Running m s st f →
    R.nodeOf f.point = some (fn, j) →
    rowOutsideState (nodeAt? R.tc R.prog R.pr fn j) (nodeAt? R.tc R.prog R.pr) R.nodeOf m.store f.act st.frames
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true

/-- `Kernel.StatesFit` at a machine of the run. -/
structure StatesFitAt (R : SeqRun C P Ty) (m : Machine P) : Prop where
  /-- A guard about to be tested reads a whole state of its statement's type
  (`guardStateFit`). -/
  guardFit : m.ended = none → R.Calm m → ∀ st ∈ m.strands, guardStateFit R.tc R.prog R.nodeOf m st = true
  /-- A row leaves the state its frame's statement has open whole, but for the
  pending result of a consuming update (`openStateFit`). -/
  openFit : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), R.Running m s st f →
    R.nodeOf f.point = some (fn, j) →
    rowStateFit (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true
  /-- A close receives the state at its result's payload type. -/
  closeFit : m.ended = none → R.Calm m → ∀ st ∈ m.strands, deliveredStateFit R.tc R.prog R.nodeOf m st = true

/-- `Kernel.ContentsFit` at a machine of the run. -/
structure ContentsFit (R : SeqRun C P Ty) (m : Machine P) : Prop extends R.StatesFitAt m where
  /-- A begin names objects some creation made, each at every type a creation
  on a path to `m` made it with (`beginAtType`). Key membership is required
  even before recovering a creation from realization. -/
  beginType : m.ended = none → R.Calm m → ∀ st ∈ m.strands, ∀ f after os,
    beginCapture R.code m st = some (f, after, os) → ∀ o ∈ os,
    m.walks.any (·.1 == o) = true ∧
      ∀ t, R.CreatedAs m o t → beginAtType R.tc R.prog R.nodeOf st.frames f after o t = true

/-- Frozen contents on each stack and at each successful cut of a running row. -/
def FrozenFitAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  (R.Calm m → ∀ s st, m.strand? s = some st →
    FrozenFits R.tc (stackRootTy R.prog R.nodeOf st.frames m.store) m.store) ∧
  ∀ s st f, R.Running m s st f → ∀ n u, rowStoreBefore R.code m st f n = some u →
    FrozenFits R.tc (stackRootTy R.prog R.nodeOf st.frames u) u

def FrozenValuesFit (R : SeqRun C P Ty) : Prop :=
  ∀ m, R.At m → R.FrozenFitAt m

/-- `Kernel.MachineFacts` at a machine of the run. -/
structure MachineFacts (R : SeqRun C P Ty) (m : Machine P) : Prop where
  /-- The objects atomic statements hold or have begun on live. -/
  statementsLive : m.statementsLive
  /-- The strand of a begin names no state, and a frame passed a state reaches
  it through no statement of its own. -/
  outsideState : R.outsideState m
  /-- The states of the objects fit their creation types. -/
  contents : R.ContentsFit m
  frozen : R.FrozenFitAt m
  handles : m.ended = none → m.handlesLive
  rowHandles : ∀ s st f, R.Running m s st f → rowHandlesHeld R.code m st f = true
  /-- The word of each cell with a handle in the store is there. -/
  words : R.Calm m → WordsThereOn R.tc R.prog R.nodeOf (·.frames) m
  /-- The statement bindings of a running frame that name one object are
  declared alike (`rowNamesAlike`). -/
  namesAlike : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), R.Running m s st f →
    R.nodeOf f.point = some (fn, j) →
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true

/-- `PassedFacts` of the machines the run passed on the way to `m`. -/
def passedFacts (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ m₀ : Machine P, R.At m₀ → R.Passes m₀ m →
    R.MachineFacts m₀

/-- `RowsRealizeAt` at a machine of the run. -/
def rowsRealizeAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P), R.Running m s st f →
    ∃ fn j, R.nodeOf f.point = some (fn, j) ∧
      stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
        (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true ∧
      appliesNoWindow R.code f st.frames.tail = true ∧
      ∀ p q, R.pr fn j (.apart p q) = true → ∃ b, R.prog[fn]? = some b ∧
        apartGround R.tc (R.pr fn j) b (R.val m f) m.store f.act p q = true

/-- `Kernel.RealizesOn` of the machines `on` and the steps `over` of the run. -/
def RealizesOn (R : SeqRun C P Ty) (on : Machine P → Prop) (over : Machine P → StepSource → Machine P → Prop) : Prop :=
  accepted R.tc R.pr R.prog = true ∧ programFormed R.tc R.pr R.prog = true ∧ programArgsApart R.tc R.pr R.prog = true ∧
  callsTyped R.tc R.prog = true ∧ tailArgsFromParams R.tc R.pr R.prog = true ∧
  rowsCover R.tc R.pr R.prog = true ∧ writesFromRows R.prog = true ∧ refArgsApart R.tc R.pr R.prog = true ∧
  namesFormed R.prog = true ∧ R.nodeOf (Code.entry R.code) = some (0, 0) ∧
  EntryRealized R.code R.tc R.prog R.nodeOf ∧
  (∀ m, on m → R.rowsRealizeAt m) ∧
  ((∀ m, on m → R.creationsWalkAt m) ∧ ∀ m, on m → R.hostValuesFitAt m) ∧
    (∀ m m' src, over m src m' → R.capturesKeptOn m m' src) ∧ LawfulCells R.tc

theorem RealizesOn.mono {R : SeqRun C P Ty} {on on' : Machine P → Prop}
    {over over' : Machine P → StepSource → Machine P → Prop} (h : R.RealizesOn on over)
    (less : ∀ m, on' m → on m) (fewer : ∀ m src m', over' m src m' → over m src m') : R.RealizesOn on' over' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rows, ⟨walks, values⟩, edges, cells⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun m at_ => rows m (less m at_),
    ⟨fun m at_ => walks m (less m at_), fun m at_ => values m (less m at_)⟩,
    fun m m' src at_ => edges m m' src (fewer m src m' at_), cells⟩

/-- `RealizesProgram` of the machines and steps of the run. -/
def realizes (R : SeqRun C P Ty) : Prop := R.RealizesOn (fun _ => True) (fun _ _ _ => True)

/-- `ProvesHoldsAt` at a machine of the run. -/
def provesHoldsAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
    R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    ∀ v, KeyVals (R.val m f) v → ∀ q, R.pr fn j q = true → q.answerHolds R.tc v m.store f.act = true

/-- `ProvesHolds` at the machines of the run. -/
def provesHolds (R : SeqRun C P Ty) : Prop := ∀ m : Machine P, R.provesHoldsAt m

/-- `RunPremises` at a machine of the run. -/
def premises (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  R.RealizesOn (R.UpTo m) (R.Crossed m) ∧ (∀ u, R.UpTo m u → R.provesHoldsAt u) ∧
    R.At m ∧ m.record = true ∧ ¬ Race m.trace ∧
    constantsHeld R.tc R.prog (Machine.start R.code).store = true ∧ R.passedFacts m

theorem premises.of_realizes {R : SeqRun C P Ty} {m : Machine P} (real : R.realizes) (holds : R.provesHolds)
    (reach : R.At m) (kept : m.record = true) (clean : ¬ Race m.trace)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true) (facts : R.passedFacts m) :
    R.premises m :=
  ⟨real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial), fun u _ => holds u, reach, kept, clean, constants, facts⟩

/-- `Realized.runs` at a machine of the run. -/
def runs (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat) : Prop :=
  R.premises m ∧ (∃ s, R.Running m s st f) ∧ R.nodeOf f.point = some (fn, j)

/-- `Realized.places` at a machine of the run. -/
def places (R : SeqRun C P Ty) (m : Machine P) (f : Frame P) (p : RPlace Ty) : List Place :=
  selPlaces R.tc (R.val m f) m.store f.act p

/-- `Kernel.EdgeInputs` at the machines of the run. -/
def EdgeInputs (R : SeqRun C P Ty) : Prop :=
  releaseInputsFormed R.prog = true ∧
  ∀ (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    (∀ e ∈ node.evs, e.endsStep = true → ∃ scopes, e = .scopeExit scopes) →
    ∀ store evs ctl, R.result m st f = .ok store evs ctl →
      edgeMovesFit R.tc b f.act st.reach (Code.rowAt R.code f.point f.act) f.point m.store
        node.evs (RowEvent.accesses evs) = true

/-- `Kernel.RowsKeepHandlesAt` at a machine of the run. -/
def RowsKeepHandlesAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    R.Running m s st f →
    R.result m st f = .ok store evs ctl →
    (storeHandles store ++ ctl.carriedHandles).Perm (storeHandles m.store) ∧
    ∀ fn j, R.nodeOf f.point = some (fn, j) →
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ (x : String) (t : Ty), ((bindingLoc x : Loc Ty), t) ∈ (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1 →
        b.decl? x = none → ∀ v, store.root? (.binding f.act x) = some (.owned v) → fitsTy R.tc t v = true

/-- `Kernel.RowsKeepHandles` at the machines of the run. -/
def RowsKeepHandles (R : SeqRun C P Ty) : Prop := ∀ m, R.RowsKeepHandlesAt m

/-- `Kernel.RowsKeepHandleTypesAt` at a machine of the run. -/
def RowsKeepHandleTypesAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty) (store : Store) (evs : List RowEvent) (ctl : Control P),
    R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    R.result m st f = .ok store evs ctl →
    handleTypesKeptFrom (keyWidths (R.val m f)) c R.prog (rowStoreBefore R.code m st f) (RowEvent.accesses evs) ctl
      0 0 a node.evs = true

/-- `Kernel.RowsKeepHandleTypes` at the machines of the run. -/
def RowsKeepHandleTypes (R : SeqRun C P Ty) : Prop := ∀ m, R.RowsKeepHandleTypesAt m

/-- `Kernel.PrefixHandleOrigins` at every machine of the run. -/
def PrefixHandleOrigins (R : SeqRun C P Ty) : Prop :=
  ∀ m, PrefixHandleOriginsOn R.toRealized m (·.frames) (R.Running m)

/-- `Kernel.HostValuesHoldNoHandleAt` at a machine of the run. -/
def HostValuesHoldNoHandleAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), R.Running m s st f → R.result m st f = .ok store evs ctl →
    ctl.hostHandles R.env f.origin (m.counts f.origin) store = []

/-- `Kernel.HostValuesHoldNoHandle` at the machines of the run. -/
def HostValuesHoldNoHandle (R : SeqRun C P Ty) : Prop := ∀ m, R.HostValuesHoldNoHandleAt m

/-- `Kernel.ExitsWalkTheirTypeAt` at a machine of the run. -/
def ExitsWalkTheirTypeAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty)
    (a : AState Ty) (store : Store) (evs : List RowEvent) (ctl : Control P)
    (rel : List (Place × (Owned → List ObjId))),
    R.Running m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    b.nodes[j]? = some node → R.stateAt fn j = some a →
    R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      (∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧ w = releaseWalk R.tc t) ∧
      ∀ v, (store.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles

/-- `Kernel.ExitsWalkTheirType` at the machines of the run. -/
def ExitsWalkTheirType (R : SeqRun C P Ty) : Prop := ∀ m, R.ExitsWalkTheirTypeAt m

/-- `Kernel.ReturnedCopiesOwnNothing` at the machines of the run. -/
def ReturnedCopiesOwnNothing (R : SeqRun C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (store : Store)
    (evs : List RowEvent) (h : List Owned),
    R.Running m s st f → R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
    R.result m st f = .ok store evs (.ret h) →
    ∀ (x : String) (t : Ty) (v : Owned), b.decl? x = some (t, .own) →
      store.root? (.binding f.act x) = some (.owned v) → copyOwnsNothing R.tc t v = true

/-- `Kernel.StartsWalkTheirTypeAt` at a machine of the run. -/
def StartsWalkTheirTypeAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
    (ctl : Control P), R.Running m s st f → R.result m st f = .ok store evs ctl →
    StartWalkAgrees R.tc R.prog R.nodeOf ctl

/-- `Kernel.StartsWalkTheirType` at the machines of the run. -/
def StartsWalkTheirType (R : SeqRun C P Ty) : Prop := ∀ m, R.StartsWalkTheirTypeAt m

/-- `Kernel.HeadersReadOnly` at the machines of the run. -/
def HeadersReadOnly (R : SeqRun C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    R.At m → R.Calm m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node

/-- `Kernel.StateContentsFit` at the machines of the run. -/
def StateContentsFit (R : SeqRun C P Ty) : Prop :=
  ∀ m : Machine P, R.At m →
    R.StatesFitAt m

/-- `Realized.OwnersReleasedAtRows` at a machine of the run. -/
def OwnersReleasedAtRows (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      (∀ (ends : List String) (rel : List (Place × (Owned → List ObjId))) (n : P),
        ctl = .scopeExit ends rel n → ∀ r ∈ ends.map (Root.binding f.act), ∀ v, store.root? r = some (.owned v) →
          v.releaseWork = true → (⟨r, []⟩ : Place) ∈ rel.map (·.1)) ∧
      (∀ h, ctl = .ret h → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
        v.releaseWork = false) ∧
      (∀ entry args rel, ctl = .tail entry args rel → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
        v.releaseWork = true → Place.binding f.act x ∈ rel.map (·.1))

end

/-! ## The statements, of a run -/

/-- `Kernel.OverlapSound` of the run's machines. -/
def OverlapSound : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → heldWellFormed m.store f.act = true →
    ∀ p q : RPlace Ty, judge R.tc (R.pr fn j) p q = .disjoint →
      boundsHold R.tc (R.val m f) m.store f.act p = true → boundsHold R.tc (R.val m f) m.store f.act q = true →
      shapedAlong R.tc (R.val m f) m.store f.act p = true → shapedAlong R.tc (R.val m f) m.store f.act q = true →
      ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a.clashes b = false

/-- `Kernel.SameOrDisjointSound` of the run's machines. -/
def SameOrDisjointSound : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → heldWellFormed m.store f.act = true →
    ∀ p q : RPlace Ty,
      (judge R.tc (R.pr fn j) p q = .same → R.places m f p = R.places m f q) ∧
      (judge R.tc (R.pr fn j) p q = .sameOrDisjoint →
        ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a = b ∨ a.overlaps b = false) ∧
      (equalOrDisjoint p q = true →
        ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a = b ∨ a.overlaps b = false)

/-- `Kernel.OnReleaseEdge` of the run's machines. -/
def OnReleaseEdge (post : Store → List (Place × (Owned → List ObjId)) → Prop) : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j → R.EdgeInputs →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P) (rel : List (Place × (Owned → List ObjId))),
      R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel → post store rel

/-- `Kernel.ReleaseFixedPerEdge` of the run's machines. -/
def ReleaseFixedPerEdge : Prop :=
  OnReleaseEdge fun store rel => (rel.map (·.1)).Nodup ∧ ∀ pw ∈ rel, store.holds pw.1 = true

/-- Where the run has ended no activation of a member that ran in order is
left: each ended before the run went on. -/
def MembersEnded {C P Ty : Type} [Code C P] (R : SeqRun C P Ty) : Prop :=
  ∀ m : Machine P, R.At m → m.ended.isSome = true → ∀ a ∈ m.store.acts, a.2 = 0 → R.order.home a.1 = a.1

/-- `Kernel.ReleasedExactlyOnce` of the run's machines. -/
def ReleasedExactlyOnce : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P),
    R.premises m → R.RowsKeepHandles → R.HostValuesHoldNoHandle → R.ExitsWalkTheirType → R.StartsWalkTheirType →
    programReleasesOwners R.tc R.pr R.prog = true → R.ReturnedCopiesOwnNothing → R.MembersEnded →
    (∀ o, handlesEnded m.trace o ≤ handlesGiven m.trace o) ∧
    HandlesEndedOrKept (Code.entryStart (P := P) R.code) m ∧
    (∀ (i n : Nat) (e : Event), m.trace[i]? = some e → e.kind = .free n →
      ∃ (d : Event) (a : Access), 0 < i ∧ m.trace[i - 1]? = some d ∧ d.strand = e.strand ∧
        d.kind = .access a ∧ a.kind = .consume) ∧
    R.OwnersReleasedAtRows m

/-- `Kernel.ReleaseWalkOrder` of the run's machines. -/
def ReleaseWalkOrder : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P),
    R.premises m →
    (∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk R.tc t) ∧
    ∀ (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
      ∀ (store : Store) (evs : List RowEvent) (ctl : Control P) (rel : List (Place × (Owned → List ObjId))),
      R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
        ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
          R.stateAt fn j = some a →
          ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
            ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
              ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v

/-- `Kernel.NoReferenceInValues` of the run's machines. -/
def NoReferenceInValues : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ (r : Root) (ts : List Place) (base : RefSupport), RowEvent.refBind r ts base ∈ evs →
        ∃ x, r = .binding f.act x

/-- `Kernel.RangeLenIsDifference` of the run's machines. -/
def RangeLenIsDifference : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      (∀ r base lo hi, node.evs.getLast? = some (.formRange r base lo hi) →
        ∃ q es ks, store.root? (.binding f.act r) = some (.range q es ks) ∧ es.length = R.val m f hi - R.val m f lo) ∧
      (∀ r (base : RPlace Ty) t k, node.evs.getLast? = some (.formRef r (base.extend [.page t k])) →
        ∃ q es n ks, store.root? (.binding f.act r) = some (.range q es ks) ∧
          ((R.stateAt fn j).bind fun input =>
            pageBaseLen (ctxAt R.tc (R.pr fn) b j) (R.val m f) f.act
              (rowStoreBefore R.code m st f) input node.evs base) = some (q.toPlace, n) ∧
          es.length = min ((R.val m f k + 1) * R.tc.pageSize t) n - R.val m f k * R.tc.pageSize t)

/-- `Kernel.EffectCover` of the run's machines. -/
def EffectCover : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat) (b : Body Ty), R.runs m st f fn j → R.prog[fn]? = some b →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.act a.place →
        ∃ e ∈ b.row, e.cat = .writes ∧ ∃ q ∈ R.places m f e.path.place, q.covers a.place = true

/-- `Kernel.NoHoleObserved` of the run's machines. -/
def NoHoleObserved : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
    ∀ e ∈ node.evs.head?.toList, ∀ p ∈ e.places, ∀ (base : RPlace Ty) (t : Ty) (i : Sym),
      p = base.extend [.index t i] → boundedIn (R.pr fn j) p = true → variantsProved (R.pr fn j) p = true →
      stepsTyped R.tc b p = true → namesPart p = false →
      ∀ sel, resolvePlace R.tc b (R.val m f) m.store f.act p = some sel → ∀ q ∈ sel.places, m.store.holds q = true

/-- `Kernel.ConsumedNotReused` of the run's machines. -/
def ConsumedNotReused : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (a : AState Ty) (x : String), R.stateAt fn j = some a → x ∈ a.live →
      m.store.holds (Place.binding f.act x) = true

/-- `Kernel.HeaderSummaryCovers` of the run's machines. -/
def HeaderSummaryCovers : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn h : Nat), R.runs m st f fn h →
    ∀ (b : Body Ty) (a : AState Ty), R.prog[fn]? = some b → h ∈ heads b → R.stateAt fn h = some a →
      ∀ hd ∈ a.holders, hd.invalid = none → ∀ q ∈ heldTargets m.store (.binding f.act hd.name),
        ∃ l ∈ hd.targets, concretizesB R.tc (R.val m f) m.store f.act l q = true

/-- `Kernel.ValidReferenceExists` of the run's machines. -/
def ValidReferenceExists : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (an : Analysis Ty) (r : String), R.analysis fn = some an → staticValid an j r = true →
      ∀ q ∈ heldTargets m.store (.binding f.act r), m.store.placeExists q = true

/-- `Kernel.StaticValidityIsRefValid` of the run's machines. -/
def StaticValidityIsRefValid : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (an : Analysis Ty) (r : String), R.analysis fn = some an → staticValid an j r = true →
      refValid m.trace (.binding f.act r) = true

/-- `Kernel.ResolveAgreesWithConcretize` of the run's machines. -/
def ResolveAgreesWithConcretize : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ e ∈ node.evs.head?.toList, ∀ p ∈ e.places, ∀ sel,
        resolvePlace R.tc b (R.val m f) m.store f.act p = some sel →
        ∀ q ∈ sel.places, ∃ l ∈ resolve a p, concretizesB R.tc (R.val m f) m.store f.act l q = true

/-- `Kernel.CallAliasing` of the run's machines. -/
def CallAliasing : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m₀ m₁ m : Machine P)
    (s : StrandId) (st₀ st : Strand P) (g₀ f : Frame P) (fn' j' fn j : Nat) (store₀ : Store)
    (evs₀ : List RowEvent) (entry resume : P) (args : List (String × Held)) (dests : List Place)
    (b' : Body Ty) (node' : Node Ty) (e : Ev Ty) (callee : Nat) (writes : List (RPlace Ty)),
    R.Running m₀ s st₀ g₀ → R.nodeOf g₀.point = some (fn', j') →
    R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume) →
    R.prog[fn']? = some b' → b'.nodes[j']? = some node' → node'.evs.getLast? = some e →
    e.callee = some (callee, writes) →
    R.Goes m₀ (.strand s) m₁ → R.PassesAbove s st₀.frames.length m₁ m →
    R.runs m st f fn j → R.Running m s st f → st.frames.length = st₀.frames.length + 1 →
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P), R.result m st f = .ok store evs ctl →
      ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.act a.place →
        ∃ w ∈ writes, ∃ q ∈ selPlaces R.tc (R.val m₀ g₀) store₀ g₀.act w, q.covers a.place = true

end SeqRun

end Kernel
