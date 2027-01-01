module

public import Whitefoot.ActionPlaces
public import Whitefoot.RowPrefix

/-!
# The two reads and the first write at an exchange cut [OP-11]

The valuation predicate can be narrowed to a singleton. The origin is
separate data. Each phase names the previous phase, including its actual
arrival and predicate. An empty execution leaves both components alone.
-/

@[expose] public section

namespace Kernel.ExchangeOrigin

variable {σ : StateSetting}

/-- The position of the two reads in the translated exchange and the
machine row. A reference may have a direct read but an indirect write. -/
structure Site (σ : StateSetting) where
  rd : ActReads σ
  fuel : Nat
  name : String
  first : Tree
  second : Tree
  leftActs : List (Act σ)
  rightActs : List (Act σ)
  left : PlaceAt
  right : PlaceAt
  i : Act σ
  j : Act σ
  put : Act σ
  ref : String
  unitTy : σ.Ty
  leftWalk : placeActs rd (name ++ " operand 0") fuel first = some (leftActs, left)
  rightWalk : placeActs rd (name ++ " operand 1") fuel second = some (rightActs, right)
  indirect : right.through = some ref
  readLeft : left.reading (name ++ " operand 0") = some i
  readRight : right.reading (name ++ " operand 1") = some j
  writeLeft : left.writing (name ++ " operand 1") (name ++ " first written") = some put
  firstSingle : rd.descriptorFor first = none
  secondSingle : rd.descriptorFor second = none
  unit : rd.litTy .unit = some unitTy
  reach : StrandReach
  row : Row SourcePt
  initial : Store
  next : Row SourcePt
  records : List RowEvent
  p : Place
  q : Place
  x : Owned
  y : Owned
  ty : σ.Ty
  start : State σ
  atReads : ArrivalAt σ
  machine : Store
  stands : RowPrefix reach row initial (.exchange p q next) machine records
  agrees : KeepsComplete machine atReads.store
  plain : reach.redirect = []
  oldLeft : atReads.store.get? p = some (.owned x)
  oldRight : atReads.store.get? q = some (.owned y)

def Site.last (s : Site σ) : Act σ :=
  .through s.ref s.right.path (.value (s.name ++ " operand 0")) (s.name ++ " second written")

theorem Site.translated (s : Site σ) :
    exchangeActs s.rd s.fuel s.name s.first s.second = some (s.leftActs ++ s.rightActs ++
      [s.i, s.j, s.put, s.last, .lit s.name .unit s.unitTy], s.name) := by
  unfold exchangeActs
  rw [s.firstSingle, s.secondSingle]
  refine Option.bind_eq_some_iff.2 ⟨PUnit.unit, rfl, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.leftWalk, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.rightWalk, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.unit, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.readLeft, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.readRight, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨_, s.writeLeft, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨s.last, ?_, rfl⟩
  unfold PlaceAt.writing
  rw [s.indirect]
  rfl

def Site.read (s : Site σ) := (s.start.perform s.i).perform s.j

/-- Evidence common to the ordinary and known-output constructors.
Retain the exact output predicate, including a known value if supplied. -/
inductive Link (st : State σ) (act : Act σ) (a b : ArrivalAt σ)
    (prior : SValuation → Prop) : (SValuation → Prop) → Prop where
  | step (take : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act) :
      Link st act a b prior (FromAct st act a b prior)
  | known (x : String) (h : Held) (value : (st.perform act).isVal x = true)
      (take : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act ∧
        contentIn (evalAll σ (v.supply batch) (st.perform act)) x = some h) :
      Link st act a b prior (FromKnown st act a b prior x h)

theorem Link.previous {st : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (link : Link st act a b prior out) {z : SValuation} (hz : out z) :
    FromAct st act a b prior z := by
  cases link with
  | step => exact hz
  | known => exact hz.1

/-- Both values and the right address belong to the same covered
valuation, after the right read and before either store edit. -/
structure Captured (s : Site σ) (v : SValuation) : Prop where
  leftPlace : s.left.Is s.read s.atReads v s.p
  rightPlace : s.right.Is s.read s.atReads v s.q
  leftType : s.read.tyOf (s.read.canon (s.name ++ " operand 0")) = some s.ty
  rightType : s.read.tyOf (s.read.canon (s.name ++ " operand 1")) = some s.ty
  left : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 0")) = some (.owned s.x)
  right : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 1")) = some (.owned s.y)

theorem Captured.valid {s : Site σ} {v : SValuation} (h : Captured s v) :
    referenceValid s.read s.atReads v s.ref = true :=
  (h.rightPlace.2 s.ref s.indirect).2.1

/-- The exact chain, indexed by the valuation constraint at the cut. -/
structure Pending (s : Site σ) (mid : ArrivalAt σ) (out : SValuation → Prop) where
  prior : SValuation → Prop
  afterLeft : SValuation → Prop
  afterRight : SValuation → Prop
  firstRead : Link s.start s.i s.atReads s.atReads prior afterLeft
  secondRead : Link (s.start.perform s.i) s.j s.atReads s.atReads afterLeft afterRight
  captured : ∀ v, afterRight v → CoversUnder σ s.read s.atReads v → Captured s v
  firstWrite : Link s.read s.put s.atReads mid afterRight out
  put : s.atReads.store.put s.p (some (.owned s.y)) = some mid.store
  placed : mid.place = s.atReads.place

theorem Pending.before {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}
    (pending : Pending s mid out) {z : SValuation} (hz : out z) :
    ∃ v, ∃ batch : List (String × Option Held), pending.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ Captured s v ∧
      (∀ n ∈ s.read.nodes, batch.lookup n.name = none) ∧
      ActTaken σ s.read (v.supply batch) s.atReads mid s.put ∧ ActOutput s.read s.put (v.supply batch) z := by
  obtain ⟨v, batch, input, cover, fresh, step, output⟩ := pending.firstWrite.previous hz
  exact ⟨v, batch, input, cover, pending.captured v input cover, fresh, step, output⟩

/-- The phase carried beside the predicate. Neither a changed predicate
nor a fresh valuation creates a preceding action. -/
inductive Origin (σ : StateSetting) : State σ → ArrivalAt σ → (SValuation → Prop) → Type where
  | ordinary {st a prior} : Origin σ st a prior
  | left (s : Site σ) (prior afterLeft : SValuation → Prop)
      (i : Link s.start s.i s.atReads s.atReads prior afterLeft) :
      Origin σ (s.start.perform s.i) s.atReads afterLeft
  | both (s : Site σ) (prior afterLeft afterRight : SValuation → Prop)
      (i : Link s.start s.i s.atReads s.atReads prior afterLeft)
      (j : Link (s.start.perform s.i) s.j s.atReads s.atReads afterLeft afterRight) :
      Origin σ s.read s.atReads afterRight
  | pending (s : Site σ) (mid : ArrivalAt σ) (out : SValuation → Prop) (proof : Pending s mid out) :
      Origin σ (s.read.perform s.put) mid out

/-- The incoming check for the dedicated second write. It has no
valuation argument and identifies the entire site, including its row. -/
inductive Matches (s : Site σ) : {st : State σ} → {a : ArrivalAt σ} → {prior : SValuation → Prop} →
    Origin σ st a prior → Act σ → Prop where
  | second {mid out} (proof : Pending s mid out) : Matches s (.pending s mid out proof) s.last

theorem ordinary_rejected (s : Site σ) (st : State σ) (a : ArrivalAt σ)
    (prior : SValuation → Prop) (act : Act σ) :
    ¬ Matches s (.ordinary (st := st) (a := a) (prior := prior)) act := by
  intro h
  cases h

theorem Matches.action {s : Site σ} {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop}
    {origin : Origin σ st a prior} {act : Act σ} (h : Matches s origin act) : act = s.last := by
  cases h
  rfl

/-- At the intermediate cut the address must still resolve in the
actual store. The only use of earlier validity is in Pending.before. -/
structure SecondWrite (s : Site σ) (st : State σ) (v : SValuation) (mid b : ArrivalAt σ) : Prop where
  address : ∃ t, (st.targetsOf st.nodes.length s.ref).filter
    (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    throughPlace σ st v mid.store s.ref t s.right.path = some s.q ∧
    attributedWrite st mid t.root s.q true = true ∧ PlaceApart st mid t.root s.q
  resolves : TemporaryResolves σ st v mid s.ref
  saved : WriteGives st (evalAll σ v st) (some (.owned s.x)) (.value (s.name ++ " operand 0"))
  typed : ((st.tyOf (st.canon s.ref)).bind σ.referent).bind (pathTy σ · s.right.path) = some s.ty
  value : typedHeld σ (.owned s.x) s.ty = true
  put : mid.store.put s.q (some (.owned s.x)) = some b.store
  kept : mid.sameBut b
  store : StoreTyped σ (st.perform s.last) b
  history : historyAfter st mid b s.q (some (.owned s.x)) (.write s.q) = true

/-- The tag carries the occurrence, including both source operands and
the row position. Erasing it gives the original state transformation. -/
inductive Instruction (σ : StateSetting) where
  | act (a : Act σ)
  | finish (s : Site σ)

def Instruction.raw : Instruction σ → Act σ
  | .act a => a
  | .finish s => s.last

def Instruction.taken (op : Instruction σ) (st : State σ) (v : SValuation) (a b : ArrivalAt σ) : Prop :=
  match op with
  | .act action => ActTaken σ st v a b action
  | .finish s => SecondWrite s st v a b

structure Cut (σ : StateSetting) where
  st : State σ
  arrival : ArrivalAt σ
  admits : SValuation → Prop
  origin : Origin σ st arrival admits

def Cut.plain (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : Cut σ :=
  ⟨st, a, prior, .ordinary⟩

def Pending.cut {s : Site σ} {mid out} (p : Pending s mid out) : Cut σ :=
  ⟨s.read.perform s.put, mid, out, .pending s mid out p⟩

/-- The exact predecessor, fresh supply and output constraint, with
the same known-content refinement as FromKnown. -/
def From (a : Cut σ) (op : Instruction σ) (b : ArrivalAt σ) (w : SValuation) : Prop :=
  ∃ v, ∃ batch : List (String × Option Held), a.admits v ∧ CoversUnder σ a.st a.arrival v ∧
    (∀ n ∈ a.st.nodes, batch.lookup n.name = none) ∧
    op.taken a.st (v.supply batch) a.arrival b ∧ ActOutput a.st op.raw (v.supply batch) w

def Known (a : Cut σ) (op : Instruction σ) (b : ArrivalAt σ) (x : String) (h : Held) (w : SValuation) : Prop :=
  From a op b w ∧ contentIn (evalAll σ w (a.st.perform op.raw)) x = some h

/-- Only the first write can leave a pending cut. Its only successor
is the matching finish, which clears the origin. -/
inductive Advance : Cut σ → Instruction σ → Cut σ → Prop where
  | ordinary {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop} {act : Act σ}
      (link : Link st act a b prior out) :
      Advance (.plain st a prior) (.act act) (.plain (st.perform act) b out)
  | first (s : Site σ) {prior left} (i : Link s.start s.i s.atReads s.atReads prior left) :
      Advance (.plain s.start s.atReads prior) (.act s.i)
        ⟨s.start.perform s.i, s.atReads, left, .left s prior left i⟩
  | second (s : Site σ) {prior left both} (i : Link s.start s.i s.atReads s.atReads prior left)
      (j : Link (s.start.perform s.i) s.j s.atReads s.atReads left both) :
      Advance ⟨s.start.perform s.i, s.atReads, left, .left s prior left i⟩ (.act s.j)
        ⟨s.read, s.atReads, both, .both s prior left both i j⟩
  | write (s : Site σ) {mid out} (p : Pending s mid out) :
      Advance ⟨s.read, s.atReads, p.afterRight, .both s p.prior p.afterLeft p.afterRight p.firstRead p.secondRead⟩
        (.act s.put) p.cut
  | finish (s : Site σ) {mid out} (p : Pending s mid out) (b : ArrivalAt σ) (last : SValuation → Prop) :
      Advance p.cut (.finish s) (.plain (p.cut.st.perform s.last) b last)

def Prepare (a : Cut σ) (op : Instruction σ) (b : ArrivalAt σ) (extra : SValuation → Prop) : Prop :=
  ∀ v, a.admits v → CoversUnder σ a.st a.arrival v → ∃ batch : List (String × Option Held),
    (∀ n ∈ a.st.nodes, batch.lookup n.name = none) ∧ op.taken a.st (v.supply batch) a.arrival b ∧
    extra (v.supply batch)

/-- Both forms check the incoming origin even for an empty set of
covered valuations. Splitting the list retains the entire cut. -/
inductive Runs : Cut σ → List (Instruction σ) → Cut σ → Prop where
  | nil (a : Cut σ) : Runs a [] a
  | cons {a b c : Cut σ} {op : Instruction σ} {rest : List (Instruction σ)}
      (origin : Advance a op b) (output : b.admits = From a op b.arrival)
      (step : Prepare a op b.arrival (fun _ => True)) (tail : Runs b rest c) :
      Runs a (op :: rest) c
  | known {a b c : Cut σ} {op : Instruction σ} {rest : List (Instruction σ)}
      (x : String) (h : Held) (origin : Advance a op b) (output : b.admits = Known a op b.arrival x h)
      (value : (a.st.perform op.raw).isVal x = true)
      (step : Prepare a op b.arrival (fun v => contentIn (evalAll σ v (a.st.perform op.raw)) x = some h))
      (tail : Runs b rest c) : Runs a (op :: rest) c

variable {a b c : Cut σ} {xs ys : List (Instruction σ)} {op : Instruction σ}

theorem Runs.append (one : Runs a xs b) (two : Runs b ys c) : Runs a (xs ++ ys) c := by
  induction one with
  | nil => exact two
  | cons origin output step _ ih => exact .cons origin output step (ih two)
  | known x h origin output value step _ ih => exact .known x h origin output value step (ih two)

theorem Runs.split (xs : List (Instruction σ)) (run : Runs a (xs ++ ys) c) :
    ∃ mid, Runs a xs mid ∧ Runs mid ys c := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil a, run⟩
  | cons x xs ih =>
    cases run with
    | cons origin output step tail =>
      obtain ⟨mid, one, two⟩ := ih tail
      exact ⟨mid, .cons origin output step one, two⟩
    | known y h origin output value step tail =>
      obtain ⟨mid, one, two⟩ := ih tail
      exact ⟨mid, .known y h origin output value step one, two⟩

theorem Runs.head (run : Runs a (op :: xs) c) : ∃ mid, Advance a op mid ∧ Runs mid xs c := by
  cases run with
  | cons origin _ _ tail | known _ _ origin _ _ _ tail => exact ⟨_, origin, tail⟩

theorem Runs.prepare_one (run : Runs a [op] b) : Prepare a op b.arrival (fun _ => True) := by
  cases run with
  | cons _ _ step tail => cases tail; exact step
  | known _ _ _ _ _ step tail =>
    cases tail
    intro v input cover
    obtain ⟨batch, fresh, taken, _⟩ := step v input cover
    exact ⟨batch, fresh, taken, trivial⟩

theorem Runs.taken_one (origin : Advance a op b) (output : b.admits = From a op b.arrival)
    (step : Prepare a op b.arrival (fun _ => True)) : Runs a [op] b :=
  .cons origin output step (.nil b)


/-- Replay an ordinary link at the two exact origins it connects. -/
theorem Link.run {st : State σ} {act : Act σ} {u v : ArrivalAt σ} {prior out : SValuation → Prop}
    (link : Link st act u v prior out) {before : Origin σ st u prior}
    {after : Origin σ (st.perform act) v out}
    (advance : Advance ⟨st, u, prior, before⟩ (.act act) ⟨st.perform act, v, out, after⟩) :
    Runs ⟨st, u, prior, before⟩ [.act act] ⟨st.perform act, v, out, after⟩ := by
  cases link with
  | step take =>
    refine .cons advance rfl ?_ (.nil _)
    intro w hw cover
    obtain ⟨batch, fresh, step⟩ := take w hw cover
    exact ⟨batch, fresh, step, trivial⟩
  | known x h value take => exact .known x h advance rfl value take (.nil _)

theorem Pending.prefix_run {s : Site σ} {mid out} (p : Pending s mid out) :
    Runs (.plain s.start s.atReads p.prior) [.act s.i, .act s.j, .act s.put] p.cut := by
  have i := p.firstRead.run (Advance.first s p.firstRead)
  have j := p.secondRead.run (Advance.second s p.firstRead p.secondRead)
  have put := p.firstWrite.run (Advance.write s p)
  exact i.append (j.append put)

theorem Advance.matches {s : Site σ} (h : Advance a (.finish s) b) :
    Matches s a.origin s.last ∧ b.origin = .ordinary := by
  cases h
  exact ⟨.second _, rfl⟩

theorem Runs.from_one (run : Runs a [op] b) {w : SValuation} (hw : b.admits w) :
    From a op b.arrival w := by
  cases run with
  | cons _ output _ tail =>
    cases tail
    rw [output] at hw
    exact hw
  | known _ _ _ output _ _ tail =>
    cases tail
    rw [output] at hw
    exact hw.1

def Origin.expected {st : State σ} {u : ArrivalAt σ} {prior : SValuation → Prop} :
    Origin σ st u prior → Option (Site σ)
  | .pending s _ _ _ => some s
  | _ => none

theorem Advance.expected (h : Advance a op b) :
    a.origin.expected = (match op with | .act _ => none | .finish s => some s) := by
  cases h <;> rfl

/-- Existing ordinary executions, including known outputs, can run
with their predicates unchanged and no exchange in progress. -/
theorem Runs.ordinary {st : State σ} {acts : List (Act σ)} {u v : ArrivalAt σ}
    {prior out : SValuation → Prop} (run : ActsTaken σ st acts u v prior out) :
    Runs (.plain st u prior) (acts.map Instruction.act) (.plain (st.applyAll acts) v out) := by
  induction run with
  | nil => exact .nil _
  | cons st act acts u m v prior out take _ ih =>
    have link : Link st act u m prior (FromAct st act u m prior) := .step take
    exact (link.run (.ordinary link)).append ih
  | known st act acts u m v prior x h out value take _ ih =>
    have link : Link st act u m prior (FromKnown st act u m prior x h) := .known x h value take
    exact (link.run (.ordinary link)).append ih

theorem Advance.state (h : Advance a op b) : b.st = a.st.perform op.raw := by
  cases h <;> rfl

theorem Advance.link {action : Act σ} (h : Advance a (.act action) b) :
    Link a.st action a.arrival b.arrival a.admits b.admits := by
  cases h with
  | ordinary link => exact link
  | first _ i => exact i
  | second _ _ j => exact j
  | write _ p => exact p.firstWrite

theorem Link.prepend {st : State σ} {action : Act σ} {acts : List (Act σ)} {u m v : ArrivalAt σ}
    {prior through_ out : SValuation → Prop} (link : Link st action u m prior through_)
    (later : ActsTaken σ (st.perform action) acts m v through_ out) :
    ActsTaken σ st (action :: acts) u v prior out := by
  cases link with
  | step take => exact .cons _ _ _ _ _ _ _ _ take later
  | known x h value take => exact .known _ _ _ _ _ _ _ x h _ value take later

/-- Forgetting the origin on an ordinary list preserves every known
constraint. No corresponding projection is available for a finish. -/
theorem Runs.forget {acts : List (Act σ)} (run : Runs a (acts.map Instruction.act) b) :
    ActsTaken σ a.st acts a.arrival b.arrival a.admits b.admits := by
  induction acts generalizing a with
  | nil =>
    cases run
    exact .nil _ _ _
  | cons action rest ih =>
    obtain ⟨m, advance, tail⟩ := run.head
    have later := ih tail
    rw [advance.state] at later
    exact advance.link.prepend later

/-- Recover both actual transitions from the output of either form
of the second write. The first input is the covered witness supplying
this intermediate valuation, even for a known output. -/
theorem Pending.transitions {s : Site σ} {mid out} (p : Pending s mid out)
    (run : Runs p.cut [.finish s] b) {w : SValuation} (hw : b.admits w) :
    ∃ v z : SValuation, ∃ first second : List (String × Option Held),
      p.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ Captured s v ∧
      (∀ n ∈ s.read.nodes, first.lookup n.name = none) ∧
      ActTaken σ s.read (v.supply first) s.atReads mid s.put ∧
      ActOutput s.read s.put (v.supply first) z ∧ out z ∧ CoversUnder σ p.cut.st mid z ∧
      (∀ n ∈ p.cut.st.nodes, second.lookup n.name = none) ∧
      SecondWrite s p.cut.st (z.supply second) mid b.arrival ∧
      ActOutput p.cut.st s.last (z.supply second) w := by
  obtain ⟨z, second, hz, cover, fresh, step, output⟩ := run.from_one hw
  obtain ⟨v, first, input, before, saved, clean, put, after⟩ := p.before hz
  exact ⟨v, z, first, second, input, before, saved, clean, put, after, hz, cover, fresh, step, output⟩

/-- Record the actual constructor, including the known value when
present. No valuation is needed to invert a singleton execution. -/
theorem Link.of_one {st : State σ} {action : Act σ} {u v : ArrivalAt σ}
    {prior out : SValuation → Prop} (run : ActsTaken σ st [action] u v prior out) :
    Link st action u v prior out := by
  cases run with
  | cons _ _ _ _ _ _ _ _ take rest =>
    cases rest
    exact .step take
  | known _ _ _ _ _ _ _ x h _ value take rest =>
    cases rest
    exact .known x h value take

/-- Obtain the pending prefix directly from the two individual reads
and the ordinary first write. Keep the cut between the reads, even
when the input admits no covered valuation. -/
theorem pending_of_steps {s : Site σ} {mid : ArrivalAt σ}
    {prior left right out : SValuation → Prop}
    (i : ActsTaken σ s.start [s.i] s.atReads s.atReads prior left)
    (j : ActsTaken σ (s.start.perform s.i) [s.j] s.atReads s.atReads left right)
    (captured : ∀ v, right v → CoversUnder σ s.read s.atReads v → Captured s v)
    (first : ActsTaken σ s.read [s.put] s.atReads mid right out)
    (put : s.atReads.store.put s.p (some (.owned s.y)) = some mid.store)
    (placed : mid.place = s.atReads.place) :
    ∃ p : Pending s mid out, p.prior = prior ∧ p.afterLeft = left ∧ p.afterRight = right ∧
      Runs (.plain s.start s.atReads prior) [.act s.i, .act s.j, .act s.put] p.cut := by
  let p : Pending s mid out :=
    ⟨prior, left, right, .of_one i, .of_one j, captured, .of_one first, put, placed⟩
  exact ⟨p, rfl, rfl, rfl, p.prefix_run⟩

/-- The tagged instruction occupies the original second write slot.
There is no extra access between the writes or before the result. -/
def Site.instructions (s : Site σ) : List (Instruction σ) :=
  (s.leftActs ++ s.rightActs).map Instruction.act ++
    [.act s.i, .act s.j, .act s.put, .finish s, .act (.lit s.name .unit s.unitTy)]

theorem Site.erased (s : Site σ) :
    exchangeActs s.rd s.fuel s.name s.first s.second = some (s.instructions.map Instruction.raw, s.name) := by
  have erase : ∀ xs : List (Act σ), (xs.map Instruction.act).map Instruction.raw = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      rw [ih]
      rfl
  unfold Site.instructions
  rw [List.map_append, erase]
  exact s.translated

theorem Pending.complete {s : Site σ} {mid out} (p : Pending s mid out)
    {start : Cut σ}
    (walks : Runs start ((s.leftActs ++ s.rightActs).map Instruction.act) (.plain s.start s.atReads p.prior))
    (finish : Runs p.cut [.finish s] b)
    (result : Runs b [.act (.lit s.name .unit s.unitTy)] c) :
    Runs start s.instructions c :=
  walks.append (p.prefix_run.append (finish.append result))

/-- The address and saved value satisfy the same write judgment used
by ordinary indirect writes. Current validity is a separate condition. -/
theorem SecondWrite.written {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) :
    WrittenAt st v mid s.q (some (.owned s.x)) s.last := by
  obtain ⟨t, only, address, _⟩ := write.address
  exact ⟨⟨t, only, address⟩, write.saved⟩

theorem SecondWrite.ordinary {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) (valid : referenceValid st mid v s.ref = true) :
    ActTaken σ st v mid last s.last := by
  obtain ⟨t, only, address, attributed, apart⟩ := write.address
  have among : t ∈ (st.targetsOf st.nodes.length s.ref).filter
      (RefTarget.selected v (evalAll σ v st)) := by rw [only]; exact List.mem_singleton.2 rfl
  obtain ⟨listed, selected⟩ := List.mem_filter.1 among
  refine ⟨t, s.q, some (.owned s.x), listed, selected, only, valid, address, write.saved, write.put,
    write.kept, attributed, apart, write.store, write.history, write.resolves, ?_⟩
  intro g same
  cases same
  exact ⟨s.ty, write.typed, write.value⟩

/-- The actual value written is typed by the saved left expression
and the type of the destination in the intermediate state. -/
theorem SecondWrite.of_written {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (written : WrittenAt st v mid s.q (some (.owned s.x)) s.last)
    (known : s.last.WritesTyped st)
    (typed : ((st.tyOf (st.canon s.ref)).bind σ.referent).bind (pathTy σ · s.right.path) = some s.ty)
    (value : ValueTyped st v (s.name ++ " operand 0"))
    (resolves : TemporaryResolves σ st v mid s.ref)
    (paths : ∀ t, (st.targetsOf st.nodes.length s.ref).filter
      (RefTarget.selected v (evalAll σ v st)) = [t] →
      attributedWrite st mid t.root s.q true = true ∧ PlaceApart st mid t.root s.q)
    (put : mid.store.put s.q (some (.owned s.x)) = some last.store)
    (kept : mid.sameBut last) (store : StoreTyped σ (st.perform s.last) last)
    (history : historyAfter st mid last s.q (some (.owned s.x)) (.write s.q) = true) :
    SecondWrite s st v mid last := by
  obtain ⟨⟨t, only, address⟩, saved⟩ := written
  exact ⟨⟨t, only, address, paths t only⟩, resolves, saved, typed,
    value _ _ saved.1.symm (known s.ty typed), put, kept, store, history⟩

theorem Pending.take {s : Site σ} {mid out} (p : Pending s mid out) {last : ArrivalAt σ}
    (write : ∀ v, out v → CoversUnder σ p.cut.st mid v → SecondWrite s p.cut.st v mid last) :
    Runs p.cut [.finish s] (.plain (p.cut.st.perform s.last) last (From p.cut (.finish s) last)) :=
  Runs.taken_one (.finish s p last _) rfl fun v hv cover =>
    ⟨[], fun _ _ => rfl, write v hv cover, trivial⟩

/-- A holder invalidated by the first edit stays invalid when the
second edit writes elsewhere. This uses the intermediate history, even
when the two locations carry identical values. -/
theorem SecondWrite.ended {s : Site σ} {st : State σ} {v : SValuation} {mid last : ArrivalAt σ}
    (write : SecondWrite s st v mid last) {r : String × String} (mem : r ∈ st.roots)
    {q : Place} (place : mid.place r.1 = some q) (away : q ≠ s.q)
    {h : Held} (held : mid.store.get? q = some h) (refers : h.targets.isNone = false)
    (ended : σ.refValid mid.history q.root = false) : σ.refValid last.history q.root = false := by
  have valid := (Bool.and_eq_true_iff.mp write.history).1
  simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid r mem q place with eq | here
  · exact (away eq).elim
  rcases here h held with none_ | same
  · rw [refers] at none_
    cases none_
  · simpa only [ended, Bool.false_and] using same

end Kernel.ExchangeOrigin

namespace Kernel.ActsTaken

open ExchangeOrigin

variable {σ : StateSetting} {a b c : Cut σ} {xs ys : List (Act σ)}

/-- The acts at two cuts of the same row. The symbolic code records
the raw state edits. The execution retains the occurrence at a finish.
An ordinary through instruction can only use its ordinary rule. -/
def At (a : Cut σ) (acts : List (Act σ)) (b : Cut σ) : Prop :=
  ∃ ops, ops.map Instruction.raw = acts ∧ Runs a ops b

theorem At.nil (a : Cut σ) : At a [] a := ⟨[], rfl, .nil a⟩

theorem At.empty (h : At a [] b) : a = b := by
  obtain ⟨ops, eq, run⟩ := h
  cases ops with
  | nil => cases run; rfl
  | cons => cases eq

theorem At.ordinary {st : State σ} {u v : ArrivalAt σ} {prior out : SValuation → Prop}
    (run : ActsTaken σ st xs u v prior out) :
    At (.plain st u prior) xs (.plain (st.applyAll xs) v out) := by
  refine ⟨_, ?_, Runs.ordinary run⟩
  simp [List.map_map, Function.comp_def, Instruction.raw]

theorem At.append (one : At a xs b) (two : At b ys c) : At a (xs ++ ys) c := by
  obtain ⟨left, rfl, first⟩ := one
  obtain ⟨right, rfl, last⟩ := two
  exact ⟨left ++ right, by rw [List.map_append], first.append last⟩

theorem At.split (xs : List (Act σ)) (run : At a (xs ++ ys) c) :
    ∃ mid, At a xs mid ∧ At mid ys c := by
  obtain ⟨ops, eq, taken⟩ := run
  have left : (ops.take xs.length).map Instruction.raw = xs := by
    rw [List.map_take, eq, List.take_left]
  have right : (ops.drop xs.length).map Instruction.raw = ys := by
    rw [List.map_drop, eq, List.drop_left]
  have parts : Runs a (ops.take xs.length ++ ops.drop xs.length) c := by
    rw [List.take_append_drop]
    exact taken
  obtain ⟨mid, first, last⟩ := parts.split (ops.take xs.length)
  exact ⟨mid, ⟨_, left, first⟩, ⟨_, right, last⟩⟩

theorem At.state (h : At a xs b) : b.st = a.st.applyAll xs := by
  obtain ⟨ops, rfl, run⟩ := h
  induction run with
  | nil => rfl
  | cons origin _ _ _ ih | known _ _ origin _ _ _ _ ih =>
    rw [ih, origin.state]
    rfl

/-- A suffix starting at a pending cut cannot reinterpret the raw act
as an ordinary through, even when the holder is still valid. -/
theorem At.pending {s : Site σ} {mid out} {p : ExchangeOrigin.Pending s mid out} {action : Act σ}
    (h : At p.cut (action :: xs) c) :
    action = s.last ∧ ∃ next, Runs p.cut [.finish s] next ∧ next.origin = .ordinary ∧ At next xs c := by
  obtain ⟨ops, eq, run⟩ := h
  cases ops with
  | nil => cases eq
  | cons op rest =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain ⟨next, first, last⟩ := run.split [op] (ys := rest)
    obtain ⟨after, advance, empty⟩ := first.head
    cases empty
    cases op with
    | act x =>
      have impossible : some s = none := advance.expected
      cases impossible
    | finish other =>
      have same := Option.some.inj (show some s = some other from advance.expected)
      subst other
      exact ⟨rfl, _, first, advance.matches.2, ⟨_, rfl, last⟩⟩

/-- Removing the origin leaves only the ordinary rule. This holds even
when the new valuation predicate still admits all the original inputs. -/
theorem At.plain_one {st : State σ} {u : ArrivalAt σ} {prior : SValuation → Prop}
    {action : Act σ} (run : At (.plain st u prior) [action] b) :
    ActsTaken σ st [action] u b.arrival prior b.admits := by
  obtain ⟨ops, eq, taken⟩ := run
  cases ops with
  | nil => cases eq
  | cons op rest =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    have nil := List.map_eq_nil_iff.mp tail
    subst rest
    cases op with
    | act x => exact Runs.forget (acts := [x]) taken
    | finish s =>
      obtain ⟨_, advance, _⟩ := taken.head
      exact (ordinary_rejected s st u prior s.last advance.matches.1).elim

theorem At.pending_one {s : Site σ} {mid out} {p : ExchangeOrigin.Pending s mid out}
    {action : Act σ} (h : At p.cut [action] c) :
    action = s.last ∧ Runs p.cut [.finish s] c ∧ c.origin = .ordinary := by
  obtain ⟨eq, next, finish, clear, rest⟩ := h.pending
  cases rest.empty
  exact ⟨eq, finish, clear⟩

/-- A completed indirect exchange on the source edge. The operand walks
can themselves contain exchanges. Each must have cleared its pending
write by the time this pair of reads starts. -/
theorem At.exchange {s : Site σ} {mid out} (p : ExchangeOrigin.Pending s mid out)
    (walks : At a (s.leftActs ++ s.rightActs) (.plain s.start s.atReads p.prior))
    (finish : Runs p.cut [.finish s] b)
    (result : At b [.lit s.name .unit s.unitTy] c)
    {acts : List (Act σ)}
    (translated : exchangeActs s.rd s.fuel s.name s.first s.second = some (acts, s.name)) :
    At a acts c := by
  have eq := congrArg Prod.fst (Option.some.inj (translated.symm.trans s.translated))
  change acts = s.leftActs ++ s.rightActs ++ [s.i, s.j, s.put, s.last, .lit s.name .unit s.unitTy] at eq
  rw [eq]
  have prefixRun : At (.plain s.start s.atReads p.prior) [s.i, s.j, s.put] p.cut :=
    ⟨[.act s.i, .act s.j, .act s.put], rfl, p.prefix_run⟩
  have finishRun : At p.cut [s.last] b := ⟨[.finish s], rfl, finish⟩
  exact walks.append (prefixRun.append (finishRun.append result))

/-- The whole transfer starts and ends without an outstanding write.
Only cuts inside it may carry a read or a pending second write. -/
def Edge (σ : StateSetting) (st : State σ) (acts : List (Act σ)) (a b : ArrivalAt σ)
    (prior out : SValuation → Prop) : Prop :=
  At (.plain st a prior) acts (.plain (st.applyAll acts) b out)

theorem edge {st : State σ} {u v : ArrivalAt σ} {prior out : SValuation → Prop}
    (run : ActsTaken σ st xs u v prior out) : Edge σ st xs u v prior out :=
  At.ordinary run

/-- Peel one action without losing its tag, even for a known result. -/
theorem At.uncons {act : Act σ} (run : At a (act :: xs) c) :
    ∃ op : Instruction σ, ∃ mid, op.raw = act ∧ Runs a [op] mid ∧ At mid xs c := by
  obtain ⟨ops, eq, taken⟩ := run
  cases ops with
  | nil => cases eq
  | cons op rest =>
    obtain ⟨first, more⟩ := List.cons.inj eq
    obtain ⟨mid, step, tail⟩ := taken.split [op] (ys := rest)
    exact ⟨op, mid, first, step, rest, more, tail⟩

/-- Use an exchange inside an edge only after its result has cleared
the origin. In particular a call cannot take a pending write with it. -/
theorem Edge.exchange {s : Site σ} {mid out} (p : ExchangeOrigin.Pending s mid out)
    {st last : State σ} {u v : ArrivalAt σ} {prior final : SValuation → Prop}
    (walks : At (.plain st u prior) (s.leftActs ++ s.rightActs) (.plain s.start s.atReads p.prior))
    (finish : Runs p.cut [.finish s] b)
    (result : At b [.lit s.name .unit s.unitTy] (.plain last v final))
    {acts : List (Act σ)}
    (translated : exchangeActs s.rd s.fuel s.name s.first s.second = some (acts, s.name)) :
    Edge σ st acts u v prior final := by
  have run := At.exchange p walks finish result translated
  have eq : last = st.applyAll acts := run.state
  unfold Edge
  rw [← eq]
  exact run

end Kernel.ActsTaken
