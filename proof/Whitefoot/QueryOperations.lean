module

public import Whitefoot.QuerySites
public import Whitefoot.ViewsAgree

/-! # Positions read by an ownership question -/

@[expose] public section


namespace Kernel.ArrivalValues.QueryOrigins

/-- Inputs at a primitive use, after resolving the operand in the state
left by the preceding events. The two ranges keep separate positions. -/
inductive Operation (T : Type) where
  | distinct (i j : Sym)
  | disjoint (lo hi start stop : Sym)
  | outside (i lo hi : Sym)
  | ordered (lo hi : Sym)
  | index (p : RPlace T) (i : Sym)
  | range (p : RPlace T) (lo hi : Sym)

variable {T : Type}

def Operation.offsets : Operation T → List Sym
  | .distinct i j | .ordered i j => [i, j]
  | .disjoint l h s t => [l, h, s, t]
  | .outside i l h => [i, l, h]
  | .index _ i => [i]
  | .range _ l h => [l, h]

def Operation.base : Operation T → Option (RPlace T)
  | .index p _ | .range p .. => some p
  | _ => none

/-- Probe one primitive with just the indicated answer. The enclosing
event supplies the use, including which primitive was actually reached. -/
def Operation.tests [DecidableEq T] (op : Operation T) (q : Query T) : Bool :=
  let pr := fun r => decide (r = q)
  match op with
  | .distinct i j => provedNe pr i j
  | .disjoint l h s t => rangesApart pr l h s t
  | .outside i l h => indexApart pr i l h
  | .ordered l h => pr (.le l h)
  | .index p i => pr (.ltLen i p)
  | .range p l h => pr (.leLen h p) || pr (.le h l)

/-- Indices in the operation's input list, in comparison order. -/
def Operation.orders : Operation T → List (List Nat)
  | .distinct .. => [[0,1], [1,0]]
  | .disjoint .. => [[1,2], [3,0], [1,0], [3,2]]
  | .outside .. => [[0,1], [2,0], [2,1]]
  | .ordered .. => [[0,1]]
  | .index .. => [[0]]
  | .range .. => [[1], [1,0]]

theorem positions [DecidableEq T] {op : Operation T} {q : Query T} (test : op.tests q = true) :
    (∃ ns ∈ op.orders, ns.map (fun k => op.offsets[k]?) = q.compared.1.map some) ∧
    (∀ p, q.compared.2 = some p → op.base = some p) := by
  cases op <;> simp [Operation.tests, provedNe, rangesApart, indexApart] at test
  · rcases test with ((rfl | rfl) | rfl) | rfl <;>
      simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]
  · rcases test with ((rfl | rfl) | rfl) | rfl <;>
      simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]
  · rcases test with (rfl | rfl) | rfl <;>
      simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]
  · subst q; simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]
  · subst q; simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]
  · rcases test with rfl | rfl <;>
      simp [Operation.orders, Operation.offsets, Operation.base, Query.compared]

/-- One step of a resolved operand. Its base is the path up to,
but excluding, this particular step. -/
structure Position (T : Type) where
  place : RPlace T
  atStep : Nat
  step : StepR T
  found : place.steps[atStep]? = some step

def Position.index (p : Position T) : Option Sym :=
  match p.step with
  | .index _ i | .page _ i | .segment _ i => some i
  | _ => none

def Position.ends (p : Position T) : Option (Sym × Sym) :=
  match p.step with
  | .range _ lo hi => some (lo, hi)
  | _ => none

/-- Operands recorded for a use, before picking a comparison direction. -/
inductive Use (T : Type) where
  | distinct (left right : Position T)
  | disjoint (left right : Position T)
  | outside (index range : Position T)
  | ordered (range : Position T)
  | bound (slot : Position T)

def Use.operation : Use T → Option (Operation T)
  | .distinct x y => do return .distinct (← x.index) (← y.index)
  | .disjoint x y => do
    let (l, h) ← x.ends
    let (s, t) ← y.ends
    return .disjoint l h s t
  | .outside x y => do
    let (l, h) ← y.ends
    return .outside (← x.index) l h
  | .ordered x => do
    let (l, h) ← x.ends
    return .ordered l h
  | .bound x =>
    match x.step with
    | .index _ i | .segment _ i => some (.index (x.place.take x.atStep) i)
    | .range _ l h => some (.range (x.place.take x.atStep) l h)
    | _ => none

theorem boundBase [DecidableEq T] {x : Position T} {op : Operation T} {q : Query T} {p : RPlace T}
    (source : (Use.bound x).operation = some op) (test : op.tests q = true)
    (length : q.compared.2 = some p) : p = x.place.take x.atStep := by
  have base := (positions test).2 p length
  simp only [Use.operation] at source
  split at source <;> cases source <;> exact (Option.some.inj base).symm

/-- A use belongs to one event at its actual split. The reader records
the primitive inputs before selecting a question. -/
structure Site (b : Body T) (j : Nat) where
  node : Node T
  before : List (Ev T)
  event : Ev T
  after : List (Ev T)
  lookup : b.nodes[j]? = some node
  split : node.evs = before ++ event :: after
  operands : Use T
  op : Operation T
  source : operands.operation = some op

variable {σ : StateSetting} [DecidableEq T] {b : Body T} {j : Nat}

/-- Resolve the operands of this particular occurrence after its preceding
events. A comparison can also use a still live holder as its other side. -/
def Site.places (s : Site b j) (c : Ctx T) (prior : AState T) : List (RPlace T) :=
  let written := s.event.formedPlaces c ++ s.event.places
  written ++ written.flatMap fun p => (resolve prior p).map Loc.known

def Site.peer (s : Site b j) (c : Ctx T) (prior : AState T) (p : RPlace T) : Prop :=
  p ∈ s.places c prior ∨ ∃ h ∈ prior.holders, h.invalid = none ∧ ∃ l ∈ h.targets, l.known = p

def Site.pair (s : Site b j) (c : Ctx T) (prior : AState T) (x y : Position T) : Prop :=
  x.place.root = y.place.root ∧ x.atStep = y.atStep ∧
    ((x.place ∈ s.places c prior ∧ s.peer c prior y.place) ∨
     (y.place ∈ s.places c prior ∧ s.peer c prior x.place))

/-- Ask the formation checker about the written prefix ending at this
selector. Its own boundAtFormation follows captures and the write history
back to the entry subject. Withhold only the proposed entry length, and
check that the shorter prefix has not already lost that answer. -/
def Site.traced (s : Site b j) (c : Ctx T) (prior : AState T) (x : Position T) : Bool :=
  let entry := x.place.take x.atStep
  let probe := fun (q : Query T) (check : Ctx T → AState T → RPlace T → Option OwnRejection) =>
    let off := { c with pr := fun n r => if n = c.node ∧ r = q then false else c.pr n r }
    (s.event.formedPlaces c).any fun p =>
      p.steps.zipIdx.any fun (step, n) =>
        step == x.step && (writtenSteps c p).1 ≤ n &&
          (check off prior (p.take n)).isNone &&
          (check c prior (p.take (n + 1))).isNone &&
          (check off prior (p.take (n + 1))).isSome
  match x.step with
  | .index _ i | .segment _ i => probe (.ltLen i entry) indexAtFormationRejection
  | .range _ _ hi => probe (.leLen hi entry) rangeRejection
  | _ => false

/-- A resolved bound may replace the written base by the subject that
the preceding bindings and exchanges give it. Keep the written selector. -/
def Site.bound (s : Site b j) (c : Ctx T) (prior : AState T) (x : Position T) : Prop :=
  s.traced c prior x = true ∨
  x.place ∈ s.places c prior ∨
  ∃ p ∈ s.event.formedPlaces c ++ s.event.places, ∃ n, p.steps[n]? = some x.step ∧
    ∃ loc, (loc, x.place.take x.atStep) ∈ lengthSubjects prior (p.take n)

def Site.recorded (s : Site b j) (tc : TypeCells T) (pr : Nat → Query T → Bool) : Prop :=
  ∃ entry, (analyzeBody tc pr b).pass.ins[j]?.join = some entry ∧
    let c := ctxAt tc pr b j
    let prior := (passEvents c entry s.before).1
    match s.operands with
    | .ordered x => x.place ∈ s.places c prior
    | .bound x => s.bound c prior x
    | .distinct x y | .disjoint x y | .outside x y => s.pair c prior x y

/-- A previously recorded write can be compared with a length subject
when a formation checks its bounds across the preceding writes. -/
def writtenAt (p : RPlace T) : BoundWrite T → Prop
  | .write ws => ∃ w ∈ ws, w.known = p
  | .exchange l r => ∃ w ∈ l.subjects ++ r.subjects, w.1.known = p

def formationChanged (c off : Ctx T) (st : AState T) (p : RPlace T) : Prop :=
  rangeRejection c st p ≠ rangeRejection off st p ∨
  indexAtFormationRejection c st p ≠ indexAtFormationRejection off st p

/-- Check the role of each path. A new write encounters a live holder,
or a bound on a newly formed place crosses an earlier write. -/
def Site.encounter (s : Site b j) (c off : Ctx T) (st : AState T)
    (x y : RPlace T) : Prop :=
  let out := (evStep c st s.event).1
  let changed := (evStep off st s.event).1
  (∃ ws, out.boundWrites = ws ++ st.boundWrites ∧ (∃ w ∈ ws, writtenAt x w) ∧
    ∃ h ∈ st.holders, h.invalid = none ∧ (∃ t ∈ h.targets, t.known = y) ∧
      out.holders.find? (fun r => r.name == h.name) ≠
        changed.holders.find? (fun r => r.name == h.name)) ∨
  (∃ w ∈ st.boundWrites, writtenAt x w ∧
    ∃ p ∈ s.event.formedPlaces c, formationChanged c off st p ∧
      ∃ n, n < p.steps.length ∧ ∃ subj ∈ lengthSubjects st (p.take n), subj.1.known = y)

/-- The path judgment must reach this step. In particular identical
steps bypass the separation primitives even for an empty interval. -/
def Site.comparison (s : Site b j) (c off : Ctx T) (st : AState T)
    (x y : Position T) : Prop :=
  let base := x.place.take x.atStep
  x.step ≠ y.step ∧ x.place.root = y.place.root ∧ x.atStep = y.atStep ∧
  judge c.tc c.proves base (y.place.take y.atStep) ∈ [.same, .sameOrDisjoint] ∧
  stepJudge c.tc c.proves base x.step y.step ≠ stepJudge c.tc off.proves base x.step y.step ∧
  (s.encounter c off st x.place y.place ∨ s.encounter c off st y.place x.place)

/-- Check the primitive at the event split, keeping the original state
fixed while withdrawing the answer. An order test is on the written
range itself. A bound can instead be on its resolved length subject. -/
def Site.generates (s : Site b j) (tc : TypeCells T) (pr : Nat → Query T → Bool)
    (q : Query T) : Prop :=
  ∃ entry, (analyzeBody tc pr b).pass.ins[j]?.join = some entry ∧
    let c := ctxAt tc pr b j
    let off := { c with pr := fun n r => if n = j ∧ r = q then false else pr n r }
    let st := (passEvents c entry s.before).1
    match s.operands with
    | .ordered x =>
      x.place ∈ s.event.formedPlaces c ∧ (writtenSteps c x.place).1 ≤ x.atStep ∧
      rangeRejection c st x.place ≠ rangeRejection off st x.place
    | .bound x =>
      (q.compared.2 = some (x.place.take x.atStep) ∧
        ((x.place ∈ writtenOperands s.event ∧ directBound s.before s.event q = true ∧
          beforeWrites tc pr b j s.before = true) ∨
         s.traced c st x = true)) ∨
      ∃ y : Position T, (∃ t w, y.step = .part t w) ∧ s.comparison c off st x y
    | .distinct x y | .disjoint x y | .outside x y => s.comparison c off st x y

def Site.asks (s : Site b j) (tc : TypeCells T) (pr : Nat → Query T → Bool) (q : Query T) : Prop :=
  s.recorded tc pr ∧ s.generates tc pr q ∧ s.op.tests q = true ∧
    ((directBound s.before s.event q && beforeWrites tc pr b j s.before) ||
      usedAt tc pr b j s.before s.event q) = true

theorem boundSource {use : Use T} {op : Operation T} {p : RPlace T} {q : Query T}
    (src : use.operation = some op) (test : op.tests q = true) (length : q.compared.2 = some p) :
    ∃ x, use = .bound x ∧ p = x.place.take x.atStep := by
  have base := (positions test).2 p length
  cases use with
  | bound x => exact ⟨x, rfl, boundBase src test length⟩
  | distinct x y =>
    cases hx : x.index <;> cases hy : y.index <;> simp [Use.operation, hx, hy] at src
    subst op
    cases base
  | disjoint x y =>
    cases hx : x.ends <;> cases hy : y.ends <;> simp [Use.operation, hx, hy] at src
    subst op
    cases base
  | outside x y =>
    cases hx : x.index <;> cases hy : y.ends <;> simp [Use.operation, hx, hy] at src
    subst op
    cases base
  | ordered x =>
    cases hx : x.ends <;> simp [Use.operation, hx] at src
    subst op
    cases base

/-- Retain the input order and both occurrences, including repeated symbols. -/
theorem Site.origins {s : Site b j} {tc : TypeCells T} {pr : Nat → Query T → Bool}
    {q : Query T} (ask : s.asks tc pr q) :
    ∃ ns ∈ s.op.orders, ns.map (fun k => s.op.offsets[k]?) = q.compared.1.map some ∧
      ∀ p, q.compared.2 = some p → ∃ x, s.operands = .bound x ∧ p = x.place.take x.atStep := by
  obtain ⟨ns, allowed, order⟩ := (positions ask.2.2.1).1
  refine ⟨ns, allowed, order, ?_⟩
  exact fun _ length => boundSource s.source ask.2.2.1 length

/-- Coverage locates an event. It supplies no predicate interpreting
the event's operands and no state or machine value equations. -/
structure Coverage (tc : TypeCells T) (prog : OwnProgram T)
    (heads : Nat → Nat → Option String) (pr : Nat → Nat → Query T → Bool)
    (fn j : Nat) (st : State σ) : Prop where
  covers : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause → ∃ s : Site b j, s.asks tc (pr fn) q

end Kernel.ArrivalValues.QueryOrigins
