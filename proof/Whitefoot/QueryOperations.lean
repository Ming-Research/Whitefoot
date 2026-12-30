import Whitefoot.QuerySites

/-! # Positions read by an ownership question -/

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

theorem offset_mem [DecidableEq T] {op : Operation T} {q : Query T} (test : op.tests q = true)
    {i : Sym} (hi : i ∈ q.compared.1) : i ∈ op.offsets := by
  obtain ⟨ns, _, order⟩ := (positions test).1
  have mem := List.mem_map_of_mem (f := some) hi
  rw [← order] at mem
  obtain ⟨k, _, atK⟩ := List.mem_map.mp mem
  exact List.mem_of_getElem? atK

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

variable {σ : StateSetting}

/-- The reader supplies its uses independently of their truth. Coverage
only finds one of them, never a correspondence of integers or lengths. -/
structure Coverage [DecidableEq T] (tc : TypeCells T) (prog : OwnProgram T)
    (heads : Nat → Nat → Option String) (pr : Nat → Nat → Query T → Bool)
    (fn j : Nat) (st : State σ) where
  recorded : Body T → List (Ev T) → Ev T → Use T → Prop
  covers : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause →
    ∃ s : Site b j, recorded b s.before s.event s.operands ∧ s.op.tests q = true ∧
      ((directBound s.before s.event q && beforeWrites tc (pr fn) b j s.before) ||
        usedAt tc (pr fn) b j s.before s.event q) = true

end Kernel.ArrivalValues.QueryOrigins
