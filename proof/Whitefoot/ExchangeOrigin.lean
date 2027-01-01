module

public import Whitefoot.StateSource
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
  translated : exchangeActs rd fuel name first second = some (leftActs ++ rightActs ++
    [i, j, put, .through ref right.path (.value (name ++ " operand 0")) (name ++ " second written"),
     .lit name .unit unitTy], name)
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
  stands : RowPrefix reach row initial (.exchange p q next) atReads.store records
  plain : reach.redirect = []
  oldLeft : atReads.store.get? p = some (.owned x)
  oldRight : atReads.store.get? q = some (.owned y)

def Site.last (s : Site σ) : Act σ :=
  .through s.ref s.right.path (.value (s.name ++ " operand 0")) (s.name ++ " second written")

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
  leftType : s.read.tyOf (s.read.canon (s.name ++ " operand 0")) = some s.ty
  rightType : s.read.tyOf (s.read.canon (s.name ++ " operand 1")) = some s.ty
  left : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 0")) = some (.owned s.x)
  right : contentIn (evalAll σ v s.read) (s.read.canon (s.name ++ " operand 1")) = some (.owned s.y)
  valid : referenceValid s.read s.atReads v s.ref = true
  resolves : TemporaryResolves σ s.read v s.atReads s.ref
  selected : ∃ t, (s.read.targetsOf s.read.nodes.length s.ref).filter
    (RefTarget.selected v (evalAll σ v s.read)) = [t] ∧
    throughPlace σ s.read v s.atReads.store s.ref t s.right.path = some s.q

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
    ∃ v (batch : List (String × Option Held)), pending.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ Captured s v ∧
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

/-- Only an ordinary input can start another occurrence. Consumption
returns to ordinary input, even if its output predicate is unchanged.
The local write and its output constraint must be checked separately. -/
inductive Advance : {st : State σ} → {a : ArrivalAt σ} → {prior : SValuation → Prop} →
    Origin σ st a prior → (act : Act σ) → {b : ArrivalAt σ} → {out : SValuation → Prop} →
    Origin σ (st.perform act) b out → Prop where
  | ordinary {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop} {act : Act σ}
      (link : Link st act a b prior out) :
      Advance (.ordinary (st := st) (a := a) (prior := prior)) act (.ordinary (a := b) (prior := out))
  | first (s : Site σ) {prior left} (i : Link s.start s.i s.atReads s.atReads prior left) :
      Advance (.ordinary (st := s.start) (a := s.atReads) (prior := prior)) s.i (.left s prior left i)
  | second (s : Site σ) {prior left both} (i : Link s.start s.i s.atReads s.atReads prior left)
      (j : Link (s.start.perform s.i) s.j s.atReads s.atReads left both) :
      Advance (.left s prior left i) s.j (.both s prior left both i j)
  | write (s : Site σ) {mid out} (p : Pending s mid out) :
      Advance (.both s p.prior p.afterLeft p.afterRight p.firstRead p.secondRead) s.put (.pending s mid out p)
  | finish (s : Site σ) {mid out} (p : Pending s mid out) (b : ArrivalAt σ) (last : SValuation → Prop) :
      Advance (.pending s mid out p) s.last (.ordinary (a := b) (prior := last))

end Kernel.ExchangeOrigin
