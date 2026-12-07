import Whitefoot.Relation

/-!
# Result facts, intervals and corner hulls (OP-17)

The four forms of a result fact, what each says of an application of a row,
and the interval arithmetic the Result facts cells compute with: the operand
intervals of the state before the step, corner hulls with their splits, and
the i128 limit.
-/

namespace Kernel

/-- An integer interval [lo, hi]. -/
structure Itv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Itv

def mem (i : Itv) (z : Int) : Bool := decide (i.lo ≤ z) && decide (z ≤ i.hi)

def single (z : Int) : Itv := ⟨z, z⟩

end Itv

-- spec OP-17 92dfa7e6dd63cba6
-- spec OP-17 2c728c5088b9b304
-- spec OP-17 87a99417c0e81935
-- spec OP-18 7963aa0e60083d87
/-- What a row's Result facts and Domain cells read at a step besides the
operand values a, b and c and the result r (operand `i` and `res` of a
relation): the operands' types, the written type arguments, and the operand
intervals [OP-18] read in the state before the step, whose endpoints are a0,
a1 and b0, b1. Only the hulls, the interval conditions and the corner-product
domains read an interval, and they read it here. An operand is constant when
its interval is one value. -/
structure FactCtx where
  tys : List NumTy := []
  targs : List NumTy := []
  itvs : List Itv := []
  deriving Repr

namespace FactCtx

/-- The integer type T of the operands, the first operand's. -/
def intTy? (c : FactCtx) : Option IntTy :=
  match c.tys with
  | .int t :: _ => some t
  | _ => none

/-- Operand `i`'s interval. -/
def itv (c : FactCtx) (i : Nat) : Itv := c.itvs.getD i ⟨0, 0⟩

/-- Operand `i`'s value when the state holds it as one value. -/
def const? (c : FactCtx) (i : Nat) : Option Int :=
  match c.itvs[i]? with
  | some ⟨lo, hi⟩ => if lo == hi then some lo else none
  | none => none

end FactCtx

/-- For a shift, s: [b0, b1] when b1 <= K - 1 and [0, K - 1] otherwise. -/
def shiftItv (t : IntTy) (b : Itv) : Itv :=
  if b.hi ≤ (t.bits : Int) - 1 then b else ⟨0, (t.bits : Int) - 1⟩

/-- An interval's negative part and its nonnegative part, those nonempty. -/
def splitSigned (i : Itv) : List Itv :=
  (if i.lo ≤ -1 then [⟨i.lo, min i.hi (-1)⟩] else []) ++
    (if 0 ≤ i.hi then [⟨max i.lo 0, i.hi⟩] else [])

/-- A divisor's negative part and its nonnegative part starting at one. -/
def splitDivisor (i : Itv) : List Itv :=
  (if i.lo ≤ -1 then [⟨i.lo, min i.hi (-1)⟩] else []) ++
    (if 1 ≤ i.hi then [⟨max i.lo 1, i.hi⟩] else [])

/-- The endpoints of an operand's parts. -/
def endpoints (parts : List Itv) : List Int := parts.flatMap fun i => [i.lo, i.hi]

/-- Every combination of one value from each list. -/
def corners : List (List Int) → List (List Int)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (corners rest).map (x :: ·)

-- spec OP-17 c87dcd733dd8b2fe
-- spec OP-17 8e645f76193a3045
/-- The corner hull of an expression `g` of the operands, each operand given
by its parts (its interval, or the parts a split gives): the least and the
greatest of its values at every combination of endpoints, taken over the
nonempty parts. A hull any of whose values does not fit i128 is none, and so
is the hull over an operand with no nonempty part. -/
def cornerHull (g : List Int → Int) (parts : List (List Itv)) : Option Itv :=
  let vals := (corners (parts.map endpoints)).map g
  match vals with
  | [] => none
  | x :: xs => if vals.all fitsI128 then some ⟨xs.foldl min x, xs.foldl max x⟩ else none

/-- The forms of a result fact. `whenC c f` is published only when the
interval condition `c` held at the step; `whenG g f` is the clause that `f`
holds where `g` holds; `family f` holds each member `f j`; `onOk f` holds of
the payload z of an `Ok` result, on the edge that selects it; `valueOf op
targs args f` holds of the value of a row at operands, with that row's
operands. -/
inductive ResultFact where
  | plain (r : Rel)
  | whenC (c : Bool) (f : ResultFact)
  | whenG (g : Rel) (f : ResultFact)
  | family (f : Nat → ResultFact)
  | onOk (f : ResultFact)
  | valueOf (op : Op) (targs : List NumTy) (args : List VTerm) (f : ResultFact)
  | both (p q : ResultFact)
  | nothing

/-- `Ok(value: z)` of the prelude's `Result`, its first variant. -/
def okValue (z : Owned) : Owned := .agg false 0 (.full z .nil)

/-- `Err(error: e)`, its second variant. -/
def errValue (e : Owned) : Owned := .agg false 1 (.full e .nil)

-- spec OP-17 c0e14bbdf09be2bc
-- spec OP-17 960567f852ff252e
-- spec OP-17 9df09baf5e3b3f59
-- spec OP-17 813fe054734e5ff0
-- spec OP-17 0ba4dc0190d3669f
/-- What a result fact says of an application, a relation about r and the
operand values [REL-1]: a plain fact holds of every application; a fact after
"when C" was published only when C held, so it holds once published; a fact
after "when G" holds where G holds, the derivation judging G where it reads
the clause; a family holds at every j, the derivation instantiating it at the
j a literal of its problem compares the fact's value with [DER-1]. -/
def ResultFact.Holds (M : OpModel) : Valuation → ResultFact → Prop
  | ρ, .plain r => r.Holds M ρ
  | ρ, .whenC c f => c = true → ResultFact.Holds M ρ f
  | ρ, .whenG g f => g.Holds M ρ → ResultFact.Holds M ρ f
  | ρ, .family f => ∀ j, ResultFact.Holds M ρ (f j)
  | ρ, .onOk f => ∀ z, ρ.res = some (okValue z) → ResultFact.Holds M { ρ with res := some z } f
  | ρ, .valueOf op targs args f =>
    ∀ vs v, VTerm.evalList M ρ args = some vs → M.apply op targs vs = some v →
      ResultFact.Holds M { ρ with res := some v, opds := vs } f
  | ρ, .both p q => ResultFact.Holds M ρ p ∧ ResultFact.Holds M ρ q
  | _, .nothing => True

def ResultFact.ofList : List ResultFact → ResultFact
  | [] => .nothing
  | f :: fs => .both f (ofList fs)

-- spec OP-17 25a6d25a53e3a2e4
/-- The facts a row publishes at a step: none at a point whose state is
contradictory, where every relation is derivable already; a published fact
holds from its step on [STATE-1]. -/
def publish (contradictory : Bool) (fs : List ResultFact) : List ResultFact :=
  if contradictory then [] else fs

/-! The facts as the table writes them. -/

open Term in
/-- An interval [lo, hi] for r, each end limited to the range of the Result
type, published only when it fits i128. -/
def itvFacts (t : IntTy) (lo hi : Int) : List ResultFact :=
  if fitsI128 lo && fitsI128 hi then
    [.plain (Rel.le (k (max lo t.lo)) r), .plain (Rel.le r (k (min hi t.hi)))]
  else []

/-- A corner hull for r, when there is one. -/
def hullFacts (t : IntTy) : Option Itv → List ResultFact
  | some i => itvFacts t i.lo i.hi
  | none => []

/-- The value at index 0 and 1 of a list of operands, the arguments of a
hull's expression. -/
def arg (xs : List Int) (i : Nat) : Int := xs.getD i 0

end Kernel
