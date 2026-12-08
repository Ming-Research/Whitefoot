import Whitefoot.Float
import Whitefoot.Ops
import Whitefoot.Relation

/-!
# Result facts, intervals and corner hulls (OP-17)

The four forms of a result fact, each a relation of chapter 10 (`Rel`, part
L7) about the result r and the operand values, and the interval arithmetic
the Result facts cells compute with: the operand intervals of the state
before the step, corner hulls with their splits, and the i128 limit. What a
fact means is L7's evaluation of its relation (`OpMeaning.lean`).
-/

namespace Kernel

/-- An integer interval [lo, hi]. -/
structure Itv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Itv

/-- Whether an integer lies in the interval. -/
def mem (i : Itv) (z : Int) : Bool := decide (i.lo ≤ z) && decide (z ≤ i.hi)

/-- The interval of one value. -/
def single (z : Int) : Itv := ⟨z, z⟩

/-- Whether the interval lies in [lo, hi]. -/
def within (i : Itv) (lo hi : Int) : Bool := decide (lo ≤ i.lo) && decide (i.hi ≤ hi)

end Itv

-- spec OP-17 92dfa7e6dd63cba6
/-- The name a relation of a result fact gives operand `i`, a, b and c in
order; the result is r. -/
def opdName : Nat → String
  | 0 => "a"
  | 1 => "b"
  | 2 => "c"
  | n => s!"x{n}"

/-- The result r. -/
def tR : Term := .name "r"

/-- Operand `i`. -/
def tOpd (i : Nat) : Term := .name (opdName i)

/-- An integer constant, computed with i128 arithmetic [OP-17]. -/
def tK (z : Int) : Term := .lit 128 true z

/-- `x <= y`. -/
def rLe (x y : Term) : Rel := .cmp .le x y

/-- `x == y`. -/
def rEq (x y : Term) : Rel := .cmp .eq x y

/-- A relation with each name the list maps replaced by its term. -/
def Rel.substMany (m : List (String × Term)) : Rel → Rel
  | .truth1 r a => .truth1 r (Rel.substMany m a)
  | .truth2 r a b => .truth2 r (Rel.substMany m a) (Rel.substMany m b)
  | .cmp op a b => .cmp op (Term.substMany m a) (Term.substMany m b)
  | .defined q a b => .defined q (Term.substMany m a) (Term.substMany m b)
  | .isV t neg v => .isV (Term.substMany m t) neg v
  | .unchanged t => .unchanged (Term.substMany m t)
  | .bare t => .bare (Term.substMany m t)

/-- `p and q`. -/
def rAnd (p q : Rel) : Rel := .truth2 .band p q

/-- A type as a relation writes it in a row's type arguments. -/
def tyName : Ty → String
  | .int b s => (if s then "i" else "u") ++ toString b
  | .float b => "f" ++ toString b
  | _ => "_"

-- spec OP-17 2c728c5088b9b304
-- spec OP-17 87a99417c0e81935
-- spec OP-18 7963aa0e60083d87
/-- What a row's Result facts and Domain cells read at a step besides the
operand values a, b and c and the result r: the operands' types, the written
type arguments, the operand intervals [OP-18] read in the state before the
step, whose endpoints are a0, a1 and b0, b1, and each operand the state holds
as one value. Only the hulls, the interval conditions and the corner-product
domains read an interval, and they read it here. An operand is constant when
the state holds it as one value [STATE-1]: an integer whose interval is one
value, or a float the state maps to one float value, which denotes its exact
value. -/
structure FactCtx where
  tys : List Ty := []
  targs : List Ty := []
  itvs : List (Option Itv) := []
  floats : List (Option Nat) := []
  deriving Repr

namespace FactCtx

/-- Operand `i`'s interval; an operand with no interval reads the widest. -/
def itv (c : FactCtx) (i : Nat) : Itv :=
  match c.itvs[i]? with
  | some (some v) => v
  | _ => ⟨-(2 ^ 127 : Int), (2 ^ 127 : Int) - 1⟩

/-- Integer operand `i`'s value when its interval is one value. -/
def constInt? (c : FactCtx) (i : Nat) : Option Int :=
  match c.itvs[i]? with
  | some (some ⟨lo, hi⟩) => if lo == hi then some lo else none
  | _ => none

/-- Whether operand `i` is constant. -/
def isConst (c : FactCtx) (i : Nat) : Bool :=
  (c.constInt? i).isSome ||
    (match c.floats[i]? with
     | some (some _) => true
     | _ => false)

end FactCtx

/-- For a shift, s: [b0, b1] when b1 <= K - 1 and [0, K - 1] otherwise. -/
def shiftItv (t : IntTy) (b : Itv) : Itv :=
  if b.hi ≤ (t.bits : Int) - 1 then b else ⟨0, (t.bits : Int) - 1⟩

/-- An interval's negative part and its nonnegative part, those nonempty. -/
def splitSigned (i : Itv) : List Itv :=
  (if i.lo ≤ -1 then [⟨i.lo, min i.hi (-1)⟩] else []) ++
    (if 0 ≤ i.hi then [⟨max i.lo 0, i.hi⟩] else [])

/-- A divisor's negative part and its nonnegative part starting at one, those
nonempty. -/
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
is a hull over an operand with no nonempty part. -/
def cornerHull (g : List Int → Int) (parts : List (List Itv)) : Option Itv :=
  let vals := (corners (parts.map endpoints)).map g
  match vals with
  | [] => none
  | x :: xs => if vals.all fitsI128 then some ⟨xs.foldl min x, xs.foldl max x⟩ else none

/-- The value at index `i` of the operands. -/
def arg (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- The forms of a result fact. `plain r` holds of every application.
`whenC c f` is published only when the condition `c` over interval endpoints
held at the step, so `c` is that condition's truth there. `whenG g f` is the
clause that `f` holds where `g`, a relation over the operand values, holds.
`family f` holds each member `f j`, for every integer j >= 0. `onOk f` holds
on the edge that selects the `Ok` variant of a `Result` result [STATE-2], of
the payload z of that variant, which the fact reads as r. -/
inductive ResultFact where
  | plain (r : Rel)
  | whenC (c : Bool) (f : ResultFact)
  | whenG (g : Rel) (f : ResultFact)
  | family (f : Nat → ResultFact)
  | onOk (f : ResultFact)

-- spec OP-17 25a6d25a53e3a2e4
/-- The facts a row publishes at a step: none at a point whose state is
contradictory, where every relation is derivable already; a published fact
holds from its step on [STATE-1]. -/
def publish (contradictory : Bool) (fs : List ResultFact) : List ResultFact :=
  if contradictory then [] else fs

/-- An interval [lo, hi] for r, each end limited to the range of the Result
type, as an interval in a cell is, published only when its computation fits
i128. -/
def itvFacts (t : IntTy) (lo hi : Int) : List ResultFact :=
  if fitsI128 lo && fitsI128 hi then
    [.plain (rLe (tK (max lo t.lo)) tR), .plain (rLe tR (tK (min hi t.hi)))]
  else []

/-- A corner hull for r, when there is one. -/
def hullFacts (t : IntTy) : Option Itv → List ResultFact
  | some i => itvFacts t i.lo i.hi
  | none => []

/-- The hull facts published only when the condition held at the step. -/
def hullWhen (t : IntTy) (c : Bool) (h : Option Itv) : List ResultFact :=
  (hullFacts t h).map (ResultFact.whenC c ·)

/-! ## Values the rows give -/

/-- `Ok(value: z)` of the prelude's `Result`, its first variant. -/
def okValue (z : Owned) : Owned := .agg false 0 (.full z .nil)

/-- `Err(error: e)`, its second variant. -/
def errValue (e : Owned) : Owned := .agg false 1 (.full e .nil)

/-- A variant with no payload field, by its number in declaration order:
`Overflow()`, `DivideByZero()`, `DivOverflow()` and `NarrowError()`. -/
def tagValue (tag : Nat) : Owned := .agg false tag .nil

/-- The prelude's `Result<T, E>`. -/
def Ty.result (t e : Ty) : Ty := Ty.prelude "Result" [t, e]

end Kernel
