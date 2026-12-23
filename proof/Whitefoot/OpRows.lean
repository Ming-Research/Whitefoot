import Whitefoot.OpFacts
import Whitefoot.Summaries
import Whitefoot.Equality

/-!
# The operation table's value rows (OP-17): their shape and the integer rows

A data row of the operation table, from `+` to `cvt.nearest`, is one
`ScalarRow`: its families, and one field for each of its cells. The Operand
types and Result type cells are `admits`; the operand values those cells
admit are the row's `In`, which `decode` reads from the machine's values; the
Domain cell is `domain` over them, with `route`, how an occurrence derives it;
the Result value cell is `value`, total over `In`, so a row's value is defined
wherever its Domain admits its operands (`ScalarRow.eval`); the Result facts
cell is `facts`; the Domain predicate cell `pred`; and the Accumulation
identity cell `identity`. This file gives the shape and the integer rows;
`OpRowsFloat.lean` the float, Boolean, equality and conversion rows, and
`OpWindows.lean` the window rows.
-/

namespace Kernel

/-! ## The shape of a row -/

/-- How a row's Result value reads the rule that picks the bits of a NaN the
table does not state: a row whose every result the table states takes no
rule (`fixed`), and only a row that produces such a NaN takes one. -/
inductive ValueFn (In : Type) where
  | fixed (f : Op → In → Owned)
  | nanRule (f : NanRule → Op → In → Owned)

/-- How an occurrence derives a row's Domain cell over its operands [OP-17]:
the Domain is always; it is a relation over the operands; it is no relation
and is derived from the operand intervals, as `*`'s four corner products
(`ok` says whether they lie in the range); or it is derived only through the
row's domain atom and the constants of the state. -/
inductive DomRoute where
  | always
  | rel (r : Rel)
  | corners (ok : Bool)
  | atomOnly

-- spec OP-17 1d9245474e682729
-- spec OP-17 6ece44a1db2cdb0c
/-- A data row of the operation table whose families apply to values. Every
operation is one row, a function of values: at operand values its Domain
admits it gives its Result value, and once its domain is proved it publishes
its Result facts. The Domain cell states the condition under which the row is
defined (`domain`), and the Domain predicate cell names the domain query whose
value is that condition (`pred`). `selects` says whether a family's written
type arguments select this row among the family's rows, as a conversion's
pair does; `always` whether the Domain is always at them. -/
structure ScalarRow where
  ops : List Op
  admits : Inventory → List Bound → Op → List Ty → List Ty → Option Ty
  selects : List Bound → Op → List Ty → Bool
  In : Type
  decode : Op → List Ty → List Owned → Option In
  domain : Op → In → Bool
  always : Op → List Ty → Bool
  route : Op → FactCtx → DomRoute
  value : ValueFn In
  facts : Op → FactCtx → List ResultFact
  pred : Op → Option Op
  identity : Op → Ty → Option Owned

namespace ScalarRow

/-- The Result value at decoded operands, under a NaN rule. -/
def valueAt (row : ScalarRow) (n : NanRule) (o : Op) (d : row.In) : Owned :=
  match row.value with
  | .fixed f => f o d
  | .nanRule f => f n o d

-- spec OP-17 2167da9d16d51ae4
-- spec OP-17 7888e5e360eb9b81
-- spec OP-17 2280eec15d3cdf6e
/-- The row applied to operand values: its Result value where the operands
are values of its Operand types and its Domain admits them, and nothing
outside its Domain. The value is a function of the operands, so a row applied
to operand values gives one value [EXEC-1], whether or not the program
applies it there, and a row is pure: it reads its operand values and gives
its result. A row whose Domain is always is total over its operands. -/
def eval (row : ScalarRow) (n : NanRule) (o : Op) (targs : List Ty) (vs : List Owned) :
    Option Owned :=
  match row.decode o targs vs with
  | some d => if row.domain o d then some (row.valueAt n o d) else none
  | none => none

/-- Whether the Domain holds at operand values of the Operand types; `none`
for values the row does not take. -/
def domainAt (row : ScalarRow) (o : Op) (targs : List Ty) (vs : List Owned) : Option Bool :=
  (row.decode o targs vs).map (row.domain o)

/-- Whether the row's Result value reads the NaN rule. -/
def readsNanRule (row : ScalarRow) : Bool :=
  match row.value with
  | .fixed _ => false
  | .nanRule _ => true

end ScalarRow

/-! ## Reading operands -/

/-- The truth value of a `Bool` as the machine holds it (`Owned.bool`). -/
def boolOf? : Owned → Option Bool
  | .agg false 1 .nil => some true
  | .agg false 0 .nil => some false
  | _ => none

/-- One integer operand of an integer type, in its range. -/
def int1? : List Owned → Option (IntTy × Int)
  | [.int b s x] =>
    match IntTy.ofShape? b s with
    | some t => if t.mem x then some (t, x) else none
    | none => none
  | _ => none

/-- Two integer operands of one integer type, each in its range. -/
def int2? : List Owned → Option (IntTy × Int × Int)
  | [.int b s x, .int b' s' y] =>
    match IntTy.ofShape? b s with
    | some t => if b == b' && s == s' && t.mem x && t.mem y then some (t, x, y) else none
    | none => none
  | _ => none

/-- One integer operand of a signed integer type, in its range. -/
def sint1? (vs : List Owned) : Option (IntTy × Int) :=
  match int1? vs with
  | some (t, x) => if t.signed then some (t, x) else none
  | none => none

/-- An integer operand and a `u32` shift amount. -/
def intShift? : List Owned → Option (IntTy × Int × Nat)
  | [.int b s x, .int 32 false y] =>
    match IntTy.ofShape? b s with
    | some t => if t.mem x && IntTy.u32.mem y then some (t, x, y.toNat) else none
    | none => none
  | _ => none

/-! ## Admitting operand types -/

/-- An integer T: an integer type, or a type parameter whose bound admits
only integer types [FN-2]. -/
def isIntegerTy (ctx : List Bound) : Ty → Bool
  | .int b s => (IntTy.ofShape? b s).isSome
  | .param k => boundOf ctx k == .int
  | _ => false

/-- A signed integer T: a signed integer type; no bound admits only signed
types. -/
def isSignedIntTy : Ty → Bool
  | .int b true => (IntTy.ofShape? b true).isSome
  | _ => false

/-- A float F: a float type, or a type parameter whose bound admits only float
types. -/
def isFloatTy (ctx : List Bound) : Ty → Bool
  | .float b => (FloatFmt.ofWidth? b).isSome
  | .param k => boundOf ctx k == .float
  | _ => false

/-- `u32`. -/
def Ty.u32 : Ty := .int 32 false

/-- The type arguments of a row that writes none: none, or the one its
operands select, T, which a relation's domain atom names [REL-1]. -/
def selfArg (targs : List Ty) (t : Ty) : Bool :=
  match targs with
  | [] => true
  | [x] => x == t
  | _ => false

/-- (T, T), T integer, with no written type argument; the Result type from T. -/
def admitsInt2 (res : Ty → Ty) (_inv : Inventory) (ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, [t, u] => if selfArg targs t && isIntegerTy ctx t && t == u then some (res t) else none
  | _, _ => none

/-- (T), T integer. -/
def admitsInt1 (res : Ty → Ty) (_inv : Inventory) (ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, [t] => if selfArg targs t && isIntegerTy ctx t then some (res t) else none
  | _, _ => none

/-- (T), T signed integer. -/
def admitsSigned1 (res : Ty → Ty) (_inv : Inventory) (_ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, [t] => if selfArg targs t && isSignedIntTy t then some (res t) else none
  | _, _ => none

/-- (T, u32), T integer. -/
def admitsShift (res : Ty → Ty) (_inv : Inventory) (ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, [t, u] => if selfArg targs t && isIntegerTy ctx t && u == Ty.u32 then some (res t) else none
  | _, _ => none

/-- A family with no written type arguments selects its one row. -/
def selectsNone (_ctx : List Bound) (_o : Op) (targs : List Ty) : Bool := targs.length ≤ 1

/-- The integer type T of the operands, when it is one type. -/
def FactCtx.intTy? (c : FactCtx) : Option IntTy :=
  match c.tys with
  | t :: _ =>
    match NumTy.ofTy? t with
    | some (.int i) => some i
    | _ => none
  | [] => none

/-! ## Operands of one value -/

/-- The operands of types `tys`, the first of them operand `i`, when each is an
integer whose interval is one value; none otherwise. -/
def FactCtx.singlesFrom (c : FactCtx) : Nat → List Ty → Option (List Owned)
  | _, [] => some []
  | i, .int b s :: tys =>
    match c.constInt? i, c.singlesFrom (i + 1) tys with
    | some z, some vs => some (.int b s z :: vs)
    | _, _ => none
  | _, _ :: _ => none

/-- r is the integer z, for an integer value z; nothing for another value. -/
def valueFacts : Owned → List ResultFact
  | .int b s z =>
    match IntTy.ofShape? b s with
    | some t => if t.mem z then itvFacts t z z else []
    | none => []
  | _ => []

/-- The facts that a row's value is `v`: of an integer, and on the edge that
selects `Ok` of the integer payload of a checked row's value. -/
def resultFacts : Owned → List ResultFact
  | .agg false 0 (.full z .nil) => (valueFacts z).map ResultFact.onOk
  | v => valueFacts v

-- spec OP-17 c4dc1cc8b54b74a0
/-- Where every operand's interval is one value, a row's integer result has
the row's value at those values, whatever its facts cell says; a row with no
value there publishes nothing. A row whose value reads the NaN rule gives a
float, which has no interval. -/
def ScalarRow.singleFacts (row : ScalarRow) (o : Op) (c : FactCtx) : List ResultFact :=
  if row.readsNanRule then [] else
  match c.singlesFrom 0 c.tys with
  | some vs => ((row.eval .canonical o c.targs vs).map resultFacts).getD []
  | none => []

/-- The Result facts a row publishes at a step: those of its facts cell, and
its value at operands of one value. -/
def ScalarRow.stepFacts (row : ScalarRow) (o : Op) (c : FactCtx) : List ResultFact :=
  row.facts o c ++ row.singleFacts o c

/-- No accumulation identity. -/
def noIdentity (_o : Op) (_t : Ty) : Option Owned := none

/-- No Domain predicate. -/
def noPred (_o : Op) : Option Op := none

/-- No result facts. -/
def noFacts (_o : Op) (_c : FactCtx) : List ResultFact := []

/-- The facts that read T's width or range, K, m or M, at a concrete T: a
type parameter's are no one type's, so these are published at its instances,
while a fact that reads only operand values, operand intervals or a concrete
Result type is published at the parameter too. -/
def atIntTy (c : FactCtx) (k : IntTy → List ResultFact) : List ResultFact :=
  match c.intTy? with
  | some t => k t
  | none => []

/-- The interval of an operand. -/
def iv (c : FactCtx) (i : Nat) : Itv := c.itv i

/-- The hull of a one-operand expression. -/
def hull1 (g : Int → Int) (p : List Itv) : Option Itv := cornerHull (fun xs => g (arg xs 0)) [p]

/-- The hull of a two-operand expression. -/
def hull2 (g : Int → Int → Int) (p q : List Itv) : Option Itv :=
  cornerHull (fun xs => g (arg xs 0) (arg xs 1)) [p, q]

/-- Whether a hull lies in [m, M]. -/
def hullWithin (t : IntTy) : Option Itv → Bool
  | some i => i.within t.lo t.hi
  | none => false

/-- `x >= 0` for a term. -/
def rNonneg (x : Term) : Rel := rLe (tK 0) x

/-- An end clamped to [m, M]. -/
def clampTo (t : IntTy) (z : Int) : Int := max t.lo (min z t.hi)

/-- A hull with each end clamped to [m, M]. -/
def clampFacts (t : IntTy) : Option Itv → List ResultFact
  | some i => itvFacts t (clampTo t i.lo) (clampTo t i.hi)
  | none => []

namespace ResultFact

/-- A fact with each name the list maps replaced by its term. -/
def substMany (m : List (String × Term)) : ResultFact → ResultFact
  | .plain r => .plain (Rel.substMany m r)
  | .whenC c f => .whenC c (substMany m f)
  | .whenG g f => .whenG (Rel.substMany m g) (substMany m f)
  | .family f => .family fun j => substMany m (f j)
  | .onOk f => .onOk (substMany m f)

end ResultFact

/-- The typed literal 1_T. -/
def tOne (t : IntTy) : Term := .lit t.bits t.signed 1

/-! ## The integer arithmetic of the rows -/

/-- The value of `/`: the quotient truncated toward zero. -/
def divValue (a b : Int) : Int := tquot a b

/-- The value of `%`: a - b * q, q the value of `/` at (a, b). -/
def remValue (a b : Int) : Int := a - b * divValue a b

/-- The Domain of `/` and `%`: b != 0, and when T is signed, a != m or
b != -1. -/
def divDomain (t : IntTy) (a b : Int) : Bool :=
  b != 0 && (!t.signed || a != t.lo || b != -1)

/-- The value of `ishl`, the fixed-width shift. -/
def ishlValue (t : IntTy) (a : Int) (b : Nat) : Int := wrap t (a * ((2 ^ b : Nat) : Int))

/-- The value of `ishr`: floor(a / 2^b), arithmetic for a signed T and
logical for an unsigned one, where a >= 0. -/
def ishrValue (a : Int) (b : Nat) : Int := fdivNat a (2 ^ b)

/-- The Domain of the exact rows of two integer operands. -/
def exactDomain : Op → IntTy → Int → Int → Bool
  | .add, t, a, b => t.mem (a + b)
  | .sub, t, a, b => t.mem (a - b)
  | .mul, t, a, b => t.mem (a * b)
  | .div, t, a, b => divDomain t a b
  | .rem, t, a, b => divDomain t a b
  | _, _, _, _ => false

/-- The value of the exact rows of two integer operands. -/
def exactValue : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => divValue a b
  | .rem, a, b => remValue a b
  | _, _, _ => 0

/-- The Domain of `ineg` and `iabs`: a != m. -/
def unaryDomain (t : IntTy) (a : Int) : Bool := a != t.lo

/-- The value of `ineg` and `iabs`. -/
def unaryValue : Op → Int → Int
  | .ineg, a => -a
  | .iabs, a => a.natAbs
  | _, _ => 0

/-- The Domain relation of the exact sum or difference: m <= e <= M. -/
def rangeRel (t : IntTy) (e : Term) : Rel := rAnd (rLe (tK t.lo) e) (rLe e (tK t.hi))

/-! ## The integer rows -/

-- spec TABLE.operation dbdc99eaa4484f9f
/-- `+`: defined when m <= a + b <= M, of value a + b, publishing r == a + b. -/
def rowAdd : ScalarRow where
  ops := [.add]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain o d := exactDomain o d.1 d.2.1 d.2.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (rangeRel t (.add (tOpd 0) (tOpd 1)))
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (exactValue o d.2.1 d.2.2)
  facts _ _ := [.plain (rEq tR (.add (tOpd 0) (tOpd 1)))]
  pred _ := some .addDefined
  identity := noIdentity

-- spec TABLE.operation 48cb7ccdfee80741
/-- `-`: defined when m <= a - b <= M, of value a - b, publishing r == a - b. -/
def rowSub : ScalarRow where
  ops := [.sub]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain o d := exactDomain o d.1 d.2.1 d.2.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (rangeRel t (.sub (tOpd 0) (tOpd 1)))
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (exactValue o d.2.1 d.2.2)
  facts _ _ := [.plain (rEq tR (.sub (tOpd 0) (tOpd 1)))]
  pred _ := some .subDefined
  identity := noIdentity

/-- The corner hull of a * b. -/
def mulHull (c : FactCtx) : Option Itv := hull2 (· * ·) [iv c 0] [iv c 1]

/-- The facts of `*`: the corner hull of a * b; when an operand is the
constant c and x is the other, r == c * x. -/
def mulFacts (c : FactCtx) : List ResultFact :=
  atIntTy c (fun t => hullFacts t (mulHull c)) ++
    (match c.constInt? 0, c.constInt? 1 with
     | some k, _ => [.whenC true (.plain (rEq tR (.mul (tK k) (tOpd 1))))]
     | none, some k => [.whenC true (.plain (rEq tR (.mul (tK k) (tOpd 0))))]
     | none, none => [])

-- spec TABLE.operation 93d3e3c7795dd266
/-- `*`: defined when m <= a * b <= M, a relation when an operand is constant,
and otherwise derived when the four products of the operands' interval
endpoints lie in [m, M]. -/
def rowMul : ScalarRow where
  ops := [.mul]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain o d := exactDomain o d.1 d.2.1 d.2.2
  always _ _ := false
  route _ c :=
    match c.intTy?, c.constInt? 0, c.constInt? 1 with
    | some t, some k, _ => .rel (rangeRel t (.mul (tK k) (tOpd 1)))
    | some t, none, some k => .rel (rangeRel t (.mul (tK k) (tOpd 0)))
    | some t, none, none => .corners (hullWithin t (mulHull c))
    | none, _, _ => .atomOnly
  value := .fixed fun o d => d.1.val (exactValue o d.2.1 d.2.2)
  facts _ c := mulFacts c
  pred _ := some .mulDefined
  identity := noIdentity

/-- The Domain relation of `/` and `%`: b != 0, and when T is signed, a != m
or b != -1. -/
def divRel (t : IntTy) : Rel :=
  let nz := Rel.cmp .ne (tOpd 1) (tK 0)
  if t.signed then rAnd nz (.truth2 .bor (.cmp .ne (tOpd 0) (tK t.lo)) (.cmp .ne (tOpd 1) (tK (-1))))
  else nz

/-- The facts of `/`. -/
def divFacts (c : FactCtx) : List ResultFact :=
  .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (tOpd 0))) ::
  atIntTy c fun t =>
    hullFacts t (hull2 divValue [iv c 0] (splitDivisor (iv c 1))) ++
    (if t.signed then []
     else
       [.plain (rLe (.row "*" [] (.cons tR (.cons (tOpd 1) .nil))) (tOpd 0)),
        .plain (rLe (.row "*" [] (.cons (tOpd 1) (.cons tR .nil))) (tOpd 0)),
        .family fun j =>
          .whenG (rLe (.sub (tOpd 0) (.mul (tK ((j : Int) + 1)) (tOpd 1))) (tK (-1)))
            (.plain (rLe tR (tK j)))] ++
       (match c.constInt? 1 with
        | some k =>
          [.whenC true (.plain (rLe (.mul (tK k) tR) (tOpd 0))),
           .whenC true (.plain (rLe (tOpd 0) (.add (.mul (tK k) tR) (tK (k - 1)))))]
        | none => []))

-- spec TABLE.operation b6f475f18e1fd520
-- spec OP-17 0ba4dc0190d3669f
/-- `/`: defined when b != 0, and when T is signed, a != m or b != -1; the
quotient truncated toward zero. Its facts include the family, for each
integer j >= 0, of r <= j where a - (j + 1) * b <= -1. -/
def rowDiv : ScalarRow where
  ops := [.div]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain o d := exactDomain o d.1 d.2.1 d.2.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (divRel t)
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (exactValue o d.2.1 d.2.2)
  facts _ c := divFacts c
  pred _ := some .divDefined
  identity := noIdentity

/-- D = max(abs(b0), abs(b1)) of `%`'s interval. -/
def remD (b : Itv) : Int := max b.lo.natAbs b.hi.natAbs

/-- The facts of `%`. -/
def remFacts (c : FactCtx) : List ResultFact :=
  [.whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rNonneg tR)),
   .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (tOpd 0))),
   .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (.sub (tOpd 1) (tK 1))))] ++
  atIntTy c fun t =>
    let a := iv c 0
    let d := remD (iv c 1)
    itvFacts t (min 0 (max a.lo (1 - d))) (max 0 (min a.hi (d - 1))) ++
    (match t.signed, c.constInt? 1 with
     | false, some k =>
       let q : Term := .row "/" [] (.cons (tOpd 0) (.cons (tOpd 1) .nil))
       .whenC true (.plain (rEq tR (.sub (tOpd 0) (.mul (tK k) q)))) ::
         (divFacts c).map (·.substMany [("r", q)])
     | _, _ => [])

-- spec TABLE.operation b02a1b92566b61b6
/-- `%`: defined as `/` is; a - b * q, q the value of `/` at (a, b), zero or
of a's sign. -/
def rowRem : ScalarRow where
  ops := [.rem]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain o d := exactDomain o d.1 d.2.1 d.2.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (divRel t)
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (exactValue o d.2.1 d.2.2)
  facts _ c := remFacts c
  pred _ := some .remDefined
  identity := noIdentity

-- spec TABLE.operation bc4b52eca8c07433
/-- `ineg`: defined when a != m, of value -a. -/
def rowIneg : ScalarRow where
  ops := [.ineg]
  admits := admitsSigned1 id
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := sint1? vs
  domain _ d := unaryDomain d.1 d.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (.cmp .ne (tOpd 0) (tK t.lo))
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (unaryValue o d.2)
  facts _ _ := [.plain (rEq tR (.sub (tK 0) (tOpd 0)))]
  pred _ := some .inegDefined
  identity := noIdentity

/-- The corner hull of abs(a), a split. -/
def absHull (c : FactCtx) : Option Itv := hull1 (fun x => (x.natAbs : Int)) (splitSigned (iv c 0))

-- spec TABLE.operation 1d1a45d907bca31d
/-- `iabs`: defined when a != m, of value abs(a). -/
def rowIabs : ScalarRow where
  ops := [.iabs]
  admits := admitsSigned1 id
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := sint1? vs
  domain _ d := unaryDomain d.1 d.2
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (.cmp .ne (tOpd 0) (tK t.lo))
    | none => .atomOnly
  value := .fixed fun o d => d.1.val (unaryValue o d.2)
  facts _ c := atIntTy c (fun t => hullFacts t (absHull c)) ++ [.plain (rLe (tOpd 0) tR)]
  pred _ := some .iabsDefined
  identity := noIdentity

/-- The corner hull of a * 2^s. -/
def shlHull (t : IntTy) (c : FactCtx) : Option Itv :=
  hull2 (fun x s => x * 2 ^ s.toNat) [iv c 0] [shiftItv t (iv c 1)]

/-- The facts of `ishl` and `ishl.wrap`: when a0 >= 0 and the corner hull of
a * 2^s lies in [m, M], that hull. -/
def shlFacts (c : FactCtx) : List ResultFact :=
  atIntTy c fun t =>
    hullWhen t (decide (0 ≤ (iv c 0).lo) && hullWithin t (shlHull t c)) (shlHull t c)

-- spec TABLE.operation 311dda3226dffd97
/-- `ishl`: defined when b <= K - 1; wrap_T(a * 2^b), the fixed-width shift. -/
def rowIshl : ScalarRow where
  ops := [.ishl]
  admits := admitsShift id
  selects := selectsNone
  In := IntTy × Int × Nat
  decode _ _ vs := intShift? vs
  domain _ d := decide (d.2.2 + 1 ≤ d.1.bits)
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (rLe (tOpd 1) (tK ((t.bits : Int) - 1)))
    | none => .atomOnly
  value := .fixed fun _ d => d.1.val (ishlValue d.1 d.2.1 d.2.2)
  facts _ c := shlFacts c
  pred _ := some .ishlDefined
  identity := noIdentity

/-- The corner hull of floor(a / 2^s). -/
def shrHull (t : IntTy) (c : FactCtx) : Option Itv :=
  hull2 (fun x s => fdivNat x (2 ^ s.toNat)) [iv c 0] [shiftItv t (iv c 1)]

/-- The facts of `ishr`. When T is unsigned, r is the value of `/` at (a, P)
with that row's facts, P being the value of `ishl` at (1_T, b) with that
row's facts, so that 1 <= P <= 2^(K - 1). -/
def shrFacts (c : FactCtx) : List ResultFact :=
  .whenG (rNonneg (tOpd 0)) (.plain (rLe tR (tOpd 0))) ::
  atIntTy c fun t =>
    hullFacts t (shrHull t c) ++
    (if t.signed then []
    else
      let p : Term := .row "ishl" [] (.cons (tOne t) (.cons (tOpd 1) .nil))
      let q : Term := .row "/" [] (.cons (tOpd 0) (.cons p .nil))
      let pc : FactCtx := { c with itvs := [some ⟨1, 1⟩, some (iv c 1)] }
      let pItv : Itv :=
        match shlHull t pc with
        | some i => i
        | none => ⟨1, 2 ^ (t.bits - 1)⟩
      let qc : FactCtx := { c with itvs := [some (iv c 0), some pItv] }
      .plain (rEq tR q) ::
        ((divFacts qc).map (·.substMany [("r", q), ("b", p)]) ++
          (shlFacts pc).map (·.substMany [("r", p), ("a", tOne t)])))

-- spec TABLE.operation 3ac3662f87a7eba2
/-- `ishr`: defined when b <= K - 1; floor(a / 2^b). -/
def rowIshr : ScalarRow where
  ops := [.ishr]
  admits := admitsShift id
  selects := selectsNone
  In := IntTy × Int × Nat
  decode _ _ vs := intShift? vs
  domain _ d := decide (d.2.2 + 1 ≤ d.1.bits)
  always _ _ := false
  route _ c :=
    match c.intTy? with
    | some t => .rel (rLe (tOpd 1) (tK ((t.bits : Int) - 1)))
    | none => .atomOnly
  value := .fixed fun _ d => d.1.val (ishrValue d.2.1 d.2.2)
  facts _ c := shrFacts c
  pred _ := some .ishrDefined
  identity := noIdentity

/-- The common shape of a total row of two operands of one integer type. -/
def int2Total (o : Op) (v : IntTy → Int → Int → Int) (fs : FactCtx → List ResultFact)
    (ident : IntTy → Option Int) : ScalarRow where
  ops := [o]
  admits := admitsInt2 id
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => d.1.val (v d.1 d.2.1 d.2.2)
  facts _ c := fs c
  pred := noPred
  identity _ ty :=
    match NumTy.ofTy? ty with
    | some (.int t) => (ident t).map t.val
    | _ => none

/-- The facts of `+wrap`: when the corner hull of a + b lies in [m, M], that
hull, b0 <= r - a <= b1 and a0 <= r - b <= a1. -/
def addWrapFacts (c : FactCtx) : List ResultFact :=
  atIntTy c fun t =>
    let h := hull2 (· + ·) [iv c 0] [iv c 1]
    let ok := hullWithin t h
    hullWhen t ok h ++
      [.whenC ok (.plain (rLe (tK (iv c 1).lo) (.sub tR (tOpd 0)))),
       .whenC ok (.plain (rLe (.sub tR (tOpd 0)) (tK (iv c 1).hi))),
       .whenC ok (.plain (rLe (tK (iv c 0).lo) (.sub tR (tOpd 1)))),
       .whenC ok (.plain (rLe (.sub tR (tOpd 1)) (tK (iv c 0).hi)))]

-- spec TABLE.operation 5fa54fc0778c1cfc
/-- `+wrap`: wrap_T(a + b), total, with accumulation identity 0. -/
def rowAddWrap : ScalarRow :=
  int2Total .addWrap (fun t a b => wrap t (a + b)) addWrapFacts (fun _ => some 0)

/-- The facts of `-wrap`. -/
def subWrapFacts (c : FactCtx) : List ResultFact :=
  atIntTy c fun t =>
    let h := hull2 (· - ·) [iv c 0] [iv c 1]
    let ok := hullWithin t h
    hullWhen t ok h ++
      [.whenC ok (.plain (rLe (tK (-(iv c 1).hi)) (.sub tR (tOpd 0)))),
       .whenC ok (.plain (rLe (.sub tR (tOpd 0)) (tK (-(iv c 1).lo))))]

-- spec TABLE.operation c538be66137e182a
/-- `-wrap`: wrap_T(a - b), total. -/
def rowSubWrap : ScalarRow :=
  int2Total .subWrap (fun t a b => wrap t (a - b)) subWrapFacts (fun _ => none)

-- spec TABLE.operation 33e354c4d758f79a
/-- `*wrap`: wrap_T(a * b), total, with accumulation identity 1. -/
def rowMulWrap : ScalarRow :=
  int2Total .mulWrap (fun t a b => wrap t (a * b))
    (fun c => atIntTy c fun t => hullWhen t (hullWithin t (mulHull c)) (mulHull c)) (fun _ => some 1)

/-- The common shape of a total row of one signed integer operand. -/
def signed1Total (o : Op) (v : IntTy → Int → Int) (fs : FactCtx → List ResultFact) : ScalarRow where
  ops := [o]
  admits := admitsSigned1 id
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := sint1? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => d.1.val (v d.1 d.2)
  facts _ c := fs c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 09b91ec1677de1bb
/-- `ineg.wrap`: wrap_T(-a); when a0 >= m + 1, the corner hull of -a. -/
def rowInegWrap : ScalarRow :=
  signed1Total .inegWrap (fun t a => wrap t (-a)) fun c =>
    atIntTy c fun t => hullWhen t (decide (t.lo + 1 ≤ (iv c 0).lo)) (hull1 (fun x => -x) [iv c 0])

-- spec TABLE.operation 249c3498c90c8ff7
/-- `iabs.wrap`: wrap_T(abs(a)), so m gives m; when a0 >= m + 1, the corner
hull of abs(a), a split, and a <= r. -/
def rowIabsWrap : ScalarRow :=
  signed1Total .iabsWrap (fun t a => wrap t a.natAbs) fun c =>
    atIntTy c fun t =>
      let ok := decide (t.lo + 1 ≤ (iv c 0).lo)
      hullWhen t ok (absHull c) ++ [.whenC ok (.plain (rLe (tOpd 0) tR))]

/-- The common shape of a total shift row. -/
def shiftTotal (o : Op) (v : IntTy → Int → Nat → Int) (fs : FactCtx → List ResultFact) :
    ScalarRow where
  ops := [o]
  admits := admitsShift id
  selects := selectsNone
  In := IntTy × Int × Nat
  decode _ _ vs := intShift? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => d.1.val (v d.1 d.2.1 d.2.2)
  facts _ c := fs c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 24ab75e23b482915
/-- `ishl.wrap`: wrap_T(a * 2^(b mod K)). -/
def rowIshlWrap : ScalarRow :=
  shiftTotal .ishlWrap (fun t a b => ishlValue t a (b % t.bits)) shlFacts

-- spec TABLE.operation 6f3a929f617f20b5
/-- `ishr.wrap`: floor(a / 2^(b mod K)). -/
def rowIshrWrap : ScalarRow :=
  shiftTotal .ishrWrap (fun t a b => ishrValue a (b % t.bits)) fun c =>
    (atIntTy c fun t => hullFacts t (shrHull t c)) ++ [.whenG (rNonneg (tOpd 0)) (.plain (rLe tR (tOpd 0)))]

/-- The exact row a domain query names. -/
def Op.exactOf : Op → Op
  | .addDefined | .addChecked => .add
  | .subDefined | .subChecked => .sub
  | .mulDefined | .mulChecked => .mul
  | .divDefined | .divChecked => .div
  | .remDefined | .remChecked => .rem
  | .inegDefined | .inegChecked => .ineg
  | .iabsDefined | .iabsChecked => .iabs
  | .ishlDefined => .ishl
  | .ishrDefined => .ishr
  | .cvtDefined | .cvtChecked => .cvt
  | o => o

-- spec TABLE.operation f73f83433c7f81f1
/-- `+defined` to `%defined`: True() exactly when the Domain of the row each
names holds at (a, b). -/
def rowDefined2 : ScalarRow where
  ops := [.addDefined, .subDefined, .mulDefined, .divDefined, .remDefined]
  admits := admitsInt2 (fun _ => Ty.bool)
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d => Owned.bool (exactDomain o.exactOf d.1 d.2.1 d.2.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation edac1dea2b5e1df5
/-- `ineg.defined`, `iabs.defined`: True() exactly when a != m. -/
def rowDefined1 : ScalarRow where
  ops := [.inegDefined, .iabsDefined]
  admits := admitsSigned1 (fun _ => Ty.bool)
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := sint1? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => Owned.bool (unaryDomain d.1 d.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 6c018046334f3caa
/-- `ishl.defined`, `ishr.defined`: True() exactly when b <= K - 1. -/
def rowDefinedShift : ScalarRow where
  ops := [.ishlDefined, .ishrDefined]
  admits := admitsShift (fun _ => Ty.bool)
  selects := selectsNone
  In := IntTy × Int × Nat
  decode _ _ vs := intShift? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => Owned.bool (decide (d.2.2 + 1 ≤ d.1.bits))
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- The positive domain atom of an exact integer row at (a, b), or at a. -/
def exactAtom : Op → Rel
  | .ineg => .bare (.row "ineg.defined" [] (.cons (tOpd 0) .nil))
  | .iabs => .bare (.row "iabs.defined" [] (.cons (tOpd 0) .nil))
  | o => .defined (o.spelling ++ "defined") (tOpd 0) (tOpd 1)

/-- The facts of an exact integer row. -/
def exactFacts (c : FactCtx) : Op → List ResultFact
  | .add => rowAdd.facts .add c
  | .sub => rowSub.facts .sub c
  | .mul => rowMul.facts .mul c
  | .div => rowDiv.facts .div c
  | .rem => rowRem.facts .rem c
  | .ineg => rowIneg.facts .ineg c
  | .iabs => rowIabs.facts .iabs c
  | _ => []

/-- The facts of a checked row: on the edge that selects Ok [STATE-2], the
exact row's positive domain atom at the operands, and z, the exact row's value
there, with that row's result facts. -/
def checkedFacts (o : Op) (c : FactCtx) : List ResultFact :=
  .onOk (.plain (exactAtom o.exactOf)) :: (exactFacts c o.exactOf).map ResultFact.onOk

/-- `Overflow`. -/
def Ty.overflow : Ty := Ty.prelude "Overflow"

/-- `DivError`. -/
def Ty.divError : Ty := Ty.prelude "DivError"

-- spec TABLE.operation 1a32aaea268662a8
-- spec OP-17 2be65e3acb0f8ec7
/-- `+checked`, `-checked`, `*checked`: Ok(value: z) when the Domain of the
exact row holds at (a, b), z being that row's value there; otherwise
Err(error: Overflow()). The exact row is applied only where its Domain holds,
so evaluating a checked row applies no row outside its Domain. -/
def rowChecked3 : ScalarRow where
  ops := [.addChecked, .subChecked, .mulChecked]
  admits := admitsInt2 (fun t => Ty.result t Ty.overflow)
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d =>
    if exactDomain o.exactOf d.1 d.2.1 d.2.2 then okValue (d.1.val (exactValue o.exactOf d.2.1 d.2.2))
    else errValue (tagValue 0)
  facts o c := checkedFacts o c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 537149e301a3b923
/-- `/checked`, `%checked`: Err(error: DivideByZero()) when b == 0;
Err(error: DivOverflow()) when T is signed, a == m and b == -1; otherwise
Ok(value: z), z being the value of `/` or `%` at (a, b). -/
def rowCheckedDiv : ScalarRow where
  ops := [.divChecked, .remChecked]
  admits := admitsInt2 (fun t => Ty.result t Ty.divError)
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d =>
    if d.2.2 == 0 then errValue (tagValue 0)
    else if !exactDomain o.exactOf d.1 d.2.1 d.2.2 then errValue (tagValue 1)
    else okValue (d.1.val (exactValue o.exactOf d.2.1 d.2.2))
  facts o c := checkedFacts o c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation d4bd8c30ae2985c1
/-- `ineg.checked`, `iabs.checked`: Ok(value: z) when a != m, z being the
value of `ineg` or `iabs` at a; otherwise Err(error: Overflow()). -/
def rowChecked1 : ScalarRow where
  ops := [.inegChecked, .iabsChecked]
  admits := admitsSigned1 (fun t => Ty.result t Ty.overflow)
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := sint1? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d =>
    if unaryDomain d.1 d.2 then okValue (d.1.val (unaryValue o.exactOf d.2)) else errValue (tagValue 0)
  facts o c := checkedFacts o c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation e0773d81e3941083
/-- `+sat`: a + b clamped to [m, M], with accumulation identity 0 when T is
unsigned. -/
def rowAddSat : ScalarRow :=
  int2Total .addSat (fun t a b => clampTo t (a + b))
    (fun c => (atIntTy c fun t => clampFacts t (hull2 (· + ·) [iv c 0] [iv c 1])) ++
        [.whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe (tOpd 0) tR)),
         .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe (tOpd 1) tR))])
    (fun t => if t.signed then none else some 0)

-- spec TABLE.operation de05800b6ae38427
/-- `-sat`: a - b clamped to [m, M]. -/
def rowSubSat : ScalarRow :=
  int2Total .subSat (fun t a b => clampTo t (a - b))
    (fun c => (atIntTy c fun t => clampFacts t (hull2 (· - ·) [iv c 0] [iv c 1])) ++
        [.whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (tOpd 0)))])
    (fun _ => none)

-- spec TABLE.operation 3eccff9b0cbe97b8
/-- `*sat`: a * b clamped to [m, M]. -/
def rowMulSat : ScalarRow :=
  int2Total .mulSat (fun t a b => clampTo t (a * b))
    (fun c => (atIntTy c fun t => clampFacts t (mulHull c)) ++
        [.whenG (rAnd (rNonneg (tOpd 0)) (rLe (tK 1) (tOpd 1))) (.plain (rLe (tOpd 0) tR)),
         .whenG (rAnd (rNonneg (tOpd 1)) (rLe (tK 1) (tOpd 0))) (.plain (rLe (tOpd 1) tR))])
    (fun _ => none)

-- spec TABLE.operation a0dfffb06d6d9967
/-- `imin`: the lesser of a and b, with accumulation identity T's greatest
value. -/
def rowImin : ScalarRow :=
  int2Total .imin (fun _ a b => min a b)
    (fun c => atIntTy c (fun t => itvFacts t (min (iv c 0).lo (iv c 1).lo) (min (iv c 0).hi (iv c 1).hi)) ++
      [.plain (rLe tR (tOpd 0)), .plain (rLe tR (tOpd 1))])
    (fun t => some t.hi)

-- spec TABLE.operation 0942cf4ebedbe3ed
/-- `imax`: the greater of a and b, with accumulation identity T's least
value. -/
def rowImax : ScalarRow :=
  int2Total .imax (fun _ a b => max a b)
    (fun c => atIntTy c (fun t => itvFacts t (max (iv c 0).lo (iv c 1).lo) (max (iv c 0).hi (iv c 1).hi)) ++
      [.plain (rLe (tOpd 0) tR), .plain (rLe (tOpd 1) tR)])
    (fun t => some t.lo)

/-- floor(a * b / 2^K). -/
def mulhiValue (t : IntTy) (a b : Int) : Int := fdivNat (a * b) (2 ^ t.bits)

-- spec TABLE.operation 26838fb67198c8a9
/-- `imulhi`: floor(a * b / 2^K), the high half of the double-width product. -/
def rowImulhi : ScalarRow :=
  int2Total .imulhi mulhiValue
    (fun c => (atIntTy c fun t => hullFacts t (hull2 (mulhiValue t) [iv c 0] [iv c 1])) ++
        [.whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (tOpd 0))),
         .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe tR (tOpd 1)))])
    (fun _ => none)

/-- A bitwise operation on a's and b's K-bit two's complements. -/
def bitValue (op : Bool → Bool → Bool) (t : IntTy) (a b : Int) : Int :=
  ofTwos t (bitwiseK op t.bits (twos t a) (twos t b))

/-- The value whose K bits are all one. -/
def allOnes (t : IntTy) : Int := ofTwos t (2 ^ t.bits - 1)

-- spec OP-17 c3a4c1df968ddc94
-- spec TABLE.operation bd45418d2440af61
/-- `iand`: the bitwise and of a's and b's K-bit two's complements, with
accumulation identity the value whose K bits are all one. Its bounds hold for
nonnegative operands, whose two's-complement bits are their binary digits. -/
def rowIand : ScalarRow :=
  int2Total .iand (bitValue (· && ·))
    (fun c =>
      let a := iv c 0
      let b := iv c 1
      [.whenC (decide (0 ≤ a.lo) || decide (0 ≤ b.lo)) (.plain (rNonneg tR))] ++
        (if 0 ≤ a.lo then [.whenC true (.plain (rLe tR (tK a.hi)))] else []) ++
        (if 0 ≤ b.lo then [.whenC true (.plain (rLe tR (tK b.hi)))] else []) ++
        [.whenG (rNonneg (tOpd 0)) (.plain (rAnd (rNonneg tR) (rLe tR (tOpd 0)))),
         .whenG (rNonneg (tOpd 1)) (.plain (rAnd (rNonneg tR) (rLe tR (tOpd 1))))])
    (fun t => some (allOnes t))

/-- 2^bitlen(max(a1, b1)) - 1. -/
def orCap (a b : Itv) : Int := 2 ^ (bitlen (max a.hi b.hi)).toNat - 1

-- spec TABLE.operation b46f6b005aa2c534
/-- `ior`: the bitwise or, with accumulation identity 0. -/
def rowIor : ScalarRow :=
  int2Total .ior (bitValue (· || ·))
    (fun c =>
      (atIntTy c fun t =>
        let a := iv c 0
        let b := iv c 1
        let ok := decide (0 ≤ a.lo) && decide (0 ≤ b.lo)
        (itvFacts t (max a.lo b.lo) (min (a.hi + b.hi) (orCap a b))).map (ResultFact.whenC ok ·)) ++
        [.whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe (tOpd 0) tR)),
         .whenG (rAnd (rNonneg (tOpd 0)) (rNonneg (tOpd 1))) (.plain (rLe (tOpd 1) tR))])
    (fun _ => some 0)

-- spec TABLE.operation 45796755fa67d417
/-- `ixor`: the bitwise exclusive or, with accumulation identity 0. -/
def rowIxor : ScalarRow :=
  int2Total .ixor (bitValue (· != ·))
    (fun c => atIntTy c fun t =>
      let a := iv c 0
      let b := iv c 1
      (itvFacts t 0 (min (a.hi + b.hi) (orCap a b))).map
        (ResultFact.whenC (decide (0 ≤ a.lo) && decide (0 ≤ b.lo)) ·))
    (fun _ => some 0)

/-- The common shape of a total row of one integer operand. -/
def int1Total (o : Op) (res : Ty → Ty) (v : IntTy → Int → Owned) (fs : FactCtx → List ResultFact) :
    ScalarRow where
  ops := [o]
  admits := admitsInt1 res
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs := int1? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => v d.1 d.2
  facts _ c := fs c
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation b3acc2abf6379a9e
/-- `inot`: M + m - a, the bitwise complement of a's K bits. -/
def rowInot : ScalarRow :=
  int1Total .inot id (fun t a => t.val (t.hi + t.lo - a))
    (fun c => atIntTy c fun t => [.plain (rEq tR (.sub (tK (t.hi + t.lo)) (tOpd 0)))])

/-- a's K bits rotated left by s mod K. -/
def rotlValue (t : IntTy) (a : Int) (s : Nat) : Int :=
  ofTwos t (rotlK t.bits (s % t.bits) (twos t a))

-- spec TABLE.operation 3402d47763032ca4
/-- `irotl`, `irotr`: a's K bits rotated left or right by b mod K. -/
def rowIrot : ScalarRow where
  ops := [.irotl, .irotr]
  admits := admitsShift id
  selects := selectsNone
  In := IntTy × Int × Nat
  decode _ _ vs := intShift? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d =>
    match o with
    | .irotr => d.1.val (rotlValue d.1 d.2.1 ((d.1.bits - d.2.2 % d.1.bits) % d.1.bits))
    | _ => d.1.val (rotlValue d.1 d.2.1 d.2.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- A `u32` result. -/
def u32V (n : Nat) : Owned := IntTy.u32.val n

-- spec TABLE.operation 1b3ffb4524f33195
/-- `ipopcount`: the number of one bits among a's K bits. -/
def rowIpopcount : ScalarRow :=
  int1Total .ipopcount (fun _ => Ty.u32) (fun t a => u32V (popcountK t.bits (twos t a)))
    (fun c =>
      let a := iv c 0
      (itvFacts .u32 (if 1 ≤ a.lo then 1 else 0) (bitlen a.hi)).map (ResultFact.whenC (decide (0 ≤ a.lo)) ·) ++
        atIntTy c fun t => (itvFacts .u32 0 t.bits).map (ResultFact.whenC (decide (a.lo ≤ -1)) ·))

-- spec TABLE.operation f9a305d8b92570f3
/-- `iclz`: the number of zero bits above the highest one bit among a's K
bits, and K when a is zero. -/
def rowIclz : ScalarRow :=
  int1Total .iclz (fun _ => Ty.u32) (fun t a => u32V (clzK t.bits (twos t a)))
    (fun c => atIntTy c fun t =>
      let a := iv c 0
      (itvFacts .u32 ((t.bits : Int) - bitlen a.hi) ((t.bits : Int) - bitlen a.lo)).map
          (ResultFact.whenC (decide (0 ≤ a.lo)) ·) ++
        (itvFacts .u32 0 t.bits).map (ResultFact.whenC (decide (a.lo ≤ -1)) ·))

-- spec TABLE.operation 7c0172047d860fc4
/-- `ictz`: the number of zero bits below the lowest one bit among a's K
bits, and K when a is zero. -/
def rowIctz : ScalarRow :=
  int1Total .ictz (fun _ => Ty.u32) (fun t a => u32V (ctzK t.bits (twos t a)))
    (fun c =>
      let a := iv c 0
      (itvFacts .u32 0 (bitlen a.hi - 1)).map (ResultFact.whenC (decide (1 ≤ a.lo)) ·) ++
        atIntTy c fun t => (itvFacts .u32 0 t.bits).map (ResultFact.whenC (decide (a.lo ≤ 0)) ·))

/-- (T), T integer of width 16 or more. -/
def admitsBswap (_inv : Inventory) (ctx : List Bound) (_o : Op) : List Ty → List Ty → Option Ty
  | targs, [t] =>
    match t with
    | .int b _ => if selfArg targs t && isIntegerTy ctx t && 16 ≤ b then some t else none
    | _ => none
  | _, _ => none

-- spec TABLE.operation 1890133b9fb17c49
/-- `ibswap`: a's K bits with their bytes in reverse order. -/
def rowIbswap : ScalarRow where
  ops := [.ibswap]
  admits := admitsBswap
  selects := selectsNone
  In := IntTy × Int
  decode _ _ vs :=
    match int1? vs with
    | some d => if 16 ≤ d.1.bits then some d else none
    | none => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun _ d => d.1.val (ofTwos d.1 (bswapK (d.1.bits / 8) (twos d.1 d.2)))
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 3b79ac8c4e293fbe
/-- `<`, `<=`, `>`, `>=`: True() exactly when a < b, a <= b, a > b or a >= b
as mathematical integers. -/
def rowOrder : ScalarRow where
  ops := [.lt, .le, .gt, .ge]
  admits := admitsInt2 (fun _ => Ty.bool)
  selects := selectsNone
  In := IntTy × Int × Int
  decode _ _ vs := int2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := .fixed fun o d =>
    Owned.bool (match o with
      | .lt => decide (d.2.1 < d.2.2)
      | .le => decide (d.2.1 ≤ d.2.2)
      | .gt => decide (d.2.1 > d.2.2)
      | _ => decide (d.2.1 ≥ d.2.2))
  facts := noFacts
  pred := noPred
  identity := noIdentity

end Kernel
