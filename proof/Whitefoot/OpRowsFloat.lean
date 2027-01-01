module

public import Whitefoot.OpRows
public import Whitefoot.Equality

/-!
# The operation table's equality, reinterpretation, float, Boolean and
conversion rows (OP-17)

The value rows after the integer ones, each one `ScalarRow` as `OpRows.lean`
gives the shape. Float rows compute in IEEE 754 binary32 and binary64 by
`Float.lean`'s own arithmetic, over the encodings that are values
(`isFloatValue`).
-/

@[expose] public section


namespace Kernel

/-! ## Value equality and the integer reinterpretation -/

/-- (T, T), T an equality type [OP-16]. -/
def admitsEq (inv : Inventory) (ctx : List Bound) (_o : Op) : List Ty → List Ty → Option Ty
  | targs, [t, u] => if selfArg targs t && decideEq inv ctx t && t == u then some Ty.bool else none
  | _, _ => none

-- spec TABLE.operation dfa05be687defa04
/-- `==`, `!=`: True() exactly when a and b are the same value [OP-16], and
for `!=` exactly when they are not. -/
def rowEq : ScalarRow where
  ops := [.eq, .ne]
  admits := admitsEq
  selects := selectsNone
  In := Owned × Owned
  decode _ _ vs :=
    match vs with
    | [a, b] => some (a, b)
    | _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun o d =>
    match o with
    | .ne => Owned.bool (neqValue d.1 d.2)
    | _ => Owned.bool (eqValue d.1 d.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- The integer types of a written pair `<Src, Dst>`. -/
def intPair? : List Ty → Option (IntTy × IntTy)
  | [s, d] =>
    match NumTy.ofTy? s, NumTy.ofTy? d with
    | some (.int a), some (.int b) => some (a, b)
    | _, _ => none
  | _ => none

/-- Whether a pair is `i8` and `u8`, `i16` and `u16`, `i32` and `u32`, or
`i64` and `u64`, either way. -/
def reinterpretIntPair (s d : IntTy) : Bool := s.bits == d.bits && s.signed != d.signed

/-- Whether an integer value is a value of an integer type. -/
def intValueOf (t : IntTy) : Owned → Option Int
  | .int b s x => if b == t.bits && s == t.signed && t.mem x then some x else none
  | _ => none

/-- The facts of the integer reinterpretation into Dst of width K. -/
def reinterpretFacts (c : FactCtx) : List ResultFact :=
  match intPair? c.targs with
  | some (_, d) =>
    let a := iv c 0
    let k : Int := (2 ^ d.bits : Nat)
    let h : Int := (2 ^ (d.bits - 1) : Nat)
    (itvFacts d a.lo a.hi).map (ResultFact.whenC (a.within d.lo d.hi)) ++
      (if d.signed then [] else
        (itvFacts d (a.lo + k) (a.hi + k)).map (ResultFact.whenC (decide (a.hi ≤ -1)))) ++
      (if d.signed then
        (itvFacts d (a.lo - k) (a.hi - k)).map (ResultFact.whenC (decide (h ≤ a.lo))) else []) ++
      [.whenG (rangeRel d (tOpd 0)) (.plain (rEq tR (tOpd 0)))] ++
      (if d.signed then
        [.whenG (rLe (tK h) (tOpd 0)) (.plain (rEq tR (.sub (tOpd 0) (tK k))))]
       else [.whenG (rLe (tOpd 0) (tK (-1))) (.plain (rEq tR (.add (tOpd 0) (tK k))))])
  | none => []

-- spec TABLE.operation 3c48e8470d67b8b7
/-- `reinterpret` between the two integer types of one width: the value of
Dst with a's K bits, wrap_Dst(a). -/
def rowReinterpretInt : ScalarRow where
  ops := [.reinterpret]
  admits _ _ _ targs tys :=
    match intPair? targs, tys with
    | some (s, d), [t] => if reinterpretIntPair s d && t == s.ty then some d.ty else none
    | _, _ => none
  selects _ _ targs :=
    match intPair? targs with
    | some (s, d) => reinterpretIntPair s d
    | none => false
  In := IntTy × IntTy × Int
  decode _ targs vs :=
    match intPair? targs, vs with
    | some (s, d), [a] =>
      if reinterpretIntPair s d then (intValueOf s a).map fun x => (s, d, x) else none
    | _, _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d => d.2.1.val (wrap d.2.1 d.2.2)
  facts _ c := reinterpretFacts c
  pred := noPred
  identity := noIdentity

/-! ## Floats -/

/-- Whether a value is a value of a numeric type. -/
def isValueOf : NumTy → Owned → Bool
  | .int t, .int b s x => b == t.bits && s == t.signed && t.mem x
  | .float f, .float w x => w == f.width && isFloatValue f x
  | _, _ => false

/-- A numeric pair `<Src, Dst>`. -/
def numPair? : List Ty → Option (NumTy × NumTy)
  | [s, d] =>
    match NumTy.ofTy? s, NumTy.ofTy? d with
    | some a, some b => some (a, b)
    | _, _ => none
  | _ => none

/-- Whether a pair is `i32` or `u32` and `f32`, or `i64` or `u64` and `f64`,
either way. -/
def reinterpretFloatPair : NumTy → NumTy → Bool
  | .int t, .float f => t.bits == f.width
  | .float f, .int t => t.bits == f.width
  | _, _ => false

-- spec TABLE.operation ac126bb81bfc0d87
/-- `reinterpret` between an integer type and the float type of its width:
to an integer type, the value of Dst with the bits of a's encoding; to a float
type, the value a's bits encode, every NaN encoding giving the one NaN. -/
def rowReinterpretFloat : ScalarRow where
  ops := [.reinterpret]
  admits _ _ _ targs tys :=
    match numPair? targs, tys with
    | some (s, d), [t] => if reinterpretFloatPair s d && t == s.ty then some d.ty else none
    | _, _ => none
  selects _ _ targs :=
    match numPair? targs with
    | some (s, d) => reinterpretFloatPair s d
    | none => false
  In := NumTy × NumTy × Owned
  decode _ targs vs :=
    match numPair? targs, vs with
    | some (s, d), [a] => if reinterpretFloatPair s d && isValueOf s a then some (s, d, a) else none
    | _, _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d =>
    match d.1, d.2.1, d.2.2 with
    | .int t, .float f, .int _ _ x => f.val (floatOfBits f (twos t x))
    | .float _, .int t, .float _ b => t.val (ofTwos t b)
    | _, _, a => a
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- One float operand of a float type. -/
def flt1? : List Owned → Option (FloatFmt × Nat)
  | [.float w x] =>
    match FloatFmt.ofWidth? w with
    | some f => if isFloatValue f x then some (f, x) else none
    | none => none
  | _ => none

/-- Two float operands of one float type. -/
def flt2? : List Owned → Option (FloatFmt × Nat × Nat)
  | [.float w x, .float w' y] =>
    match FloatFmt.ofWidth? w with
    | some f => if w == w' && isFloatValue f x && isFloatValue f y then some (f, x, y) else none
    | none => none
  | _ => none

/-- Three float operands of one float type. -/
def flt3? : List Owned → Option (FloatFmt × Nat × Nat × Nat)
  | [.float w x, .float w' y, .float w'' z] =>
    match FloatFmt.ofWidth? w with
    | some f =>
      if w == w' && w == w'' && isFloatValue f x && isFloatValue f y && isFloatValue f z then
        some (f, x, y, z)
      else none
    | none => none
  | _ => none

/-- (F, ...), F float, the operands all of one type. -/
def admitsFloat (n : Nat) (res : Ty → Ty) (_inv : Inventory) (ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, t :: ts =>
    if selfArg targs t && isFloatTy ctx t && ts.length + 1 == n && ts.all (· == t) then some (res t) else none
  | _, _ => none

/-- The common shape of a float row of two operands. -/
def float2Row (os : List Op) (res : Ty → Ty) (value : Op → FloatFmt × Nat × Nat → Owned) : ScalarRow where
  ops := os
  admits := admitsFloat 2 res
  selects := selectsNone
  In := FloatFmt × Nat × Nat
  decode _ _ vs := flt2? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := value
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- The common shape of a float row of one operand. -/
def float1Row (os : List Op) (value : Op → FloatFmt × Nat → Owned) : ScalarRow where
  ops := os
  admits := admitsFloat 1 id
  selects := selectsNone
  In := FloatFmt × Nat
  decode _ _ vs := flt1? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := value
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 6b828d235a4b3261
/-- `fadd.strict`, `fsub.strict`, `fmul.strict`, `fdiv.strict`: the IEEE 754
sum, difference, product or quotient, rounded once. -/
def rowFArith : ScalarRow :=
  float2Row [.fadd, .fsub, .fmul, .fdiv] id <| fun o d =>
    let r :=
      match o with
      | .fsub => fsub d.1 d.2.1 d.2.2
      | .fmul => fmul d.1 d.2.1 d.2.2
      | .fdiv => fdiv d.1 d.2.1 d.2.2
      | _ => fadd d.1 d.2.1 d.2.2
    d.1.val (r.toBits d.1)

-- spec TABLE.operation 84885103d9f1bf20
/-- `fsqrt.strict`: the IEEE 754 square root, rounded once. -/
def rowFsqrt : ScalarRow :=
  float1Row [.fsqrt] <| fun _ d => d.1.val ((fsqrt d.1 d.2).toBits d.1)

-- spec TABLE.operation 2e117d97662071a6
/-- `ffma.strict`: a * b + c, rounded once. -/
def rowFfma : ScalarRow where
  ops := [.ffma]
  admits := admitsFloat 3 id
  selects := selectsNone
  In := FloatFmt × Nat × Nat × Nat
  decode _ _ vs := flt3? vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d =>
    d.1.val ((ffma d.1 d.2.1 d.2.2.1 d.2.2.2).toBits d.1)
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 067a23a11e4714ba
/-- `fneg`: a with its sign bit flipped, and NaN for NaN. -/
def rowFneg : ScalarRow := float1Row [.fneg] <| fun _ d => d.1.val (fnegBits d.1 d.2)

-- spec TABLE.operation dd597e058b58d284
/-- `fabs`: a with its sign bit cleared, and NaN for NaN. -/
def rowFabs : ScalarRow := float1Row [.fabs] <| fun _ d => d.1.val (fabsBits d.1 d.2)

-- spec TABLE.operation 92eb38dd1c11ea91
/-- `fcopysign`: a's magnitude with b's sign, a NaN b counting as positive;
NaN when a is NaN. -/
def rowFcopysign : ScalarRow :=
  float2Row [.fcopysign] id <| fun _ d => d.1.val (fcopysignBits d.1 d.2.1 d.2.2)

-- spec TABLE.operation 95e0d8194f8ed1b8
/-- `fmin`, `fmax`: the IEEE 754-2019 minimum or maximum, NaN when either
operand is NaN, and -0 below +0. -/
def rowFminmax : ScalarRow :=
  float2Row [.fmin, .fmax] id <| fun o d =>
    d.1.val ((fminmax (o == .fmax) d.1 d.2.1 d.2.2).toBits d.1)

/-- The direction of an integral rounding. -/
def Op.toward : Op → Toward
  | .ffloor => .floor
  | .fceil => .ceil
  | .ftrunc => .trunc
  | _ => .even

-- spec TABLE.operation 449eb07b0032fce0
/-- `ffloor`, `fceil`, `ftrunc`, `froundeven`: a rounded to an integral value
of F toward -infinity, toward +infinity, toward zero, or to nearest with ties
to even, a zero result having a's sign; an infinity for itself; NaN for NaN. -/
def rowFround : ScalarRow :=
  float1Row [.ffloor, .fceil, .ftrunc, .froundeven] <| fun o d =>
    d.1.val ((froundTo o.toward d.1 d.2).toBits d.1)

-- spec TABLE.operation 51ed9f6a80f4d26a
/-- `frem`: NaN when a or b is NaN, a is infinite or b is zero; a when a is
finite and b infinite; otherwise a - b * t, exactly, t being a / b truncated
toward zero, the remainder with a's sign, a zero result's included. -/
def rowFrem : ScalarRow :=
  float2Row [.frem] id <| fun _ d => d.1.val ((frem d.1 d.2.1 d.2.2).toBits d.1)

/-- An ordered comparison's test of the order of two values that are not NaN. -/
def Op.order : Op → Ordering → Bool
  | .feq, o => o == .eq
  | .flt, o => o == .lt
  | .fle, o => o != .gt
  | .fgt, o => o == .gt
  | _, o => o != .lt

-- spec TABLE.operation d25f5efb321686fa
/-- `feq`, `flt`, `fle`, `fgt`, `fge`: ordered, False() when either operand is
NaN, and otherwise the comparison of the two values. -/
def rowFcmp : ScalarRow :=
  float2Row [.feq, .flt, .fle, .fgt, .fge] (fun _ => Ty.bool) <| fun o d =>
    Owned.bool (fcmp o.order d.1 d.2.1 d.2.2)

-- spec TABLE.operation fa719603ab18d58c
/-- `fne`: unordered, the negation of `feq` at (a, b). -/
def rowFne : ScalarRow :=
  float2Row [.fne] (fun _ => Ty.bool) <| fun _ d =>
    Owned.bool (!fcmp Op.feq.order d.1 d.2.1 d.2.2)

-- spec TABLE.operation c59bc60d2f5445fd
/-- `finf`, `fnan`, written <F>: positive infinity, and NaN. -/
def rowFconst : ScalarRow where
  ops := [.finf, .fnan]
  admits _ ctx _ targs tys :=
    match targs, tys with
    | [t], [] => if isFloatTy ctx t then some t else none
    | _, _ => none
  selects _ _ targs :=
    match targs with
    | [_] => true
    | _ => false
  In := FloatFmt
  decode _ targs vs :=
    match targs, vs with
    | [t], [] =>
      match NumTy.ofTy? t with
      | some (.float f) => some f
      | _ => none
    | _, _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun o f =>
    match o with
    | .fnan => f.val (canonicalNaN f)
    | _ => f.val (infBits f false)
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-! ## Booleans -/

/-- (Bool, ...). -/
def admitsBool (n : Nat) (_inv : Inventory) (_ctx : List Bound) (_o : Op) :
    List Ty → List Ty → Option Ty
  | targs, ts =>
    if selfArg targs Ty.bool && ts.length == n && ts.all (· == Ty.bool) then some Ty.bool else none

-- spec TABLE.operation 8543d39bebabbc47
/-- `band`, `bor`, `bxor`: the conjunction, disjunction or exclusive
disjunction of a and b, with accumulation identity `true` for `band` and
`false` for `bor` and `bxor`. -/
def rowBool2 : ScalarRow where
  ops := [.band, .bor, .bxor]
  admits := admitsBool 2
  selects := selectsNone
  In := Bool × Bool
  decode _ _ vs :=
    match vs with
    | [a, b] =>
      match boolOf? a, boolOf? b with
      | some x, some y => some (x, y)
      | _, _ => none
    | _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun o d =>
    Owned.bool (match o with
      | .band => d.1 && d.2
      | .bor => d.1 || d.2
      | _ => d.1 != d.2)
  facts := noFacts
  pred := noPred
  identity o ty :=
    if ty == Ty.bool then
      match o with
      | .band => some (Owned.bool true)
      | _ => some (Owned.bool false)
    else none

-- spec TABLE.operation 1b1f48ae86b16882
/-- `bnot`: the negation of a. -/
def rowBnot : ScalarRow where
  ops := [.bnot]
  admits := admitsBool 1
  selects := selectsNone
  In := Bool
  decode _ _ vs :=
    match vs with
    | [a] => boolOf? a
    | _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ x => Owned.bool (!x)
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-! ## Conversions -/

/-- The class of a conversion's pair of numeric types, which selects its row
of `cvt`. -/
inductive ConvClass where
  | same
  | intInt
  | intFloat
  | floatInt
  | f32f64
  | f64f32
  deriving DecidableEq, Repr

/-- The class of a pair. -/
def convClass (s d : NumTy) : ConvClass :=
  if s == d then .same
  else
    match s, d with
    | .int _, .int _ => .intInt
    | .int _, .float _ => .intFloat
    | .float _, .int _ => .floatInt
    | .float .f32, .float _ => .f32f64
    | .float _, .float _ => .f64f32

/-- The instances a written endpoint stands for: itself, or every type a type
parameter's numeric bound admits. -/
def endpointInstances (ctx : List Bound) : Ty → List NumTy
  | .param k =>
    match boundOf ctx k with
    | .int => IntTy.all.map .int
    | .float => FloatFmt.all.map .float
    | _ => []
  | t => (NumTy.ofTy? t).toList

-- spec OP-17 7f72a885b5ed60d0
-- spec OP-17 f011798e16209898
/-- The pairs of types a conversion's written endpoints stand for: each
occurrence of one parameter receiving the same type and distinct parameters
varying independently. There are at most the 100 ordered pairs of numeric
types, and an unbounded parameter stands for none. -/
def convPairs (ctx : List Bound) (ts td : Ty) : List (NumTy × NumTy) :=
  match ts, td with
  | .param k, .param k' =>
    if k == k' then (endpointInstances ctx ts).map fun x => (x, x)
    else (endpointInstances ctx ts).flatMap fun x => (endpointInstances ctx td).map (x, ·)
  | _, _ => (endpointInstances ctx ts).flatMap fun x => (endpointInstances ctx td).map (x, ·)

/-- Whether `cvt`'s Domain is always at a pair: between equal types and from
`f32` to `f64`. -/
def cvtAlways (s d : NumTy) : Bool :=
  match convClass s d with
  | .same | .f32f64 => true
  | _ => false

/-- Whether `cvt`'s Domain holds for every operand of its source type: where it
is always, where the destination's range holds the source's, and where every
integer of the source is one the float format represents exactly, as the row's
bound 2^p on its magnitude says [OP-17]. Such a conversion is a value of a
relation [REL-2]. -/
def cvtEvery (s d : NumTy) : Bool :=
  cvtAlways s d ||
    match s, d with
    | .int st, .int dt => decide (dt.lo ≤ st.lo) && decide (st.hi ≤ dt.hi)
    | .int st, .float f =>
      let most : Int := match f with
        | .f32 => 2 ^ 24
        | .f64 => 2 ^ 53
      decide (-most ≤ st.lo) && decide (st.hi ≤ most)
    | _, _ => false

/-- A conversion's operand, at its written pair. -/
def decodeConv (targs : List Ty) (vs : List Owned) : Option (NumTy × NumTy × Owned) :=
  match numPair? targs, vs with
  | some (s, d), [a] => if isValueOf s a then some (s, d, a) else none
  | _, _ => none

/-- Whether a float encoding's value is exactly representable in a format. -/
def floatRepresentable (src dst : FloatFmt) (b : Nat) : Bool :=
  match decode src b with
  | .fin s m e => (exactBits? dst s m e).isSome
  | _ => false

/-- The Domain of `cvt` at a pair, by its class. -/
def cvtDomain (s d : NumTy) (a : Owned) : Bool :=
  match convClass s d, s, d, a with
  | .same, _, _, _ => true
  | .intInt, _, .int dt, .int _ _ x => dt.mem x
  | .intFloat, _, .float f, .int _ _ x => (exactBits? f (decide (x < 0)) x.natAbs 0).isSome
  | .floatInt, .float f, .int dt, .float _ b =>
    match integralOf? f b with
    | some z => dt.mem z
    | none => false
  | .f32f64, _, _, _ => true
  | .f64f32, _, _, .float _ b => isNonFinite .f64 b || floatRepresentable .f64 .f32 b
  | _, _, _, _ => false

/-- The value of `cvt` at a pair, by its class. -/
def cvtValue (s d : NumTy) (a : Owned) : Owned :=
  match convClass s d, s, d, a with
  | .same, _, _, _ => a
  | .intInt, _, .int dt, .int _ _ x => dt.val x
  | .intFloat, _, .float f, .int _ _ x => f.val (intToFloatBits f x)
  | .floatInt, .float f, .int dt, .float _ b => dt.val ((integralOf? f b).getD 0)
  | .f32f64, .float f, .float g, .float _ b => g.val (floatToFloatBits f g b)
  | .f64f32, .float f, .float g, .float _ b => g.val (floatToFloatBits f g b)
  | _, _, _, _ => a

/-- The written pair's class selects the row: at a type parameter, some pair
it stands for has the class. The row so selected gives the Result type, which
every row of `cvt` gives alike; a conversion whose endpoints include a type
parameter takes its Domain from every pair (`Op.totalAt`, `judgeOp17`), not
from this row. -/
def selectsClass (k : ConvClass) (ctx : List Bound) (_o : Op) : List Ty → Bool
  | [ts, td] => (convPairs ctx ts td).any fun (s, d) => convClass s d == k
  | _ => false

/-- A conversion row's Operand types and Result type: (Src) written
<Src, Dst>, the Result type Dst. -/
def admitsConv (sel : List Bound → Op → List Ty → Bool) (_inv : Inventory) (ctx : List Bound) (o : Op) :
    List Ty → List Ty → Option Ty
  | [ts, td], [t] => if sel ctx o [ts, td] && t == ts then some td else none
  | _, _ => none

/-- The common shape of the rows of `cvt`. -/
def cvtRow (k : ConvClass) (facts : FactCtx → List ResultFact) (route : FactCtx → DomRoute) : ScalarRow where
  ops := [.cvt]
  admits := admitsConv (selectsClass k)
  selects := selectsClass k
  In := NumTy × NumTy × Owned
  decode _ targs vs :=
    match decodeConv targs vs with
    | some d => if convClass d.1 d.2.1 == k then some d else none
    | none => none
  domain _ d := cvtDomain d.1 d.2.1 d.2.2
  always _ _ := k == .same || k == .f32f64
  route _ c := route c
  value := fun _ d => cvtValue d.1 d.2.1 d.2.2
  facts _ c := facts c
  pred _ := some .cvtDefined
  identity := noIdentity

/-- r == a, for an integer Dst. -/
def factEqOperand : List ResultFact := [.plain (rEq tR (tOpd 0))]

-- spec TABLE.operation 13df4b490dfa447c
/-- `cvt` of one numeric type twice: a. -/
def rowCvtSame : ScalarRow :=
  cvtRow .same
    (fun c =>
      match numPair? c.targs with
      | some (_, .int _) => factEqOperand
      | _ => [])
    (fun _ => .always)

-- spec TABLE.operation 04e319ae7e32a128
/-- `cvt` between two distinct integer types: defined when
min(Dst) <= a <= max(Dst), giving a's integer in Dst. -/
def rowCvtIntInt : ScalarRow :=
  cvtRow .intInt (fun _ => factEqOperand) fun c =>
    match numPair? c.targs with
    | some (_, .int d) => .rel (rangeRel d (tOpd 0))
    | _ => .atomOnly

/-- The precision p of a format, 24 for `f32` and 53 for `f64`. -/
def precOf (f : FloatFmt) : Int := (f.prec : Int)

-- spec TABLE.operation e8294d955b6a03d4
/-- `cvt` from an integer type to a float type: defined when a is exactly
representable in Dst, derived when -2^p <= a <= 2^p; a's value, integer zero
giving positive zero. -/
def rowCvtIntFloat : ScalarRow :=
  cvtRow .intFloat (fun _ => []) fun c =>
    match numPair? c.targs with
    | some (_, .float f) =>
      .rel (rAnd (rLe (tK (-(2 ^ f.prec : Int))) (tOpd 0)) (rLe (tOpd 0) (tK (2 ^ f.prec : Int))))
    | _ => .atomOnly

-- spec TABLE.operation 89a391a27021fbaa
/-- `cvt` from a float type to an integer type: defined when a is finite and
integral and min(Dst) <= a <= max(Dst); a's integer, either zero giving zero. -/
def rowCvtFloatInt : ScalarRow := cvtRow .floatInt (fun _ => []) fun _ => .atomOnly

-- spec TABLE.operation b33850fe381a5c9c
/-- `cvt` from `f32` to `f64`: a's value with its zero sign; an infinity with
its sign; NaN for NaN. -/
def rowCvtF32F64 : ScalarRow := cvtRow .f32f64 (fun _ => []) fun _ => .always

-- spec TABLE.operation 17e8202d4e94f8b1
/-- `cvt` from `f64` to `f32`: defined when a is an infinity or a NaN, or its
value is exactly representable in `f32`. -/
def rowCvtF64F32 : ScalarRow := cvtRow .f64f32 (fun _ => []) fun _ => .atomOnly

/-- Every pair of numeric types, written <Src, Dst>. -/
def admitsAnyConv (pairOk : NumTy → NumTy → Bool) (res : Ty → Ty) (_inv : Inventory) (ctx : List Bound)
    (_o : Op) : List Ty → List Ty → Option Ty
  | [ts, td], [t] =>
    let ps := convPairs ctx ts td
    if !ps.isEmpty && ps.all (fun (s, d) => pairOk s d) && t == ts then some (res td) else none
  | _, _ => none

/-- `NarrowError`. -/
def Ty.narrowError : Ty := Ty.prelude "NarrowError"

-- spec TABLE.operation 5a3c56a4c5853d1c
/-- `cvt.checked`: Ok(value: z) when `cvt`'s Domain holds at a, z being
`cvt`'s value there; otherwise Err(error: NarrowError()). -/
def rowCvtChecked : ScalarRow where
  ops := [.cvtChecked]
  admits := admitsAnyConv (fun _ _ => true) (fun d => Ty.result d Ty.narrowError)
  selects _ _ targs := targs.length == 2
  In := NumTy × NumTy × Owned
  decode _ targs vs := decodeConv targs vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d =>
    if cvtDomain d.1 d.2.1 d.2.2 then okValue (cvtValue d.1 d.2.1 d.2.2) else errValue (tagValue 0)
  facts _ c :=
    match numPair? c.targs with
    | some (.int _, .int _) => [.onOk (.plain (rEq tR (tOpd 0)))]
    | _ => []
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation a7ee93f430cfb5f7
/-- `cvt.defined`: True() exactly when `cvt`'s Domain holds at a. -/
def rowCvtDefined : ScalarRow where
  ops := [.cvtDefined]
  admits := admitsAnyConv (fun _ _ => true) (fun _ => Ty.bool)
  selects _ _ targs := targs.length == 2
  In := NumTy × NumTy × Owned
  decode _ targs vs := decodeConv targs vs
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d => Owned.bool (cvtDomain d.1 d.2.1 d.2.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

-- spec TABLE.operation 807d57554a1a3201
/-- `cvt.wrap`: wrap_Dst(a), between every pair of integer types, the
identities included. -/
def rowCvtWrap : ScalarRow where
  ops := [.cvtWrap]
  admits := admitsAnyConv (fun s d => s.isInt && d.isInt) id
  selects _ _ targs := targs.length == 2
  In := IntTy × IntTy × Int
  decode _ targs vs :=
    match intPair? targs, vs with
    | some (s, d), [a] => (intValueOf s a).map fun x => (s, d, x)
    | _, _ => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d => d.2.1.val (wrap d.2.1 d.2.2)
  facts := noFacts
  pred := noPred
  identity := noIdentity

/-- The rounding of a to Dst, a float format: an integer's, or a float's of
the other format. -/
def roundToFloat (s : NumTy) (f : FloatFmt) (a : Owned) : Owned :=
  match s, a with
  | .int _, .int _ _ x => f.val (intToFloatBits f x)
  | .float g, .float _ b => f.val (floatToFloatBits g f b)
  | _, _ => a

/-- `cvt.nearest`'s value: `cvt`'s value at a where `cvt`'s Domain holds, and
otherwise the rounding of a to Dst. -/
def nearestValue (s d : NumTy) (a : Owned) : Owned :=
  if cvtDomain s d a then cvtValue s d a
  else
    match d with
    | .float f => roundToFloat s f a
    | .int _ => a

-- spec TABLE.operation 25d9e11adfaaf4c8
/-- `cvt.nearest`: from a numeric type to a float type, the float identities
included; `cvt`'s value where `cvt`'s Domain holds, and otherwise the
rounding of a to Dst. -/
def rowCvtNearest : ScalarRow where
  ops := [.cvtNearest]
  admits := admitsAnyConv (fun _ d => !d.isInt) id
  selects _ _ targs := targs.length == 2
  In := NumTy × NumTy × Owned
  decode _ targs vs :=
    match decodeConv targs vs with
    | some d => if d.2.1.isInt then none else some d
    | none => none
  domain _ _ := true
  always _ _ := true
  route _ _ := .always
  value := fun _ d => nearestValue d.1 d.2.1 d.2.2
  facts := noFacts
  pred := noPred
  identity := noIdentity

end Kernel
