import Whitefoot.Lexer
import Whitefoot.Numeric

/-!
# Literals: their shapes and their values (FORM-5, FORM-7)

A numeric or character token is a literal when its bytes take one of the
shapes of [FORM-5]; the fixed atom `unit` is a literal too. Its value is
judged by [FORM-7]: an integer lies in its type's range and has no leading
zero, a text item denotes a Unicode scalar value in that value's one
spelling, a character fits its suffix, and a float is finite and spelled as
the one candidate FORM-5 selects. The float is computed exactly, over the
integers, so the selection is host-independent.
-/

namespace Kernel

-- spec FORM-5 ef8ae34e7a831b44
/-- The integer suffixes with their width and signedness [FORM-5]. -/
def intSuffixes : List (String × Nat × Bool) :=
  [("i8", 8, true), ("i16", 16, true), ("i32", 32, true), ("i64", 64, true),
   ("u8", 8, false), ("u16", 16, false), ("u32", 32, false), ("u64", 64, false)]

-- spec FORM-5 f00d42109ccaa2dd
/-- A text item [FORM-5]: one raw byte, a named escape `\` followed by `\`,
`n`, `t`, `r` or the delimiting quote, or `\u{H}` with its hexadecimal
digits. -/
inductive TextItem where
  | raw (b : Nat)
  | named (follower : Nat)
  | hex (digits : List Char)
  deriving DecidableEq, Repr

/-- The hexadecimal digits `[0-9a-f]` of a `\u{H}` escape. -/
def isHexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

-- spec FORM-5 f00d42109ccaa2dd
/-- The text items of a quoted interior delimited by `q`, or `none` when a
byte is no part of an item: a raw byte in U+0020..U+007E other than `\` and
`q`, or one escape. `fuel` bounds the items by the interior's length. -/
def textItems (q : Nat) : Nat → List Char → Option (List TextItem)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, '\\' :: 'u' :: '{' :: rest =>
    let ds := rest.takeWhile isHexDigit
    match rest.drop ds.length with
    | '}' :: more =>
      if ds.isEmpty then none else (textItems q fuel more).map (TextItem.hex ds :: ·)
    | _ => none
  | fuel + 1, '\\' :: f :: rest =>
    if f == '\\' || f == 'n' || f == 't' || f == 'r' || f.toNat == q then
      (textItems q fuel rest).map (TextItem.named f.toNat :: ·)
    else none
  | fuel + 1, c :: rest =>
    if 0x20 ≤ c.toNat && c.toNat ≤ 0x7E && c != '\\' && c.toNat != q then
      (textItems q fuel rest).map (TextItem.raw c.toNat :: ·)
    else none

/-- The value of a hexadecimal digit string. -/
def hexValue (ds : List Char) : Nat :=
  ds.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)) 0

-- spec FORM-5 f00d42109ccaa2dd
/-- The scalar value a text item denotes [FORM-5]. -/
def TextItem.value : TextItem → Nat
  | .raw b => b
  | .named f => if f == 0x6E then 0x0A else if f == 0x74 then 0x09 else if f == 0x72 then 0x0D else f
  | .hex ds => hexValue ds

-- spec FORM-7 b11b712228c7ea10
/-- The one spelling of a value inside a quote `q` [FORM-7]: the raw byte for
U+0020..U+007E other than `\` and the quote; `\\`, the quote escape, `\n`,
`\t` and `\r` for their values; and `\u{H}` with no leading zeros for every
other value. -/
def canonicalItem (q v : Nat) : TextItem :=
  if v == 0x5C then .named 0x5C
  else if v == q then .named q
  else if v == 0x0A then .named 0x6E
  else if v == 0x09 then .named 0x74
  else if v == 0x0D then .named 0x72
  else if 0x20 ≤ v && v ≤ 0x7E then .raw v
  else .hex (Nat.toDigits 16 v)

-- spec FORM-7 b11b712228c7ea10
/-- Whether a value is a Unicode scalar value: at most 0x10FFFF and outside
the surrogates [FORM-7]. -/
def isScalar (v : Nat) : Bool := v ≤ 0x10FFFF && !(0xD800 ≤ v && v ≤ 0xDFFF)

-- spec FORM-7 b11b712228c7ea10
/-- Whether a text item is legal: it denotes a scalar value, in that value's
one spelling [FORM-7]. -/
def TextItem.legal (q : Nat) (i : TextItem) : Bool :=
  isScalar i.value && i == canonicalItem q i.value

-- spec FORM-5 c7ac4918dc90d0e6
/-- `f32`, IEEE 754 binary32, and `f64`, IEEE 754 binary64 [FORM-5]. -/
def floatFormat? : String → Option FloatFmt
  | "f32" => some .f32
  | "f64" => some .f64
  | _ => none

-- spec FORM-5 92734ae248c77ffc
-- spec FORM-5 a29bfae51f8ea5b7
-- spec FORM-5 29930012a4d0a6f2
-- spec FORM-5 2e0377e7a19cc838
-- spec FORM-5 2312036cb07cbfdf
-- spec FORM-5 61d73ca97490d759
-- spec FORM-5 8c37549b12547f5f
-- spec FORM-5 953d76235c5d08e6
-- spec FORM-5 ef8ae34e7a831b44
-- spec FORM-5 c7ac4918dc90d0e6
-- spec FORM-5 764c33ff3a0d9464
-- spec FORM-5 7406cff9f5469588
-- spec FORM-5 8972fc0763c90633
/-- The shape of a literal [FORM-5]: an integer with its sign, decimal digits
and suffix; a finite float with its sign, integer and fraction digits,
optional signed exponent digits and suffix; a character with its one text
item and suffix; the generic identities `0_T` and `1_T`, whose T is a
parameter's name (that it is bounded by a numeric bound is [FN-2]'s); and
the unit literal, the fixed atom alone. -/
inductive LiteralShape where
  | int (neg : Bool) (digits : List Char) (suffix : String)
  | float (neg : Bool) (whole frac : List Char) (exp : Option (Bool × List Char)) (suffix : String)
  | char (item : TextItem) (suffix : String)
  | generic (one : Bool) (param : String)
  | unit
  deriving Repr

/-- `0` or a nonzero digit followed by digits: the no-leading-zero form of a
float's integer component and exponent [FORM-5]. -/
def noLeadingZero : List Char → Bool
  | ['0'] => true
  | c :: rest => c.isDigit && c != '0' && rest.all Char.isDigit
  | [] => false

/-- Split at the last `_`: the body and the suffix. -/
def splitSuffix (cs : List Char) : Option (List Char × String) :=
  let rev := cs.reverse
  let suf := rev.takeWhile (· != '_')
  if suf.length == cs.length then none
  else some ((rev.drop (suf.length + 1)).reverse, charsText suf.reverse)

-- spec FORM-5 a29bfae51f8ea5b7
-- spec FORM-5 29930012a4d0a6f2
-- spec FORM-5 61d73ca97490d759
-- spec FORM-5 1926fc82f16eb4d0
/-- The literal shape of a numeric-form token's text, or `none` [FORM-5]. An
integer's shape admits a leading `-` whatever its suffix; whether the sign and
value are legal for the type is `LiteralShape.legal`'s [FORM-7]. No shape
spells a NaN or an infinity, which are nullary operations of the operation
table. -/
def numericShape (text : String) : Option LiteralShape :=
  match splitSuffix text.toList with
  | none => none
  | some (body, suffix) =>
    let (neg, digits) := match body with
      | '-' :: rest => (true, rest)
      | _ => (false, body)
    match intSuffixes.find? (·.1 == suffix) with
    | some _ =>
      if !digits.isEmpty && digits.all Char.isDigit then
        some (.int neg digits suffix)
      else none
    | none =>
      if (floatFormat? suffix).isSome then
        let whole := digits.takeWhile (· != '.')
        match digits.drop whole.length with
        | '.' :: afterDot =>
          let frac := afterDot.takeWhile Char.isDigit
          let rest := afterDot.drop frac.length
          let exp : Option (Option (Bool × List Char)) := match rest with
            | [] => some none
            | 'e' :: '-' :: ds => if noLeadingZero ds then some (some (true, ds)) else none
            | 'e' :: ds => if noLeadingZero ds then some (some (false, ds)) else none
            | _ => none
          match exp with
          | some e => if noLeadingZero whole && !frac.isEmpty then some (.float neg whole frac e suffix) else none
          | none => none
        | _ => none
      else
        match body, suffix.toList with
        | ['0'], c :: cs => if c.isUpper && cs.all (fun x => x.isAlpha || x.isDigit) then some (.generic false suffix) else none
        | ['1'], c :: cs => if c.isUpper && cs.all (fun x => x.isAlpha || x.isDigit) then some (.generic true suffix) else none
        | _, _ => none

-- spec FORM-5 2e0377e7a19cc838
-- spec FORM-5 764c33ff3a0d9464
/-- The literal shape of a character-form token's text: exactly one text item
between the quotes, and the suffix `u8` or `u32` [FORM-5]. -/
def charShape (text : String) : Option LiteralShape :=
  match text.toList with
  | '\'' :: rest =>
    let interior := rest.reverse.dropWhile (· != '\'') |>.drop 1 |>.reverse
    let after := rest.drop (interior.length + 1)
    match after, textItems 0x27 (interior.length + 1) interior with
    | '_' :: suf, some [item] =>
      let suffix := charsText suf
      if suffix == "u8" || suffix == "u32" then some (.char item suffix) else none
    | _, _ => none
  | _ => none

-- spec FORM-5 23b4157ec39b2e5a
/-- The text items of a STRING-form token's text, or `none` when its interior
is not a sequence of text items [FORM-5]. -/
def stringItems (text : String) : Option (List TextItem) :=
  let cs := text.toList
  let interior := (cs.drop 1).take (cs.length - 2)
  textItems 0x22 (interior.length + 1) interior

/-- `10 ^ n` and `2 ^ n` as numbers. -/
def pow10 (n : Nat) : Nat := 10 ^ n
def pow2 (n : Nat) : Nat := 2 ^ n

/-- A positive rational `num / den`. -/
structure Ratio where
  num : Nat
  den : Nat
  deriving Repr

/-- `a * 2 ^ e`, for an integer `e`. -/
def Ratio.ofBinary (a : Nat) (e : Int) : Ratio :=
  if 0 ≤ e then ⟨a * pow2 e.toNat, 1⟩ else ⟨a, pow2 (-e).toNat⟩

/-- `a * 10 ^ e`, for an integer `e`. -/
def Ratio.ofDecimal (a : Nat) (e : Int) : Ratio :=
  if 0 ≤ e then ⟨a * pow10 e.toNat, 1⟩ else ⟨a, pow10 (-e).toNat⟩

/-- Whether `x ≤ y`. -/
def Ratio.le (x y : Ratio) : Bool := x.num * y.den ≤ y.num * x.den

/-- Whether `x < y`. -/
def Ratio.lt (x y : Ratio) : Bool := x.num * y.den < y.num * x.den

/-- The greatest `g` with `b ^ g ≤ x`, for `x > 0`, where `pw g` is `b ^ g`
as a ratio; `guess` is within a few steps of it. -/
def floorLog (pw : Int → Ratio) (x : Ratio) (guess : Int) : Int :=
  let down := fun (g : Int) => if Ratio.le (pw g) x then g else g - 1
  let up := fun (g : Int) => if Ratio.le (pw (g + 1)) x then g + 1 else g
  up (up (up (down (down (down guess)))))

/-- A finite value of a binary format: zero, or `m * 2 ^ q` with `m` below
`2 ^ p`, p the format's precision, and `q` at least the format's least exponent of the last
bit. -/
structure FloatBits where
  neg : Bool
  m : Nat
  q : Int
  deriving Repr, DecidableEq

/-- The exponent of the last significand bit of the least normal and of every
subnormal value. -/
def FloatFmt.qmin (f : FloatFmt) : Int := f.emin - (f.prec - 1 : Nat)

/-- The low end of the rounding interval of a nonzero finite value of a
format: halfway to the next value below, which is a quarter of the value's
spacing below it at the least significand of a binade above the subnormals,
where the values below are spaced half as far, and half of it elsewhere. -/
def FloatBits.lower (b : FloatBits) (f : FloatFmt) : Ratio :=
  if b.m == pow2 (f.prec - 1) && b.q > f.qmin then Ratio.ofBinary (4 * b.m - 1) (b.q - 2)
  else Ratio.ofBinary (2 * b.m - 1) (b.q - 1)

/-- The high end of the rounding interval of a nonzero finite value: halfway
to the next value above, or to the infinity past the largest. -/
def FloatBits.upper (b : FloatBits) : Ratio := Ratio.ofBinary (2 * b.m + 1) (b.q - 1)

/-- Whether the rounding interval holds its ends: a tie rounds to the even
significand. -/
def FloatBits.closed (b : FloatBits) : Bool := b.m % 2 == 0

/-- Whether a positive rational lies in the rounding interval of a nonzero
finite value of a format, its ends included where it is closed. -/
def FloatBits.holds (b : FloatBits) (f : FloatFmt) (x : Ratio) : Bool :=
  if b.closed then Ratio.le (b.lower f) x && Ratio.le x b.upper
  else Ratio.lt (b.lower f) x && Ratio.lt x b.upper

/-- Whether bits are a nonzero finite value of a format: a significand below
`2 ^ p` and an exponent of the last bit between the least and the largest,
the significand at least `2 ^ (p - 1)` unless the value is subnormal. -/
def FloatBits.valid (b : FloatBits) (f : FloatFmt) : Bool :=
  0 < b.m && b.m < pow2 f.prec && f.qmin ≤ b.q && b.q ≤ f.emax - (f.prec - 1 : Nat) &&
    (pow2 (f.prec - 1) ≤ b.m || b.q == f.qmin)

-- spec FORM-5 29930012a4d0a6f2
-- spec FORM-7 24f0613ad10aaab1
/-- The value of a format that a positive rational rounds to under IEEE 754
round-to-nearest, ties-to-even, or `none` when it rounds to an infinity. This
is the model's one rounding: a float literal's value [FORM-5] and every float
row's result (`roundBits`, part L5) take it. -/
def roundBinary (f : FloatFmt) (neg : Bool) (x : Ratio) : Option FloatBits :=
  let g0 : Int := (Nat.log2 x.num : Int) - (Nat.log2 x.den : Int)
  let lg := floorLog (fun g => Ratio.ofBinary 1 g) x g0
  let q0 := max (lg - (f.prec - 1 : Nat)) f.qmin
  let s := Ratio.ofBinary 1 (-q0)
  let sn := x.num * s.num
  let sd := x.den * s.den
  let d := sn / sd
  let r := sn % sd
  let m0 := if 2 * r > sd then d + 1 else if 2 * r < sd then d else d + d % 2
  let (m, q) := if m0 == pow2 f.prec then (pow2 (f.prec - 1), q0 + 1) else (m0, q0)
  if m == 0 then some ⟨neg, 0, 0⟩
  else if q > f.emax - (f.prec - 1 : Nat) then none
  else some ⟨neg, m, q⟩

/-- The float a float literal's shape denotes [FORM-5]: its suffix, its sign,
and its bits, none for a zero; no float where its suffix names no format or
its value rounds to an infinity. -/
def floatDenotes : LiteralShape → Option (String × Bool × Option FloatBits)
  | .float neg whole frac exp suffix =>
    match floatFormat? suffix with
    | none => none
    | some f =>
      let c := (whole ++ frac).foldl (fun n ch => n * 10 + (ch.toNat - '0'.toNat)) 0
      let e : Int := match exp with
        | none => 0
        | some (eneg, ds) =>
          let n : Int := ds.foldl (fun n ch => n * 10 + (ch.toNat - '0'.toNat)) 0
          if eneg then -n else n
      if c == 0 then some (suffix, neg, none)
      else (roundBinary f neg (Ratio.ofDecimal c (e - frac.length))).map fun b => (suffix, neg, some b)
  | _ => none

/-- The decimal digits of a number. -/
def decimalDigits (n : Nat) : List Char := Nat.toDigits 10 n

/-- `n` zeros. -/
def zeros (n : Nat) : List Char := List.replicate n '0'

/-- The plain spelling `I.F` of `N * 10 ^ t`, `ds` being N's digits: the
integer component without leading zeros and at least one fraction digit. -/
def plainSpelling (ds : List Char) (t : Int) : List Char :=
  let k := ds.length
  if 0 ≤ t then ds ++ zeros t.toNat ++ ['.', '0']
  else
    let f := (-t).toNat
    if k > f then ds.take (k - f) ++ '.' :: ds.drop (k - f)
    else ['0', '.'] ++ zeros (f - k) ++ ds

/-- The scientific spelling `D.Fe X` of `N * 10 ^ t`, one nonzero digit before
the point. -/
def sciSpelling (ds : List Char) (t : Int) : List Char :=
  let x : Int := t + ds.length - 1
  let frac := if ds.length == 1 then ['0'] else ds.drop 1
  let expo := if x < 0 then '-' :: decimalDigits (-x).toNat else decimalDigits x.toNat
  ds.take 1 ++ '.' :: frac ++ 'e' :: expo

/-- Whether `a` comes before `b` in the order that selects a canonical
spelling: fewer bytes, then the lexicographically least bytes. -/
def spellingBefore (a b : List Char) : Bool :=
  a.length < b.length || (a.length == b.length && decide (a.map Char.toNat < b.map Char.toNat))

/-- The decimals with `k` significant digits, `N * 10 ^ t` with N not a
multiple of 10, that lie in the interval from `lo` to `hi`, which is closed
when `closed`; `d` is the interval's decimal magnitude. -/
def decimalsIn (lo hi : Ratio) (closed : Bool) (d : Int) (k : Nat) : List (List Char × Int) :=
  ([d - k, d - k + 1, d - k + 2] : List Int).foldl (fun acc t =>
    let p := Ratio.ofDecimal 1 t
    -- lo / p and hi / p as ratios
    let ln := lo.num * p.den
    let ld := lo.den * p.num
    let hn := hi.num * p.den
    let hd := hi.den * p.num
    let nlo := if ln % ld == 0 then (if closed then ln / ld else ln / ld + 1) else ln / ld + 1
    let nhi := if hn % hd == 0 then (if closed then hn / hd else hn / hd - 1) else hn / hd
    let first := max nlo (pow10 (k - 1))
    let last := min nhi (pow10 k - 1)
    let found := (List.range (last + 1 - first)).filterMap fun i =>
      let n := first + i
      if n % 10 != 0 then some (decimalDigits n, t) else none
    acc ++ found) []

-- spec FORM-5 29930012a4d0a6f2
/-- The canonical spelling of a finite value of a format, before its suffix
[FORM-5]: among the matching decimals that round to it and whose integer
component is one nonzero digit when they have an exponent, the one with the
fewest bytes, then the lexicographically least. Zero is `0.0` or `-0.0`. A
spelling of a value with more significant digits than the fewest any
candidate has is never shorter, except where the interval meets a power of
ten, so the candidates with the fewest digits and one more are compared. -/
def canonicalFloat (f : FloatFmt) (b : FloatBits) : List Char :=
  let sign := if b.neg then ['-'] else []
  if b.m == 0 then sign ++ ['0', '.', '0']
  else
    let lo := b.lower f
    let hi := b.upper
    let closed := b.closed
    let v := Ratio.ofBinary b.m b.q
    let g0 : Int := ((decimalDigits v.num).length : Int) - ((decimalDigits v.den).length : Int)
    let d := floorLog (fun g => Ratio.ofDecimal 1 g) v g0
    let k0 := (List.range 40).find? (fun k => !(decimalsIn lo hi closed d (k + 1)).isEmpty) |>.getD 0
    let cands := decimalsIn lo hi closed d (k0 + 1) ++ decimalsIn lo hi closed d (k0 + 2)
    let spellings := cands.foldl (fun acc (ds, t) => acc ++ [plainSpelling ds t, sciSpelling ds t]) []
    let best := spellings.foldl (fun (acc : Option (List Char)) s =>
      match acc with
      | none => some s
      | some a => if spellingBefore s a then some s else some a) none
    sign ++ best.getD []

-- spec FORM-7 c9cc57a8ff5c4756
-- spec FORM-7 35a67a618bbbf55f
-- spec FORM-7 24f0613ad10aaab1
-- spec FORM-7 4064f8d657b2393f
-- spec FORM-7 b33807f9f616c9e8
-- spec FORM-5 ef8ae34e7a831b44
-- spec FORM-5 764c33ff3a0d9464
/-- Whether a literal denotes a value of its stated type in that value's one
spelling [FORM-7]: an integer in the closed range of its type with no leading
zero and no `-0`; a float that is finite and spelled canonically; a character
whose one item is legal and whose value fits its suffix, at most 0x7F for
`u8`. The generic identities and the unit literal have no value judgment
here; judged at check time, no literal denotes a wrapped, truncated,
saturated or undefined value. -/
def LiteralShape.legal : LiteralShape → Bool
  | .int neg digits suffix =>
    match intSuffixes.find? (·.1 == suffix) with
    | some (_, bits, signed) =>
      let n := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
      let noZero := digits == ['0'] || digits.head? != some '0'
      let value : Int := if neg then -(n : Int) else n
      let lo : Int := if signed then -((pow2 (bits - 1) : Nat) : Int) else 0
      let hi : Int := if signed then ((pow2 (bits - 1) - 1 : Nat) : Int) else ((pow2 bits - 1 : Nat) : Int)
      noZero && !(neg && n == 0) && lo ≤ value && value ≤ hi
    | none => false
  | .float neg whole frac exp suffix =>
    let spelled := (if neg then ['-'] else []) ++ whole ++ '.' :: frac ++
      (match exp with
       | none => []
       | some (eneg, ds) => 'e' :: (if eneg then '-' :: ds else ds))
    match floatFormat? suffix, floatDenotes (.float neg whole frac exp suffix) with
    | some _, some (_, _, none) => spelled == (if neg then ['-', '0', '.', '0'] else ['0', '.', '0'])
    | some f, some (_, _, some b) => spelled == canonicalFloat f b
    | _, _ => false
  | .char item suffix =>
    item.legal 0x27 && (suffix != "u8" || item.value ≤ 0x7F)
  | .generic _ _ => true
  | .unit => true

end Kernel
