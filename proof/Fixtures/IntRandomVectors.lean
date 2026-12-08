import Whitefoot

/-!
# The integer rows against `BitVec` on generated values (part L5)

`IntVectors.lean` compares the integer rows with `BitVec` on fifteen chosen
values per type and shift amounts below K. This file compares every integer
row, the division, remainder, saturating, checked, domain query, comparison,
minimum and maximum rows included, at all eight types on values drawn by a
fixed generator, with shift and rotation amounts up to 2^32 - 1, so beyond K
as the wrap and rotation rows' `b mod K` reads them.

| Rows | Reference |
| --- | --- |
| `/`, `%` and their `defined` and `checked` rows | `BitVec.sdiv` and `BitVec.srem` (truncating, the remainder with the dividend's sign) for signed T, `BitVec.udiv` and `BitVec.umod` for unsigned T; the Domain b != 0 and, signed, not (m, -1) |
| `+`, `-`, `*`, their `wrap`, `defined`, `checked` and `sat` rows | the mathematical result, in [m, M] or not, its `BitVec` wrap, and its clamp to [m, M] as the table's cell states it |
| `ineg`, `iabs` and their `wrap`, `defined` and `checked` rows | `BitVec` negation, a != m |
| `<`, `<=`, `>`, `>=`, `==`, `!=`, `imin`, `imax` | `BitVec.slt`, `BitVec.sle`, `BitVec.ult`, `BitVec.ule` |
| `ishl`, `ishr`, `ishl.wrap`, `ishr.wrap`, their `defined` rows, `irotl`, `irotr` | `BitVec`'s `<<<`, `>>>`, `sshiftRight`, `rotateLeft`, `rotateRight` |
| `imulhi` | the high K bits of `BitVec`'s 2K-bit product |
| `cvt`, `cvt.defined`, `cvt.checked`, `cvt.wrap` between integer types | `BitVec.ofInt` at Dst, the Domain being that it keeps the value |
| `reinterpret` between integers and floats | the K bits of `BitVec.ofInt` |
-/

namespace IntRandomVectors

open Kernel

/-- Fails the build with the first failures when there are any. -/
def expect (what : String) (fails : List String) : IO Unit :=
  unless fails.isEmpty do
    throw <| IO.userError s!"{what}: {fails.length} failures, the first {fails.take 6}"

/-- SplitMix64's output function. -/
def mix (z : Nat) : Nat :=
  let z := (z + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := ((z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9) % 2 ^ 64
  let z := ((z ^^^ (z >>> 27)) * 0x94D049BB133111EB) % 2 ^ 64
  z ^^^ (z >>> 31)

def rnd (salt i k : Nat) : Nat := mix (salt * 2 ^ 40 + i * 64 + k)

/-- A value of T: its ends and their neighbours, -1, 0 and 1, powers of two
and their neighbours, both signs of them, or any. -/
def genInt (t : IntTy) (salt i k : Nat) : Int :=
  let r := rnd salt i k
  let p := r / 16 % t.bits
  let z : Int :=
    match r % 16 with
    | 0 => t.lo
    | 1 => t.lo + 1
    | 2 => t.hi
    | 3 => t.hi - 1
    | 4 => -1
    | 5 => 0
    | 6 => 1
    | 7 => ((2 ^ p : Nat) : Int) + ((r / 4096 % 3 : Nat) : Int) - 1
    | 8 => -((2 ^ p : Nat) : Int) + ((r / 4096 % 3 : Nat) : Int) - 1
    | 9 => ((r / 4096 % 64 : Nat) : Int) - 32
    | _ => (rnd salt i (k + 32) : Int)
  wrap t z

/-- A shift or rotation amount: below K, at K and beyond, or any u32. -/
def genAmount (t : IntTy) (salt i : Nat) : Nat :=
  let r := rnd salt i 50
  match r % 4 with
  | 0 => r / 4 % t.bits
  | 1 => t.bits + r / 4 % 3 - 1
  | 2 => r / 4 % (4 * t.bits)
  | _ => r / 4 % 2 ^ 32

def ofBv (t : IntTy) (x : BitVec t.bits) : Int := if t.signed then x.toInt else x.toNat
def bv (t : IntTy) (z : Int) : BitVec t.bits := BitVec.ofInt t.bits z
def u32 (n : Nat) : Owned := .int 32 false n

def cases : Nat := 300

def val2 (o : Op) (t : IntTy) (a b : Int) : Option Owned := o.apply .canonical [] [t.val a, t.val b]
def val1 (o : Op) (t : IntTy) (a : Int) : Option Owned := o.apply .canonical [] [t.val a]

/-- What a checked row gives: `Ok` with the value, or an `Err`. -/
def checkedIs (got : Option Owned) (want : Option Owned) : Bool :=
  match want with
  | some z => got == some (okValue z)
  | none => got.map isErrValue == some true

/-! ## Division and remainder -/

def divFails : List String :=
  IntTy.all.flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 1 i 0
      let b := if rnd 1 i 60 % 8 == 0 then 0 else if rnd 1 i 60 % 8 == 1 then -1 else genInt t 1 i 1
      let x := bv t a
      let y := bv t b
      let dom := b != 0 && !(t.signed && a == t.lo && b == -1)
      let q := ofBv t (if t.signed then x.sdiv y else x.udiv y)
      let r := ofBv t (if t.signed then x.srem y else x.umod y)
      let ok :=
        val2 .div t a b == (if dom then some (t.val q) else none) &&
        val2 .rem t a b == (if dom then some (t.val r) else none) &&
        val2 .divDefined t a b == some (Owned.bool dom) &&
        val2 .remDefined t a b == some (Owned.bool dom) &&
        checkedIs (val2 .divChecked t a b) (if dom then some (t.val q) else none) &&
        checkedIs (val2 .remChecked t a b) (if dom then some (t.val r) else none)
      if ok then none else some s!"/ and % {repr t} {a} {b}"

#eval expect "/, % and their defined and checked rows on generated values" divFails

/-! ## Exact, wrapping, checked, domain-query and saturating arithmetic -/

def clamp (t : IntTy) (z : Int) : Int := if z < t.lo then t.lo else if t.hi < z then t.hi else z

def arithFails : List String :=
  IntTy.all.flatMap fun t =>
    (List.range cases).flatMap fun i =>
      let a := genInt t 2 i 0
      let b := genInt t 2 i 1
      [(Op.add, Op.addWrap, Op.addDefined, Op.addChecked, Op.addSat, a + b, bv t a + bv t b),
       (.sub, .subWrap, .subDefined, .subChecked, .subSat, a - b, bv t a - bv t b),
       (.mul, .mulWrap, .mulDefined, .mulChecked, .mulSat, a * b, bv t a * bv t b)].filterMap
        fun (exact, wrapOp, defined, checked, sat, z, w) =>
          let dom := t.mem z
          let ok :=
            val2 exact t a b == (if dom then some (t.val z) else none) &&
            val2 wrapOp t a b == some (t.val (ofBv t w)) &&
            val2 defined t a b == some (Owned.bool dom) &&
            checkedIs (val2 checked t a b) (if dom then some (t.val z) else none) &&
            val2 sat t a b == some (t.val (clamp t z))
          if ok then none else some s!"{exact.spelling} {repr t} {a} {b}"

#eval expect "+, -, * and their wrap, defined, checked and sat rows on generated values" arithFails

def negFails : List String :=
  (IntTy.all.filter (·.signed)).flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 3 i 0
      let x := bv t a
      let dom := a != t.lo
      let abs := if x.msb then -x else x
      let ok :=
        val1 .ineg t a == (if dom then some (t.val (-a)) else none) &&
        val1 .iabs t a == (if dom then some (t.val a.natAbs) else none) &&
        val1 .inegWrap t a == some (t.val (ofBv t (-x))) &&
        val1 .iabsWrap t a == some (t.val (ofBv t abs)) &&
        val1 .inegDefined t a == some (Owned.bool dom) &&
        val1 .iabsDefined t a == some (Owned.bool dom) &&
        checkedIs (val1 .inegChecked t a) (if dom then some (t.val (ofBv t (-x))) else none) &&
        checkedIs (val1 .iabsChecked t a) (if dom then some (t.val (ofBv t abs)) else none)
      if ok then none else some s!"ineg and iabs {repr t} {a}"

#eval expect "ineg, iabs and their wrap, defined and checked rows on generated values" negFails

/-! ## Comparisons, minimum and maximum -/

def cmpFails : List String :=
  IntTy.all.flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 4 i 0
      let b := if rnd 4 i 61 % 4 == 0 then a else genInt t 4 i 1
      let x := bv t a
      let y := bv t b
      let lt := if t.signed then x.slt y else x.ult y
      let le := if t.signed then x.sle y else x.ule y
      let ok :=
        val2 .lt t a b == some (Owned.bool lt) &&
        val2 .le t a b == some (Owned.bool le) &&
        val2 .gt t a b == some (Owned.bool !le) &&
        val2 .ge t a b == some (Owned.bool !lt) &&
        val2 .eq t a b == some (Owned.bool (x == y)) &&
        val2 .ne t a b == some (Owned.bool (x != y)) &&
        val2 .imin t a b == some (t.val (ofBv t (if lt then x else y))) &&
        val2 .imax t a b == some (t.val (ofBv t (if lt then y else x)))
      if ok then none else some s!"comparisons {repr t} {a} {b}"

#eval expect "<, <=, >, >=, ==, !=, imin and imax on generated values" cmpFails

/-! ## Shifts and rotations at every u32 amount -/

def shiftFails : List String :=
  IntTy.all.flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 5 i 0
      let n := genAmount t 5 i
      let x := bv t a
      let shr := fun (k : Nat) => if t.signed then x.sshiftRight k else x >>> k
      let dom := n < t.bits
      let k := n % t.bits
      let ok :=
        Op.ishl.apply .canonical [] [t.val a, u32 n] == (if dom then some (t.val (ofBv t (x <<< n))) else none) &&
        Op.ishr.apply .canonical [] [t.val a, u32 n] == (if dom then some (t.val (ofBv t (shr n))) else none) &&
        Op.ishlDefined.apply .canonical [] [t.val a, u32 n] == some (Owned.bool dom) &&
        Op.ishrDefined.apply .canonical [] [t.val a, u32 n] == some (Owned.bool dom) &&
        Op.ishlWrap.apply .canonical [] [t.val a, u32 n] == some (t.val (ofBv t (x <<< k))) &&
        Op.ishrWrap.apply .canonical [] [t.val a, u32 n] == some (t.val (ofBv t (shr k))) &&
        Op.irotl.apply .canonical [] [t.val a, u32 n] == some (t.val (ofBv t (x.rotateLeft k))) &&
        Op.irotr.apply .canonical [] [t.val a, u32 n] == some (t.val (ofBv t (x.rotateRight k)))
      if ok then none else some s!"shifts and rotations {repr t} {a} {n}"

#eval expect "ishl, ishr, their wrap and defined rows, irotl and irotr at every u32 amount" shiftFails

/-! ## `imulhi`, the counts and `ibswap` -/

def popcount {w : Nat} (x : BitVec w) : Nat := ((List.range w).filter fun i => x.getLsbD i).length
def ctz {w : Nat} (x : BitVec w) : Nat := ((List.range w).takeWhile fun i => !x.getLsbD i).length
def clz {w : Nat} (x : BitVec w) : Nat := ((List.range w).reverse.takeWhile fun i => !x.getLsbD i).length

def bitsFails : List String :=
  IntTy.all.flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 6 i 0
      let b := genInt t 6 i 1
      let x := bv t a
      let w := 2 * t.bits
      let p := BitVec.ofInt w a * BitVec.ofInt w b
      let hi := ofBv t (BitVec.ofNat t.bits (p.toNat / 2 ^ t.bits))
      let ok :=
        val2 .imulhi t a b == some (t.val hi) &&
        val1 .ipopcount t a == some (u32 (popcount x)) &&
        val1 .ictz t a == some (u32 (ctz x)) &&
        val1 .iclz t a == some (u32 (clz x)) &&
        val1 .inot t a == some (t.val (ofBv t (~~~x)))
      if ok then none else some s!"imulhi and counts {repr t} {a} {b}"

#eval expect "imulhi, ipopcount, ictz, iclz and inot on generated values" bitsFails

/-! ## Conversions between integer types, and reinterpretation -/

def cvtFails : List String :=
  IntTy.all.flatMap fun src =>
    IntTy.all.flatMap fun dst =>
      (List.range (cases / 6)).filterMap fun i =>
        let a := genInt src (7 + src.bits + dst.bits) i (if src.signed then 0 else 1)
        let y := bv dst a
        let dom := ofBv dst y == a
        let args := [src.ty, dst.ty]
        let ok :=
          Op.cvt.apply .canonical args [src.val a] == (if dom then some (dst.val a) else none) &&
          Op.cvtDefined.apply .canonical args [src.val a] == some (Owned.bool dom) &&
          checkedIs (Op.cvtChecked.apply .canonical args [src.val a]) (if dom then some (dst.val a) else none) &&
          Op.cvtWrap.apply .canonical args [src.val a] == some (dst.val (ofBv dst y)) &&
          (if src.bits == dst.bits && src.signed != dst.signed then
            Op.reinterpret.apply .canonical args [src.val a] == some (dst.val (ofBv dst y))
           else true)
        if ok then none else some s!"cvt {repr src} to {repr dst} {a}"

#eval expect "cvt, cvt.defined, cvt.checked, cvt.wrap and reinterpret between integer types" cvtFails

/-- `reinterpret` between `i32`/`u32` and `f32`, and `i64`/`u64` and `f64`,
each way: the same K bits. -/
def floatBitsFails : List String :=
  [IntTy.i32, .u32, .i64, .u64].flatMap fun t =>
    (List.range cases).filterMap fun i =>
      let a := genInt t 8 i 0
      let n := (bv t a).toNat
      let fty : Ty := .float t.bits
      let ok :=
        Op.reinterpret.apply .canonical [t.ty, fty] [t.val a] == some (.float t.bits n) &&
        Op.reinterpret.apply .canonical [fty, t.ty] [.float t.bits n] == some (t.val a)
      if ok then none else some s!"reinterpret {repr t} {a}"

#eval expect "reinterpret between integers and floats on generated values" floatBitsFails

end IntRandomVectors
