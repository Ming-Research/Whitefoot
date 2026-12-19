import Whitefoot.OpStatements

/-!
# The integer rows against `BitVec` (part L5)

The wrap, bit, shift, rotate, count, byte-swap and reinterpretation rows, and
the exact rows where their Domain holds, at all eight integer types, against
Lean's `BitVec` operations on the values' K-bit two's complements, which do
not use the model's arithmetic. Lean's core has no population count, leading
or trailing zero count or byte swap on `BitVec`; those references read the
bits one at a time with `BitVec.getLsbD`.
-/

namespace IntVectors

open Kernel

/-- Fails the build with the first failures when there are any. -/
def expect (what : String) (fails : List String) : IO Unit :=
  unless fails.isEmpty do
    throw <| IO.userError s!"{what}: {fails.length} failures, the first {fails.take 6}"

/-- A value of T read from K bits, as `BitVec` reads them. -/
def ofBv (t : IntTy) (x : BitVec t.bits) : Int := if t.signed then x.toInt else x.toNat

/-- Sample values of T: its ends, small values of both signs and bit patterns. -/
def samples (t : IntTy) : List Int :=
  ([t.lo, t.lo + 1, -2, -1, 0, 1, 2, 3, 7, 85, 100, 0x5A5A, 0x12345678, t.hi - 1, t.hi].filter
    fun z => t.mem z).eraseDups

/-- Shift amounts: every amount below K that a sample reaches, and K's
neighbours. -/
def shifts (t : IntTy) : List Nat := [0, 1, 3, 7, t.bits / 2, t.bits - 1]

def val2 (o : Op) (t : IntTy) (a b : Int) : Option Owned := o.apply .canonical [] [t.val a, t.val b]

/-- The `BitVec` operation of a total two-operand row. -/
def bvBinary (o : Op) (w : Nat) (x y : BitVec w) : BitVec w :=
  match o with
  | .addWrap => x + y
  | .subWrap => x - y
  | .mulWrap => x * y
  | .iand => x &&& y
  | .ior => x ||| y
  | _ => x ^^^ y

def binaryFails : List String :=
  IntTy.all.flatMap fun t =>
    [Op.addWrap, .subWrap, .mulWrap, .iand, .ior, .ixor].flatMap fun o =>
      (samples t).flatMap fun a => (samples t).filterMap fun b =>
        let want := t.val (ofBv t (bvBinary o t.bits (BitVec.ofInt t.bits a) (BitVec.ofInt t.bits b)))
        if val2 o t a b == some want then none else some s!"{o.spelling} {repr t} {a} {b}"

#eval expect "+wrap, -wrap, *wrap, iand, ior and ixor against BitVec" binaryFails

/-- `+`, `-` and `*` where their Domain holds, the exact sum, difference and
product, and nothing where it fails. -/
def exactFails : List String :=
  IntTy.all.flatMap fun t =>
    [(Op.add, fun (a b : Int) => a + b), (.sub, fun a b => a - b), (.mul, fun a b => a * b)].flatMap
      fun (o, g) =>
        (samples t).flatMap fun a => (samples t).filterMap fun b =>
          let want := if t.mem (g a b) then some (t.val (g a b)) else none
          if val2 o t a b == want then none else some s!"{o.spelling} {repr t} {a} {b}"

#eval expect "+, - and * inside and outside their Domain" exactFails

def unaryFails : List String :=
  IntTy.all.flatMap fun t =>
    (samples t).filterMap fun a =>
      let x := BitVec.ofInt t.bits a
      let ok :=
        Op.inot.apply .canonical [] [t.val a] == some (t.val (ofBv t (~~~x))) &&
        (if t.signed then
          Op.inegWrap.apply .canonical [] [t.val a] == some (t.val (ofBv t (-x))) &&
          Op.iabsWrap.apply .canonical [] [t.val a] ==
            some (t.val (ofBv t (if x.msb then -x else x)))
        else Op.inegWrap.apply .canonical [] [t.val a] == none)
      if ok then none else some s!"inot, ineg.wrap, iabs.wrap {repr t} {a}"

#eval expect "inot, ineg.wrap and iabs.wrap against BitVec" unaryFails

def u32 (n : Nat) : Owned := .int 32 false n

def shiftFails : List String :=
  IntTy.all.flatMap fun t =>
    (samples t).flatMap fun a => (shifts t).filterMap fun s =>
      let x := BitVec.ofInt t.bits a
      let shr := if t.signed then x.sshiftRight s else x >>> s
      let ok :=
        Op.ishl.apply .canonical [] [t.val a, u32 s] == some (t.val (ofBv t (x <<< s))) &&
        Op.ishr.apply .canonical [] [t.val a, u32 s] == some (t.val (ofBv t shr)) &&
        Op.ishlWrap.apply .canonical [] [t.val a, u32 (s + t.bits)] == some (t.val (ofBv t (x <<< s))) &&
        Op.ishrWrap.apply .canonical [] [t.val a, u32 (s + t.bits)] == some (t.val (ofBv t shr)) &&
        Op.irotl.apply .canonical [] [t.val a, u32 s] == some (t.val (ofBv t (x.rotateLeft s))) &&
        Op.irotr.apply .canonical [] [t.val a, u32 s] == some (t.val (ofBv t (x.rotateRight s))) &&
        Op.ishl.apply .canonical [] [t.val a, u32 t.bits] == none
      if ok then none else some s!"shifts and rotations {repr t} {a} {s}"

#eval expect "ishl, ishr, their wrap rows, irotl and irotr against BitVec" shiftFails

/-- The number of one bits, read bit by bit. -/
def popcount {w : Nat} (x : BitVec w) : Nat := ((List.range w).filter fun i => x.getLsbD i).length

/-- The number of zero bits below the lowest one bit, w when none is. -/
def ctz {w : Nat} (x : BitVec w) : Nat := ((List.range w).takeWhile fun i => !x.getLsbD i).length

/-- The number of zero bits above the highest one bit, w when none is. -/
def clz {w : Nat} (x : BitVec w) : Nat := ((List.range w).reverse.takeWhile fun i => !x.getLsbD i).length

/-- The bytes in reverse order: byte i, extracted, placed at byte w/8 - 1 - i. -/
def bswap {w : Nat} (x : BitVec w) : Nat :=
  ((List.range (w / 8)).map fun i => (x.extractLsb' (8 * i) 8).toNat * 2 ^ (8 * (w / 8 - 1 - i))).sum

def countFails : List String :=
  IntTy.all.flatMap fun t =>
    (samples t).filterMap fun a =>
      let x := BitVec.ofInt t.bits a
      let ok :=
        Op.ipopcount.apply .canonical [] [t.val a] == some (u32 (popcount x)) &&
        Op.ictz.apply .canonical [] [t.val a] == some (u32 (ctz x)) &&
        Op.iclz.apply .canonical [] [t.val a] == some (u32 (clz x)) &&
        (if t.bits == 8 then true
         else Op.ibswap.apply .canonical [] [t.val a] == some (t.val (ofBv t (BitVec.ofNat t.bits (bswap x)))))
      if ok then none else some s!"counts and ibswap {repr t} {a}"

#eval expect "ipopcount, ictz, iclz and ibswap bit by bit" countFails

/-- `reinterpret` between the two types of one width, and `cvt.wrap` between
any two, against `BitVec`. -/
def reinterpretFails : List String :=
  IntTy.all.flatMap fun s =>
    IntTy.all.flatMap fun d =>
      (samples s).filterMap fun a =>
        let wrapped := d.val (ofBv d (BitVec.ofInt d.bits a))
        let ok :=
          Op.cvtWrap.apply .canonical [s.ty, d.ty] [s.val a] == some wrapped &&
          (if s.bits == d.bits && s.signed != d.signed then
            Op.reinterpret.apply .canonical [s.ty, d.ty] [s.val a] == some wrapped
           else true)
        if ok then none else some s!"reinterpret and cvt.wrap {repr s} {repr d} {a}"

#eval expect "reinterpret and cvt.wrap against BitVec" reinterpretFails

/-- `imulhi`: the high K bits of the 2K-bit product. -/
def mulhiFails : List String :=
  IntTy.all.flatMap fun t =>
    (samples t).flatMap fun a => (samples t).filterMap fun b =>
      let w := 2 * t.bits
      let p := BitVec.ofInt w a * BitVec.ofInt w b
      let hi := BitVec.ofNat t.bits (p.toNat / 2 ^ t.bits)
      if val2 .imulhi t a b == some (t.val (ofBv t hi)) then none
      else some s!"imulhi {repr t} {a} {b}"

#eval expect "imulhi against BitVec" mulhiFails

end IntVectors
