import Whitefoot

/-!
# The integer rows' Result facts hold of their values (part L5)

[OP-17]: "once its domain is proved in the state before the step it publishes
its Result facts about that value". So every fact a row publishes at operand
intervals must hold of the row's value at any operand values in those
intervals; `ResultFactsSound` in `OpStatements.lean` states it, and it is not
proved yet. This file checks it on intervals and values drawn by a fixed
generator, for every integer row of the table at all eight types: each fact
is read as `ResultFact.Holds` reads it, by part L7's `evalRel`, a "when C"
fact where C held, a "when G" fact where G holds, a family at j from 0 to 12
and around the result, and an `Ok` fact at the payload. The reference is the
table's own statement that the facts hold of the value, the value being the
row's Result value cell, which `IntVectors.lean` and `IntRandomVectors.lean`
compare with `BitVec`.
-/

namespace OpFactSoundness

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

def inv0 : Inventory := Inventory.of []

/-- A point of a range [lo, hi]: its ends, -1, 0, 1, 2, small values, powers
of two and their neighbours, or any, each kept in the range. -/
def pick (lo hi : Int) (r r' : Nat) : Int :=
  let width := (hi - lo).toNat + 1
  let p := r / 16 % 64
  let z : Int :=
    match r % 16 with
    | 0 => lo
    | 1 => hi
    | 2 => lo + 1
    | 3 => hi - 1
    | 4 => -1
    | 5 => 0
    | 6 => 1
    | 7 => 2
    | 8 => ((r / 1024 % 20 : Nat) : Int)
    | 9 => ((2 ^ p : Nat) : Int) - 1
    | 10 => ((2 ^ p : Nat) : Int)
    | 11 => -((2 ^ p : Nat) : Int)
    | _ => lo + ((r' % width : Nat) : Int)
  if z < lo then lo else if hi < z then hi else z

/-- An interval in [lo, hi] and a value in it: one value a sixth of the time,
so that a constant operand's facts are read. -/
def genItv (lo hi : Int) (salt i k : Nat) : Itv × Int :=
  let x := pick lo hi (rnd salt i k) (rnd salt i (k + 1))
  let y := pick lo hi (rnd salt i (k + 2)) (rnd salt i (k + 3))
  let (a0, a1) := if x ≤ y then (x, y) else (y, x)
  let r := rnd salt i (k + 4)
  if r % 6 == 0 then (⟨a0, a0⟩, a0)
  else
    let v := match r / 6 % 4 with
      | 0 => a0
      | 1 => a1
      | _ => a0 + ((rnd salt i (k + 5) % ((a1 - a0).toNat + 1) : Nat) : Int)
    (⟨a0, a1⟩, v)

/-- The setting the table's facts are read in, with no type parameter. -/
def σ0 : RelSetting := factSetting inv0 [] .canonical Layouts.machine

def frame0 (env : FactEnv) : RelFrame σ0 := factFrame inv0 [] .canonical Layouts.machine env

def holds (env : FactEnv) (r : Rel) : Option Bool := evalRel σ0 (frame0 env) r

/-- The failures of one fact in an environment, read as `ResultFact.Holds`
reads it. -/
partial def factFails (env : FactEnv) : ResultFact → List String
  | .plain r => if holds env r == some true then [] else [s!"a fact gives {holds env r}"]
  | .whenC c f => if c then factFails env f else []
  | .whenG g f => if holds env g == some true then factFails env f else []
  | .family f =>
    let around : List Nat :=
      match List.lookup "r" env with
      | some (.int _ _ z, _) => if 0 ≤ z then [z.toNat - 1, z.toNat, z.toNat + 1] else []
      | _ => []
    ((List.range 13) ++ around).flatMap fun j =>
      (factFails env (f j)).map fun s => s!"at j = {j}: {s}"
  | .onOk f =>
    match List.lookup "r" env with
    | some (.agg false 0 (.full z .nil), _) => factFails (okEnv env z) f
    | _ => []

def intOf : Owned → Int
  | .int _ _ z => z
  | _ => 0

/-- The failures of every fact a row publishes at an application whose operand
values lie in the intervals. -/
def appFails (o : Op) (targs tys : List Ty) (itvs : List Itv) (vs : List Owned) : List String :=
  match o.select? inv0 [] o targs tys with
  | none => []
  | some (row, rt) =>
    match row.eval .canonical o targs vs with
    | none => []
    | some v =>
      let c : FactCtx := { tys := tys, targs := targs, itvs := itvs.map some }
      let env := appEnv tys vs rt v
      let site := s!"{o.spelling} at {tys.map tyName} {itvs.map fun i => (i.lo, i.hi)} {vs.map intOf} r {intOf v}"
      (row.facts o c).flatMap fun f => (factFails env f).map fun s => s!"{site}: {s}"

def cases : Nat := 40

def ops2 : List Op :=
  [.add, .sub, .mul, .div, .rem, .addWrap, .subWrap, .mulWrap, .addChecked, .subChecked, .mulChecked,
   .divChecked, .remChecked, .addSat, .subSat, .mulSat, .imin, .imax, .imulhi, .iand, .ior, .ixor,
   .eq, .ne, .lt, .le, .gt, .ge, .addDefined, .divDefined]

def ops1 : List Op :=
  [.ineg, .iabs, .inegWrap, .iabsWrap, .inegChecked, .iabsChecked, .inot, .ipopcount, .iclz, .ictz,
   .ibswap, .inegDefined]

def opsShift : List Op := [.ishl, .ishr, .ishlWrap, .ishrWrap, .irotl, .irotr, .ishlDefined]

def twoFails : List String :=
  IntTy.all.flatMap fun t =>
    ops2.flatMap fun o =>
      (List.range cases).flatMap fun i =>
        let salt := 1 + t.bits + (if t.signed then 1 else 0)
        let (ia, a) := genItv t.lo t.hi salt i 0
        let (ib, b) := genItv t.lo t.hi salt i 8
        appFails o [] [t.ty, t.ty] [ia, ib] [t.val a, t.val b]

#eval expect "the facts of the two-operand integer rows hold of their values" twoFails

def oneFails : List String :=
  IntTy.all.flatMap fun t =>
    ops1.flatMap fun o =>
      (List.range cases).flatMap fun i =>
        let (ia, a) := genItv t.lo t.hi (100 + t.bits + (if t.signed then 1 else 0)) i 0
        appFails o [] [t.ty] [ia] [t.val a]

#eval expect "the facts of the one-operand integer rows hold of their values" oneFails

def shiftFails : List String :=
  IntTy.all.flatMap fun t =>
    opsShift.flatMap fun o =>
      (List.range cases).flatMap fun i =>
        let salt := 200 + t.bits + (if t.signed then 1 else 0)
        let (ia, a) := genItv t.lo t.hi salt i 0
        let top : Int := if rnd salt i 30 % 4 == 0 then 2 ^ 32 - 1 else 2 * t.bits + 2
        let (ib, b) := genItv 0 top salt i 8
        appFails o [] [t.ty, Ty.u32] [ia, ib] [t.val a, .int 32 false b]

#eval expect "the facts of the shift and rotation rows hold of their values" shiftFails

def convFails : List String :=
  IntTy.all.flatMap fun s =>
    IntTy.all.flatMap fun d =>
      [Op.cvt, .cvtChecked, .cvtWrap, .reinterpret].flatMap fun o =>
        (List.range (cases / 4)).flatMap fun i =>
          let (ia, a) := genItv s.lo s.hi (300 + s.bits + d.bits) i (if s.signed then 0 else 16)
          appFails o [s.ty, d.ty] [s.ty] [ia] [s.val a]

#eval expect "the facts of the integer conversion rows hold of their values" convFails

end OpFactSoundness
