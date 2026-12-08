import Fixtures.IntVectors

/-!
# The Result facts of the integer rows at sample operands (part L5)

Before `ResultFactsSound` is proved for them, every Result fact a row
publishes for integer operands is evaluated at sample operands: every family
whose rows take integer operands, at all eight integer types, and `cvt`,
`cvt.checked`, `cvt.wrap` and `reinterpret` between any two integer types.
Each operand takes a few intervals within its type (its whole range, its two
ends, small ones of either sign), each with its ends and up to two of
`IntVectors.samples` inside it as values. Where the row has a value, each
fact it publishes for those intervals is evaluated as `ResultFact.Holds`
reads it (`holds`): its relation by part L7's `evalRel`, a "when C" fact only
where C held, a "when G" fact where G evaluates to true, a family at j from 0
to K + 1, and a fact on the `Ok` edge of its payload. A fact that does not
hold fails the build with the first failures.

The hull's ends being values the expression takes is `CornerHullExact`,
which item 856 proves; it is not sampled here, since the type's range or the
Domain limits an end at many sample intervals. The facts about float values
are left to item 858's proofs.
-/

namespace OpFactTesting

open Kernel

def inv0 : Inventory := Inventory.of []

/-- `ResultFact.Holds`, decided at one application, a family at j from 0 to
`jmax`. -/
def holds (jmax : Nat) : ResultFact → FactEnv → Bool
  | .plain r, env =>
    evalRel (factSetting inv0 [] .canonical Layouts.machine) (factFrame inv0 [] .canonical Layouts.machine env) r ==
      some true
  | .whenC c f, env => !c || holds jmax f env
  | .whenG g f, env =>
    !(evalRel (factSetting inv0 [] .canonical Layouts.machine) (factFrame inv0 [] .canonical Layouts.machine env) g ==
        some true) ||
      holds jmax f env
  | .family f, env => (List.range (jmax + 1)).all fun j => holds jmax (f j) env
  | .onOk f, env =>
    match List.lookup "r" env with
    | some (.agg false 0 (.full z .nil), _) => holds jmax f (okEnv env z)
    | _ => true

/-! ## The checker rejects a fact that does not hold -/

/-- `+` at a = 1, b = 1 of i32, r = 2. -/
def envAdd11 : FactEnv :=
  appEnv [IntTy.i32.ty, IntTy.i32.ty] [IntTy.i32.val 1, IntTy.i32.val 1] IntTy.i32.ty (IntTy.i32.val 2)

#guard holds 33 (.plain (rEq tR (.add (tOpd 0) (tOpd 1)))) envAdd11
#guard !holds 33 (.plain (rLe tR (tOpd 0))) envAdd11
#guard holds 33 (.whenC false (.plain (rLe tR (tOpd 0)))) envAdd11
#guard !holds 33 (.whenC true (.plain (rLe tR (tOpd 0)))) envAdd11
#guard holds 33 (.whenG (rLe (tOpd 0) (tK 0)) (.plain (rLe tR (tOpd 0)))) envAdd11
#guard !holds 33 (.whenG (rLe (tK 0) (tOpd 0)) (.plain (rLe tR (tOpd 0)))) envAdd11
-- r <= j fails at j = 0 and j = 1, and a family fails where one member does.
#guard !holds 33 (.family fun j => .plain (rLe tR (tK j))) envAdd11
#guard holds 33 (.family fun j => .plain (rLe (tK 0) (.add tR (tK j)))) envAdd11

/-! ## The sweep -/

/-- Intervals of an operand of type t, each within t's range. -/
def itvs (t : IntTy) : List Itv :=
  ([⟨t.lo, t.hi⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-3, 5⟩, ⟨1, 7⟩, ⟨t.lo, t.lo + 2⟩, ⟨t.hi - 2, t.hi⟩, ⟨-8, -1⟩].filter
    fun i => i.within t.lo t.hi).eraseDups

/-- Intervals of a shift amount, a `u32`, for a T of K bits: below K, at
K - 1, at K and above, and the whole range. -/
def shiftItvs (k : Nat) : List Itv :=
  [⟨0, 0⟩, ⟨1, 3⟩, ⟨0, (k : Int) - 1⟩, ⟨(k : Int) - 1, (k : Int) - 1⟩, ⟨(k : Int), (k : Int) + 5⟩,
   ⟨IntTy.u32.lo, IntTy.u32.hi⟩]

/-- Values in an interval: its ends and up to two samples of t inside it. -/
def valuesIn (t : IntTy) (i : Itv) : List Int :=
  ([i.lo, i.hi] ++ ((IntVectors.samples t).filter i.mem).take 2).eraseDups

/-- An operand's intervals, each with its values. -/
abbrev Choices := List (Itv × List Owned)

def intChoices (t : IntTy) : Choices := (itvs t).map fun i => (i, (valuesIn t i).map t.val)

def shiftChoices (t : IntTy) : Choices :=
  (shiftItvs t.bits).map fun i => (i, (valuesIn IntTy.u32 i).map IntTy.u32.val)

/-- Every combination of one element from each list. -/
def combos {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (combos rest).map (x :: ·)

/-- An integer operand as text. -/
def valueText : Owned → String
  | .int _ _ z => toString z
  | _ => "?"

/-- How many facts were evaluated, and the ones that did not hold, as text:
`row` applied as `o` at every combination of the operands' intervals and of
values in them. -/
def failuresOf (jmax : Nat) (row : ScalarRow) (rt : Ty) (o : Op) (targs tys : List Ty)
    (choices : List Choices) : Nat × List String :=
  (combos choices).foldl (init := (0, [])) fun acc picks =>
    let c : FactCtx := { tys := tys, targs := targs, itvs := picks.map fun p => some p.1 }
    let facts := row.facts o c
    (combos (picks.map (·.2))).foldl (init := acc) fun (count, fails) vs =>
      match row.eval .canonical o targs vs with
      | none => (count, fails)
      | some v =>
        let env := appEnv tys vs rt v
        let bad := facts.filter fun f => !holds jmax f env
        (count + facts.length,
          if bad.isEmpty then fails
          else fails ++ [s!"{o.spelling} {targs.map tyName} {tys.map tyName} at {repr (picks.map (·.1))} " ++
            s!"{vs.map valueText}: {bad.length} of {facts.length}"])

/-- The same for the row the family selects at those types. -/
def failures (jmax : Nat) (o : Op) (targs tys : List Ty) (choices : List Choices) : Nat × List String :=
  match o.select? inv0 [] targs tys with
  | some (row, rt) => failuresOf jmax row rt o targs tys choices
  | none => (0, [])

def sum (rs : List (Nat × List String)) : Nat × List String :=
  rs.foldl (fun (n, f) (n', f') => (n + n', f ++ f')) (0, [])

/-- Fails the build when a fact does not hold, or when fewer than `least`
were evaluated. -/
def expectSweep (what : String) (least : Nat) (r : Nat × List String) : IO Unit := do
  IntVectors.expect what r.2
  unless least ≤ r.1 do
    throw <| IO.userError s!"{what}: only {r.1} facts evaluated"
  IO.println s!"{what}: {r.1} facts evaluated, all hold"

-- A wrong fact planted in `+`'s row fails the sweep.
#guard !(failuresOf 9 { rowAdd with facts := fun _ _ => [.plain (rLe tR (tOpd 0))] } IntTy.i8.ty .add [] [IntTy.i8.ty, IntTy.i8.ty]
  [intChoices .i8, intChoices .i8]).2.isEmpty

def binOps : List Op :=
  [.add, .sub, .mul, .div, .rem, .addWrap, .subWrap, .mulWrap, .addDefined, .subDefined, .mulDefined,
   .divDefined, .remDefined, .addChecked, .subChecked, .mulChecked, .divChecked, .remChecked, .addSat,
   .subSat, .mulSat, .imin, .imax, .imulhi, .iand, .ior, .ixor, .eq, .ne, .lt, .le, .gt, .ge]

def unOps : List Op :=
  [.ineg, .iabs, .inegWrap, .iabsWrap, .inegDefined, .iabsDefined, .inegChecked, .iabsChecked, .inot,
   .ipopcount, .iclz, .ictz, .ibswap]

def shiftOps : List Op := [.ishl, .ishr, .ishlWrap, .ishrWrap, .ishlDefined, .ishrDefined, .irotl, .irotr]

def intSweep : Nat × List String :=
  sum <| IntTy.all.flatMap fun t =>
    (binOps.map fun o => failures (t.bits + 1) o [] [t.ty, t.ty] [intChoices t, intChoices t]) ++
    (unOps.map fun o => failures (t.bits + 1) o [] [t.ty] [intChoices t]) ++
    (shiftOps.map fun o => failures (t.bits + 1) o [] [t.ty, Ty.u32] [intChoices t, shiftChoices t])

#eval expectSweep "the integer rows' Result facts at sample operands" 10000 intSweep

def convSweep : Nat × List String :=
  sum <| IntTy.all.flatMap fun s => IntTy.all.flatMap fun d =>
    [Op.cvt, .cvtChecked, .cvtWrap, .reinterpret].map fun o =>
      failures (max s.bits d.bits + 1) o [s.ty, d.ty] [s.ty] [intChoices s]

#eval expectSweep "the integer conversions' Result facts at sample operands" 100 convSweep

def binOnly (ts : List IntTy) : Nat × List String :=
  sum <| ts.flatMap fun t => binOps.map fun o => failures (t.bits + 1) o [] [t.ty, t.ty] [intChoices t, intChoices t]

def unOnly (ts : List IntTy) : Nat × List String :=
  sum <| ts.flatMap fun t => unOps.map fun o => failures (t.bits + 1) o [] [t.ty] [intChoices t]

def shiftOnly (ts : List IntTy) : Nat × List String :=
  sum <| ts.flatMap fun t =>
    shiftOps.map fun o => failures (t.bits + 1) o [] [t.ty, Ty.u32] [intChoices t, shiftChoices t]

def convOnly (ts : List IntTy) : Nat × List String :=
  sum <| ts.flatMap fun s => IntTy.all.flatMap fun d =>
    [Op.cvt, .cvtChecked, .cvtWrap, .reinterpret].map fun o =>
      failures (max s.bits d.bits + 1) o [s.ty, d.ty] [s.ty] [intChoices s]

def timedRun (f : Unit → Nat × List String) : IO String := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  pure s!"{r.1}/{t1 - t0}"

#eval show IO Unit from do
  let n ← IO.monoMsNow
  let ts := if n == 0 then [] else IntTy.all
  let b ← timedRun fun _ => binOnly ts
  let u ← timedRun fun _ => unOnly ts
  let s ← timedRun fun _ => shiftOnly ts
  let c ← timedRun fun _ => convOnly ts
  let b8 ← timedRun fun _ => binOnly (ts.filter (·.bits == 8))
  let b64 ← timedRun fun _ => binOnly (ts.filter (·.bits == 64))
  let b2 ← timedRun fun _ => binOnly ts
  throw <| IO.userError s!"sweep timing facts/ms: bin {b} un {u} shift {s} conv {c} bin8 {b8} bin64 {b64} bin-again {b2}"

end OpFactTesting
