import Fixtures.IntVectors
import Whitefoot.OpProof.Groups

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
hold fails the build with the first failures, and so does a family that
selects no row at any type or a row of `exactRows` or `intOtherRows` the
sweep never reaches.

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

/-- What a sweep did at one family: how many combinations of the operands'
intervals selected a row (`selected`) and the facts the row published there
(`published`), how many combinations of values in them the row had a value
at (`values`) and the facts evaluated there (`evaluated`), and the facts that
did not hold, as text. -/
structure Tally where
  selected : Nat := 0
  published : Nat := 0
  values : Nat := 0
  evaluated : Nat := 0
  fails : List String := []

def Tally.add (a b : Tally) : Tally :=
  ⟨a.selected + b.selected, a.published + b.published, a.values + b.values, a.evaluated + b.evaluated,
    a.fails ++ b.fails⟩

/-- `row` applied as `o` at every combination of the operands' intervals and
of values in them. -/
def failuresOf (jmax : Nat) (row : ScalarRow) (rt : Ty) (o : Op) (targs tys : List Ty)
    (choices : List Choices) : Tally :=
  (combos choices).foldl (init := {}) fun acc picks =>
    let c : FactCtx := { tys := tys, targs := targs, itvs := picks.map fun p => some p.1 }
    let facts := row.stepFacts o c
    let acc := { acc with selected := acc.selected + 1, published := acc.published + facts.length }
    (combos (picks.map (·.2))).foldl (init := acc) fun acc vs =>
      match row.eval .canonical o targs vs with
      | none => acc
      | some v =>
        let env := appEnv tys vs rt v
        let bad := facts.filter fun f => !holds jmax f env
        { acc with
          values := acc.values + 1
          evaluated := acc.evaluated + facts.length
          fails :=
            if bad.isEmpty then acc.fails
            else acc.fails ++ [s!"{o.spelling} {targs.map tyName} {tys.map tyName} at {repr (picks.map (·.1))} " ++
              s!"{vs.map valueText}: {bad.length} of {facts.length}"] }

/-- The same for the row the family selects at those types; nothing where it
selects none. -/
def failures (jmax : Nat) (o : Op) (targs tys : List Ty) (choices : List Choices) : Tally :=
  match o.select? inv0 [] targs tys with
  | some (row, rt) => failuresOf jmax row rt o targs tys choices
  | none => {}

-- A wrong fact planted in `+`'s row fails the sweep.
#guard !(failuresOf 9 { rowAdd with facts := fun _ _ => [.plain (rLe tR (tOpd 0))] } IntTy.i8.ty .add [] [IntTy.i8.ty, IntTy.i8.ty]
  [intChoices .i8, intChoices .i8]).fails.isEmpty

def binOps : List Op :=
  [.add, .sub, .mul, .div, .rem, .addWrap, .subWrap, .mulWrap, .addDefined, .subDefined, .mulDefined,
   .divDefined, .remDefined, .addChecked, .subChecked, .mulChecked, .divChecked, .remChecked, .addSat,
   .subSat, .mulSat, .imin, .imax, .imulhi, .iand, .ior, .ixor, .eq, .ne, .lt, .le, .gt, .ge]

def unOps : List Op :=
  [.ineg, .iabs, .inegWrap, .iabsWrap, .inegDefined, .iabsDefined, .inegChecked, .iabsChecked, .inot,
   .ipopcount, .iclz, .ictz, .ibswap]

def shiftOps : List Op := [.ishl, .ishr, .ishlWrap, .ishrWrap, .ishlDefined, .ishrDefined, .irotl, .irotr]

/-- A family applied at T: its operand types and their intervals and values. -/
def shapeAt (o : Op) (t : IntTy) : List Ty × List Choices :=
  if binOps.contains o then ([t.ty, t.ty], [intChoices t, intChoices t])
  else if shiftOps.contains o then ([t.ty, Ty.u32], [intChoices t, shiftChoices t])
  else ([t.ty], [intChoices t])

/-- A family applied at each of the eight integer types. -/
def intTally (o : Op) : Tally :=
  IntTy.all.foldl (init := {}) fun acc t =>
    let (tys, choices) := shapeAt o t
    acc.add (failures (t.bits + 1) o [] tys choices)

/-- A conversion family applied between each two integer types. -/
def convTally (o : Op) : Tally :=
  IntTy.all.foldl (init := {}) fun acc s => IntTy.all.foldl (init := acc) fun acc d =>
    acc.add (failures (max s.bits d.bits + 1) o [s.ty, d.ty] [s.ty] [intChoices s])

/-! ## What the sweep reached

A family that selects no row at any type, or a row the sweep never reaches,
would leave the facts unevaluated with no fact failing. So the sweep also
fails where a family it applies selects no row at any type, and where a row
of `exactRows` or `intOtherRows` was never selected, never had a value, or
published facts none of which was evaluated. A row's count is the sum of its
families' counts, which is its own only where each of its families has no
other row, so that is checked too. -/

/-- The text naming a row: its families' spellings. -/
def rowName (row : ScalarRow) : String := s!"{row.ops.map Op.spelling}"

/-- What the tallies leave unreached: a tallied family that selected no row,
and of `rows`, a row with a family that has another row or was not tallied,
or that was never selected, never had a value, or published facts none of
which was evaluated. -/
def unreached (tallies : List (Op × Tally)) (rows : List ScalarRow) : List String :=
  (tallies.filterMap fun (o, t) =>
    if t.selected == 0 then some s!"{o.spelling} selects no row" else none) ++
  rows.filterMap fun row =>
    let ts := row.ops.map fun o => List.lookup o tallies
    if row.ops.any (fun o => o.rows.length != 1) then some s!"{rowName row}: a family with another row"
    else if ts.any Option.isNone then some s!"{rowName row}: a family not swept"
    else
      let t := (ts.filterMap id).foldl Tally.add {}
      if t.selected == 0 then some s!"{rowName row} never selected"
      else if t.values == 0 then some s!"{rowName row} never had a value"
      else if t.published != 0 && t.evaluated == 0 then some s!"{rowName row}: no fact evaluated"
      else none

-- Each condition fails the check: a family that selects no row (`fsqrt` at
-- the integer types), a row whose family is not swept, one never selected,
-- one without a value, one whose facts were not evaluated, and a family with
-- another row.
#guard !(unreached [(.fsqrt, intTally .fsqrt)] []).isEmpty
#guard !(unreached [] [rowAdd]).isEmpty
#guard !(unreached [(.add, {})] [rowAdd]).isEmpty
#guard !(unreached [(.add, { selected := 1, published := 1 })] [rowAdd]).isEmpty
#guard !(unreached [(.add, { selected := 1, published := 1, values := 1 })] [rowAdd]).isEmpty
#guard !(unreached [(.cvt, { selected := 1, values := 1 })] [rowCvtIntInt]).isEmpty
#guard (unreached [(.add, { selected := 1, published := 1, values := 1, evaluated := 1 })] [rowAdd]).isEmpty

/-- Fails the build when a fact does not hold, when a family or row was not
reached, or when fewer than `least` facts were evaluated. -/
def expectSweep (what : String) (least : Nat) (tallies : List (Op × Tally)) (rows : List ScalarRow) :
    IO Unit := do
  let t := (tallies.map (·.2)).foldl Tally.add {}
  IntVectors.expect what t.fails
  IntVectors.expect s!"{what}, what was reached" (unreached tallies rows)
  unless least ≤ t.evaluated do
    throw <| IO.userError s!"{what}: only {t.evaluated} facts evaluated"
  IO.println s!"{what}: {t.evaluated} facts evaluated, all hold"

#eval expectSweep "the integer rows' Result facts at sample operands" 10000
  ((binOps ++ unOps ++ shiftOps).map fun o => (o, intTally o)) (exactRows ++ intOtherRows)

#eval expectSweep "the integer conversions' Result facts at sample operands" 100
  ([Op.cvt, .cvtChecked, .cvtWrap, .reinterpret].map fun o => (o, convTally o)) []

end OpFactTesting
