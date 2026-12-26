import Fixtures.OwnershipAtomicTesting
import Fixtures.OwnershipCounterexamples
import Fixtures.OpFactTesting

/-!
# Whole bodies and sweeps for the draft's loop headers, cursors and row values

Beside `Fixtures/DraftReferenceGaps.lean`, whose checks are of single pairs and
one join. Each expectation is a sentence of `spec/next/kernel-spec.md`, named
at the check.
-/

namespace OwnFixture.DraftReferenceGapsTesting

open Kernel OwnFixture OwnCounter

def noAnswer : Query T → Bool := fun _ => false

/-- The fixtures' cells with a struct of three `Top`s and a handle of a `Top`. -/
def wide : TypeCells T := { cells with
  fields := fun t => if t == "Trio" then ["Top", "Top", "Top"] else cells.fields t
  object := fun t => if t == "Shared<Top>" then some (.shared, "Top") else cells.object t
  handle := fun t => t == "Shared<Top>" || cells.handle t
  releaseAction := fun t => t == "Shared<Top>" || cells.releaseAction t }

def refusals (l : Lowered) : List String :=
  (checkOwnership wide l.pr l.prog).map fun r => s!"{r.rule} at node {r.node}"

/-! ## A loop entered with covers of one root [REF-1]

The first loop makes `p` a cover of `x.0` and `q` one of `x.1`. The second is
entered with `cur` at `p` or at `other`, writes through `cur` and rebinds it.
The compiler's test of the same program is
`semantic::tests::references::entering_covers_of_one_root_join_whether_or_not_the_walk_restarts`. -/

def twoCovers (other : String) (kept : RPlace T) : Lowered := { prog := [{
  locals := [("x", "Trio", .own), ("y", "Top", .own), ("again", "bool", .own), ("p", "Slots<E>", .ref),
    ("q", "Slots<E>", .ref), ("cur", "Slots<E>", .ref), ("keep", "Slots<E>", .ref)],
  nodes := [
    nd [.init "x" (.leaf (lit (strct [twoWindows, twoWindows, twoWindows])))] [1],
    nd [.init "y" (.leaf (lit twoWindows))] [2],
    nd [.init "again" (.leaf (lit (bool true)))] [3],
    nd [.formRef "p" (at_ "x" [.field 0, .field 0]), .formRef "q" (at_ "x" [.field 1, .field 0]),
      .formRef "keep" kept] [4],
    nd [.branch (B "again")] [5, 7],
    nd [.formRef "p" (at_ "x" [.field 0, .field 1]), .formRef "q" (at_ "x" [.field 1, .field 1])] [6],
    nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
    nd [.branch (B "again")] [8, 9],
    nd [.formRef "cur" (via "p")] [10],
    nd [.formRef "cur" (via other)] [10],
    nd [.branch (B "again")] [11, 14],
    nd [.assign (via "cur") (.leaf (lit (empty 1))), .scopeExit []] [12],
    nd [.formRef "cur" (via "cur")] [13],
    nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 10),
    nd [.read (via "keep" [.measure Layout.len])] [15],
    nd [.scopeExit [["x", "y", "again", "p", "q", "cur", "keep"]]] [16],
    nd [retStatus 0] []] }] }

#eval expectEq "covers of x.0 and x.1 enter as x.**, so the write ends a reference into x.2"
  (refusals (twoCovers "q" (at_ "x" [.field 2, .field 0]))) ["REF-2 at node 14"]
-- Controls: another root is untouched, and one cover alone keeps its anchor.
#eval expectEq "the joined cover leaves another root's reference"
  (refusals (twoCovers "q" (at_ "y" [.field 0]))) []
#eval expectEq "one entering cover of x.0 leaves a reference into x.1"
  (refusals (twoCovers "p" (at_ "x" [.field 1, .field 0]))) []

/-- What loop head 1 holds of `name` where its entering edges deliver `edges`
and its backedges have added `added`. The loop rebinds `cur` alone. -/
def headOf (name : String) (edges : List (List (Loc T))) (added : List (Loc T)) : List (Loc T) :=
  let b : Body T := { locals := [("e", "Trio", .own), (name, "Slots<E>", .ref)], nodes := [
    nd [] [1], nd [.branch (B "again")] [2, 3], nd [.formRef "cur" (via "cur"), .scopeExit []] [] (some 1), nd [retUnit] []] }
  let c : Ctx T := { tc := wide, pr := fun _ => noAnswer, body := b, node := 1, counted := countedAt b 1 }
  let summary : List (Holder T) := if added.isEmpty then [] else [{ name, targets := added }]
  (passInput c (edges.map fun ls => ({ live := ["e"], holders := [{ name, targets := ls }] } : AState T))
    summary).1.holders.flatMap (·.targets)

def own (steps : List (StepR T)) : Loc T := .cover (at_ "e" steps) (1, "cur") [] false
def left : Loc T := .cover (at_ "e" [.field 0, .field 0]) (7, "p") [] false
def right : Loc T := .cover (at_ "e" [.field 0, .field 1]) (7, "q") [] false

-- "the longest common definitely identical prefix", not the root.
#guard headOf "cur" [[left], [right]] [] == [own [.field 0]]
-- A backedge's contribution shortens the joined prefix or leaves it.
#guard headOf "cur" [[left], [right]] [.path (at_ "e" [.field 0, .field 2])] == [own [.field 0]]
#guard headOf "cur" [[left], [right]] [.path (at_ "e" [.field 2])] == [own []]
-- Alternatives that share a root and step kinds share the captured identity,
-- so it is part of the common prefix.
#guard headOf "cur" [[.cover (at_ "e" [.index "Slots<E>" 5, .field 0]) (7, "p") [] false],
    [.cover (at_ "e" [.index "Slots<E>" 6, .field 1]) (7, "q") [] false]] [] ==
  [own [.index "Slots<E>" (.header 1 "cur" (.binding "e") [.index] 0)]]
-- Each root has one description, whether its alternatives are paths or covers.
#guard
  let ls := headOf "cur" [[.path (at_ "f" [.field 0]), left], [.path (at_ "e" [.field 1]), .path (at_ "f" [.field 1])]] []
  ls.filter (·.root == .binding "e") == [own []] &&
    ls.filter (·.root == .binding "f") == [.cover (B "f") (1, "cur") [] false]
-- Control: the description is of a holder the loop may rebind; another keeps
-- the union of its edges.
#guard headOf "other" [[left], [right]] [] == [left, right]

/-! ## A cursor that starts at a statement's binding [REF-2]

A loop in the block writes through `cur`, which starts at a field of the state
and moves to the other. The binding `v` is read in the loop and after it. -/

def stateCursor : Lowered := { prog := [{
  locals := [("h", "Shared<Top>", .own), ("again", "bool", .own), ("v", "Top", .ref), ("cur", "Slots<E>", .ref)],
  nodes := [
    nd [.share "h" (.leaf (lit twoWindows)) "Top"] [1],
    nd [.init "again" (.leaf (lit (bool true)))] [2],
    nd [.atomicBegin "v" (B "h") []] [3],
    nd [.formRef "cur" (via "v" [.field 0])] [4],
    nd [.branch (B "again")] [5, 8],
    nd [.assign (via "cur") (.leaf (lit (empty 1))), .scopeExit []] [6],
    nd [.formRef "cur" (via "v" [.field 1])] [7],
    nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
    nd [.read (via "v" [.field 0, .measure Layout.len])] [9],
    nd [.atomicEnd "v"] [10],
    nd [.scopeExit [["v", "cur"]]] [11],
    nd [.scopeExit [["h", "again"]]] [12],
    nd [retStatus 0] []] }] }

#eval expectEq "a write through a cursor into the state keeps the statement's binding" (refusals stateCursor) []

-- A consumption below an element is none of its window or of the element
-- itself. Control: past a referent step the depth is unknown.
#guard !mayPrefixOrSelf cells noAnswer (.cover (at_ "x" [.index "Slots<E>" 0]) (3, "cur") [] false) (.path (B "x"))
#guard !mayPrefixOrSelf cells noAnswer (.cover (at_ "x" [.index "Slots<Outer>" 0, .field 0]) (3, "cur") [] false)
  (.path (at_ "x" [.index "Slots<Outer>" 0]))
#guard mayPrefixOrSelf cells noAnswer (.cover (at_ "x" [.deref, .field 0]) (3, "cur") [] false) (.path (B "x"))

/-! ## Every integer row at operands of one value [OP-17]

"When every operand's interval is one value, the hull of an integer result is
the row's value at those values." The facts published there must hold of the
row's value, or of an `Ok` of it, and of neither neighbour. -/

/-- The facts a row publishes at a step. -/
def published (row : ScalarRow) (o : Op) (c : FactCtx) : List ResultFact := row.stepFacts o c

/-- An integer result, or the integer an `Ok` holds, moved by `d`. -/
def moved (d : Int) : Owned → Option Owned
  | .int b s z => some (.int b s (z + d))
  | .agg false 0 (.full (.int b s z) .nil) => some (.agg false 0 (.full (.int b s (z + d)) .nil))
  | _ => none

/-- The operand values at which `o`'s facts do not pin its integer result, and
a line where it gave no integer at any of them. -/
def unpinned (o : Op) (ts : List IntTy) (choices : List (List Int)) (targs : List Ty := []) : List String :=
  let tys := ts.map (·.ty)
  match o.select? OpFactTesting.inv0 [] targs tys with
  | none => [s!"{o.spelling}: no row"]
  | some (row, rt) =>
    let results := (OpFactTesting.combos choices).filterMap fun zs => do
      let vs := (ts.zip zs).map fun (t, z) => t.val z
      let v ← row.eval o targs vs
      let below ← moved (-1) v
      let above ← moved 1 v
      let facts := published row o { tys, targs, itvs := zs.map fun z => some (Itv.single z) }
      let hold := fun r => facts.all fun f => OpFactTesting.holds 33 f (appEnv tys vs rt r)
      return (zs, hold v && !hold below && !hold above)
    if results.isEmpty then [s!"{o.spelling}: no integer result"]
    else (results.filter (!·.2)).map fun r => s!"{o.spelling} at {r.1}"

def signedAt : List Int := [-128, -127, -3, -1, 0, 1, 2, 7, 127]
def unsignedAt : List Int := [0, 1, 2, 7, 128, 255]

def twoOperands : List Op :=
  [.add, .sub, .mul, .div, .rem, .addWrap, .subWrap, .mulWrap, .addChecked, .subChecked, .mulChecked,
   .divChecked, .remChecked, .addSat, .subSat, .mulSat, .imin, .imax, .imulhi, .iand, .ior, .ixor]
def shifts : List Op := [.ishl, .ishr, .ishlWrap, .ishrWrap, .irotl, .irotr]
def signedOnly : List Op := [.ineg, .iabs, .inegWrap, .iabsWrap, .inegChecked, .iabsChecked]
def oneOperand : List Op := [.inot, .ipopcount, .iclz, .ictz, .ibswap]

#eval expectEq "two operands of i8" (twoOperands.flatMap (unpinned · [.i8, .i8] [signedAt, signedAt])) []
#eval expectEq "two operands of u8" (twoOperands.flatMap (unpinned · [.u8, .u8] [unsignedAt, unsignedAt])) []
#eval expectEq "shifts of i8" (shifts.flatMap (unpinned · [.i8, .u32] [signedAt, [0, 1, 7, 8, 9]])) []
#eval expectEq "shifts of u8" (shifts.flatMap (unpinned · [.u8, .u32] [unsignedAt, [0, 1, 7, 8, 9]])) []
#eval expectEq "one signed operand" (signedOnly.flatMap (unpinned · [.i8] [signedAt])) []
#eval expectEq "one operand of i16" (oneOperand.flatMap (unpinned · [.i16] [[-32768, -2, 0, 1, 256, 32767]])) []
#eval expectEq "one operand of u64"
  (oneOperand.flatMap (unpinned · [.u64] [[0, 1, 256, 9223372036854775808, 18446744073709551615]])) []
#eval expectEq "conversions of integers"
  ([(IntTy.i32, IntTy.i8), (.i8, .u8), (.u8, .i8), (.i8, .u64), (.u64, .i64)].flatMap fun (a, b) =>
    [Op.cvtWrap, .cvtChecked].flatMap (unpinned · [a]
      [([-2147483648, -129, -1, 0, 1, 127, 200, 2147483648, 18446744073709551615] : List Int).filter a.mem]
      [a.ty, b.ty])) []

end OwnFixture.DraftReferenceGapsTesting
