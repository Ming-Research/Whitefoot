import Fixtures.OwnershipAtomicTesting
import Fixtures.OwnershipCounterexamples
import Fixtures.OpFactTesting

/-!
# What the draft gives a write through a loop's cursor, a loop entered with
# two covers of one root, a rebound statement binding, a parameter beside an
# opened state and a row at single values

Each check states what a sentence of `spec/next/kernel-spec.md` gives.
-/

namespace OwnFixture.DraftReferenceGaps

open Kernel OwnFixture OwnCounter

def noAnswer : Query T → Bool := fun _ => false
def tid : Nat × String := (3, "cur")

/-! ## A write at or below a cover's anchor keeps a reference at or above it [REF-2] -/

#guard !mayProperPrefix cells noAnswer (.cover (B "x") tid [] false) (.path (B "x"))
#guard !mayProperPrefix cells noAnswer (.cover ⟨.state "s", []⟩ tid [] false) (.path ⟨.state "s", []⟩)
#guard !mayProperPrefix cells noAnswer (.cover (at_ "x" [.field 0]) tid [] false) (.path (B "x"))
-- A consumption is also none of the paths at the anchor, and one strictly
-- below it is none at a place above.
#guard !mayPrefixOrSelf cells noAnswer (.cover (at_ "x" [.field 0]) tid [] false) (.path (B "x"))
-- Controls: the anchor itself may be the consumed place, an element of a range
-- is at the level of the range's elements, and a parameter may start at them.
#guard mayPrefixOrSelf cells noAnswer (.cover (B "x") tid [] false) (.path (B "x"))
#guard mayPrefixOrSelf cells noAnswer
  (.cover (at_ "x" [.range "Range<u64>" 0 1, .index "Range<u64>" 0]) tid [] false) (.path (at_ "x" [.range "Range<u64>" 0 1]))
#guard mayPrefixOrSelf cells noAnswer
  (.cover ⟨.refParam "p", [.index "Range<u64>" 0]⟩ tid [] false) (.path ⟨.refParam "p", []⟩)
-- Controls: a sibling below the anchor may lie below the written place.
#guard mayProperPrefix cells noAnswer (.cover (B "x") tid [] false) (.path (at_ "x" [.field 0]))
#guard mayProperPrefix cells noAnswer (.cover (B "x") tid [] false) (.cover (B "x") (3, "other") [] false)

/-- `writeThroughCover` with `keep`, formed at `x` or at `x.1`, read after the
write through the cursor. -/
def cursorWrite (kept : RPlace T) (t : T) (read : RPlace T) : Lowered := { prog := [{
  locals := [("x", "Top", .own), ("again", "bool", .own), ("cur", "Slots<E>", .ref), ("keep", t, .ref)],
  nodes := [
    nd [.init "x" (.leaf (lit twoWindows))] [1],
    nd [.init "again" (.leaf (lit (bool true)))] [2],
    nd [.formRef "cur" (at_ "x" [.field 0]), .formRef "keep" kept] [3],
    nd [.branch (B "again")] [4, 7],
    nd [.assign (via "cur") (.leaf (lit (empty 1))), .scopeExit []] [5],
    nd [.formRef "cur" (at_ "x" [.field 1])] [6],
    nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
    nd [.read read] [8],
    nd [.scopeExit [["x", "again", "cur", "keep"]]] [9],
    nd [retStatus 0] []] }] }

#eval expectEq "a write through the cursor keeps a reference to the root"
  (rejectionsOf (cursorWrite (B "x") "Top" (via "keep" [.field 0, .measure Layout.len]))) []
#eval expectEq "a write through the cursor ends a reference below the anchor"
  ((rejectionsOf (cursorWrite (at_ "x" [.field 0]) "Slots<E>" (via "keep" [.measure Layout.len]))).isEmpty) false

/-! ## A loop header holds one description of each root [REF-1] -/

def entered : Holder T := { name := "cur", targets :=
  [.cover (at_ "e" [.field 0]) (1, "cur") [] false, .cover (at_ "e" [.field 1]) (2, "cur") [] false] }

/-- What a loop header takes of a variable its loop may rebind. -/
def seeded (ls : List (Loc T)) : List (Loc T) :=
  ((({ entered with targets := ls } : Holder T).atHeader 3 ["cur"]).joinEntering 3 ["cur"]).targets

#guard seeded entered.targets == [.cover (B "e") tid [] false]
#guard seeded [.cover (at_ "e" [.field 0]) (1, "cur") [] false, .path (at_ "e" [.field 1])] == [.cover (B "e") tid [] false]
#guard seeded [.path (at_ "e" [.field 1]), .cover (at_ "e" [.field 0]) (1, "cur") [] false] == [.cover (B "e") tid [] false]
-- Two shapes of one root become its cover too.
#guard seeded [.path (at_ "e" [.field 0]), .path (at_ "e" [.field 1])] == [.cover (B "e") tid [] false]
-- Paths that differ only in a captured value have one shape, and a cover's
-- prefix keeps a step whose captured values differ.
def anyElement : StepR T := .index "Slots<E>" (.header 3 "cur" (.binding "e") [.index] 0)
#guard seeded [.path (at_ "e" [.index "Slots<E>" 5]), .path (at_ "e" [.index "Slots<E>" 6])] ==
  [.path (at_ "e" [anyElement])]
#guard seeded [.path (at_ "e" [.index "Slots<E>" 5, .field 0]), .path (at_ "e" [.index "Slots<E>" 6, .field 1])] ==
  [.cover (at_ "e" [anyElement]) tid [] false]
-- Controls: one shape stays a path, and each root keeps its own description.
#guard seeded [.path (at_ "e" [.field 0]), .path (at_ "f" [.field 1])] ==
  [.path (at_ "e" [.field 0]), .path (at_ "f" [.field 1])]
#guard (seeded [.cover (at_ "e" [.field 0]) (1, "cur") [] false, .cover (B "f") (2, "cur") [] false]).length == 2
-- So a write through the variable ends a reference into `e.2` [REF-2].
#guard (seeded entered.targets).any fun w => mayProperPrefix cells noAnswer w (.path (at_ "e" [.field 2]))

/-- What a loop header takes of the key sets such a variable depends on, one
delivered with each of the targets `m` and `n` [PRE-1]. -/
def seededSets (one other : Loc T) : List (Loc T) :=
  ((({ entered with targets := [], dependencies := [⟨.path (B "m"), one⟩, ⟨.path (B "n"), other⟩] } : Holder T).atHeader
    3 ["cur"]).joinKeySets 3 ["cur"]).dependencies.map (·.selector)

-- Two shapes of one root become its cover for both targets.
#guard seededSets (.path (at_ "e" [.field 0])) (.path (at_ "e" [.field 1])) ==
  [.cover (B "e") (3, "$keyscur") [] false, .cover (B "e") (3, "$keyscur") [] false]
-- Controls: one shape stays a path, and each root keeps its own description.
#guard seededSets (.path (at_ "e" [.field 0])) (.path (at_ "e" [.field 0])) ==
  [.path (at_ "e" [.field 0]), .path (at_ "e" [.field 0])]
#guard seededSets (.path (at_ "e" [.field 0])) (.path (at_ "f" [.field 1])) ==
  [.path (at_ "e" [.field 0]), .path (at_ "f" [.field 1])]

/-- What the loop header of `cursorWrite`'s body holds of `cur` where each of
two entering edges delivers one of `entered`'s covers. -/
def enteredByTwo : Option (List (List (Loc T))) :=
  (cursorWrite (B "x") "Top" (via "keep")).prog.head?.map fun b =>
    let c : Ctx T := { tc := cells, pr := fun _ => noAnswer, body := b, node := 3, counted := countedAt b 3 }
    let edge := fun l => ({ holders := [{ entered with targets := [l] }] } : AState T)
    (passInput c (entered.targets.map edge) []).1.holders.map (·.targets)

#guard enteredByTwo == some [[.cover (B "e") tid [] false]]

/-! ## A statement binding rebound in its block [REF-1, SHARE-2] -/

/-- The block rebinds the binding `v` itself. -/
def reboundBinding : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("n", "u64", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "n" (.leaf (lit (u 0)))] [2],
      nd [.atomicBegin "v" (B "h") []] [3],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [4],
      nd [.formRef "v" (B "n")] [5],
      nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [6],
      nd [.atomicEnd "v"] [7],
      nd [.scopeExit [["v"]]] [8],
      nd [.scopeExit [["h", "n"]]] [9],
      nd [retStatus 0] []] }] }

/-- The statement keeps a binding of its own, and `v` is a reference variable
formed at the block's start. -/
def reboundAlias : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("n", "u64", .own), ("$state v", "u64", .ref), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "n" (.leaf (lit (u 0)))] [2],
      nd [.atomicBegin "$state v" (B "h") []] [3],
      nd [.formRef "v" (via "$state v")] [4],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [5],
      nd [.formRef "v" (B "n")] [6],
      nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [7],
      nd [.atomicEnd "$state v"] [8],
      nd [.scopeExit [["$state v", "v"]]] [9],
      nd [.scopeExit [["h", "n"]]] [10],
      nd [retStatus 0] []] }] }

#eval expectEq "a statement's own binding rebound in its block"
  (programFormed cells reboundBinding.pr reboundBinding.prog) false
#eval expectEq "a rebound reference variable formed from the binding"
  (accepted cells reboundAlias.pr reboundAlias.prog &&
    programFormed cells reboundAlias.pr reboundAlias.prog && callsTyped cells reboundAlias.prog) true
#eval expectNone "a run of the rebound reference variable" (walksClean "rebound alias" reboundAlias)

/-! ## A reference parameter beside the state a statement opens [OWN-7, WAIT-1]

Node 1 of `f` writes the state whole, and node 2 passes on `q`, which the row
of `f` does not name, to a function with an empty row. `kept` also forms a
reference below the binding before the write and reads it after. -/

def stateWrittenWhole (answered kept : Bool) : Lowered := {
  prog := [
    { locals := [("h", "Shared<Outer>", .own), ("n", "u64", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.init "n" (.leaf (lit (u 0)))] [2],
        nd [.call 1 [.ref (B "h"), .ref (B "n")] [] none false] [3],
        nd [.scopeExit [["h", "n"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Shared<Outer>", .ref), ("q", "u64", .ref)],
      locals := [("v", "Outer", .ref), ("r", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.atomicBegin "v" (via "p") []] [1],
        nd ((if kept then [.formRef "r" (via "v" [.field 1])] else []) ++
          [.assign (via "v") (.leaf (lit (strct [strct [u 3], u 4]))), .scopeExit []]) [2],
        nd (if kept then [.read (via "r")] else [.call 2 [.ref (via "q")] [] none false]) [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v", "r"]]] [5],
        nd [retUnit] []] },
    { params := [("r", "u64", .ref)], nodes := [nd [retUnit] []] }],
  facts := if answered then
      apartBoth 1 ⟨.refParam "p", []⟩ ⟨.state "v", []⟩ ++ apartBoth 1 ⟨.refParam "q", []⟩ ⟨.state "v", []⟩
    else [] }

#eval expectEq "without the answer the whole write ends the parameter"
  ((rejectionsOf (stateWrittenWhole false false)).isEmpty) false
#eval expectEq "a parameter the row does not name outlives a whole write of the opened state"
  (rejectionsOf (stateWrittenWhole true false)) []
#eval expectNone "a run of the whole write beside the parameter"
  (walksClean "state written whole" (stateWrittenWhole true false))
#eval expectEq "the whole write ends a reference below the binding"
  (rejectionsOf (stateWrittenWhole true true)) ["REF-2 at node 2"]

/-- The step's own stores, and the same with `q` passed the opened state: the
state check of the step and the answer the judgment takes. -/
def parameterAtState : Option (List Bool) := do
  let l := stateWrittenWhole true false
  let (m, f, .ok s _ _) ← stepAt l (1, 1) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 1
  let .ref opened ← m.store.root? (.binding f.act "v") | none
  let passed := fun (st : Store) => st.setRoot (.binding f.act (entryName "q")) (some (.ref opened))
  let holds := fun (st : Store) =>
    (Query.apart (Ty := T) ⟨.refParam "q", []⟩ ⟨.state "v", []⟩).holds cells (valOf [] f.act) st f.act
  return [atomicSources c m.store s f.act a node true, holds m.store,
    atomicSources c (passed m.store) (passed s) f.act a node true, holds (passed m.store)]

#eval expectEq "a parameter that names the opened state fails the check and the answer"
  parameterAtState (some [true, true, false, false])

/-! ## A row at operands of one value gives its value [OP-17] -/

/-- Whether the facts a row publishes at operands of one value each hold of
the result `z`, of the first operand's type or of `res`, and of neither
neighbour of it. -/
def exactAt (o : Op) (row : ScalarRow) (vs : List (IntTy × Int)) (z : Int) (targs : List Ty := [])
    (res : Option IntTy := none) : Bool :=
  let t := (res <|> vs.head?.map (·.1)).getD .i32
  let tys := vs.map (·.1.ty)
  let facts := row.stepFacts o { tys := tys, targs := targs, itvs := vs.map fun v => some (Itv.single v.2) }
  let hold := fun r => facts.all fun f =>
    OpFactTesting.holds 33 f (appEnv tys (vs.map fun v => v.1.val v.2) t.ty (t.val r))
  hold z && !hold (z - 1) && !hold (z + 1)

#eval expectEq "control: +wrap without an overflow" (exactAt .addWrap rowAddWrap [(.i32, 2), (.i32, 1)] 3) true
#eval expectEq "+wrap at an overflow" (exactAt .addWrap rowAddWrap [(.i32, 2147483647), (.i32, 1)] (-2147483648)) true
#eval expectEq "ishl.wrap at an overflow" (exactAt .ishlWrap rowIshlWrap [(.i32, 1073741824), (.u32, 1)] (-2147483648)) true
#eval expectEq "irotl" (exactAt .irotl rowIrot [(.i32, 1), (.u32, 1)] 2) true
#eval expectEq "irotr" (exactAt .irotr rowIrot [(.i32, 1), (.u32, 1)] (-2147483648)) true
#eval expectEq "cvt.wrap" (exactAt .cvtWrap rowCvtWrap [(.i32, 200)] (-56) [IntTy.i32.ty, IntTy.i8.ty] (some .i8)) true
#eval expectEq "ibswap" (exactAt .ibswap rowIbswap [(.i32, 1)] 16777216) true
#eval expectEq "ixor" (exactAt .ixor rowIxor [(.i32, 5), (.i32, 1)] 4) true
#eval expectEq "%" (exactAt .rem rowRem [(.i32, 7), (.i32, 4)] 3) true
-- Controls: an operand of two values, or operands the row's domain excludes,
-- give no such fact.
#guard (rowAddWrap.singleFacts .addWrap { tys := [IntTy.i32.ty, IntTy.i32.ty], itvs := [some ⟨5, 5⟩, some ⟨1, 2⟩] }).isEmpty
#guard (rowRem.singleFacts .rem { tys := [IntTy.i32.ty, IntTy.i32.ty], itvs := [some ⟨7, 7⟩, some ⟨0, 0⟩] }).isEmpty

end OwnFixture.DraftReferenceGaps
