import Fixtures.OwnershipAtomicTesting
import Fixtures.OwnershipCounterexamples
import Fixtures.OpFactTesting

/-!
# What the draft gives a write through a loop's cursor, a loop entered with
# two covers of one root, a rebound statement binding and a row at single values

Each check states what a sentence of `spec/next/kernel-spec.md` gives.
-/

namespace OwnFixture.DraftReferenceGaps

open Kernel OwnFixture OwnCounter

def noAnswer : Query T → Bool := fun _ => false
def tid : Nat × String := (3, "cur")

/-! ## A write at or below a cover's anchor keeps a reference at or above it [REF-2] -/

#guard !mayProperPrefix cells noAnswer (.cover (B "x") tid []) (.path (B "x"))
#guard !mayProperPrefix cells noAnswer (.cover ⟨.state "s", []⟩ tid []) (.path ⟨.state "s", []⟩)
#guard !mayProperPrefix cells noAnswer (.cover (at_ "x" [.field 0]) tid []) (.path (B "x"))
-- Controls: a sibling below the anchor may lie below the written place.
#guard mayProperPrefix cells noAnswer (.cover (B "x") tid []) (.path (at_ "x" [.field 0]))
#guard mayProperPrefix cells noAnswer (.cover (B "x") tid []) (.cover (B "x") (3, "other") [])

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
  [.cover (at_ "e" [.field 0]) (1, "cur") [], .cover (at_ "e" [.field 1]) (2, "cur") []] }

/-- What a loop header takes of a variable its loop may rebind. -/
def seeded (ls : List (Loc T)) : List (Loc T) := (({ entered with targets := ls } : Holder T).atHeader 3 ["cur"]).targets

#guard seeded entered.targets == [.cover (B "e") tid []]
#guard seeded [.cover (at_ "e" [.field 0]) (1, "cur") [], .path (at_ "e" [.field 1])] == [.cover (B "e") tid []]
#guard seeded [.path (at_ "e" [.field 1]), .cover (at_ "e" [.field 0]) (1, "cur") []] == [.cover (B "e") tid []]
-- Controls: shapes alone stay a set, and each root keeps its own description.
#guard (seeded [.path (at_ "e" [.field 0]), .path (at_ "e" [.field 1])]).length == 2
#guard (seeded [.cover (at_ "e" [.field 0]) (1, "cur") [], .cover (B "f") (2, "cur") []]).length == 2
-- So a write through the variable ends a reference into `e.2` [REF-2].
#guard (seeded entered.targets).any fun w => mayProperPrefix cells noAnswer w (.path (at_ "e" [.field 2]))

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

#eval expectEq "a rebound binding is formed" (programFormed cells reboundBinding.pr reboundBinding.prog) true
#eval expectNone "a rebound binding, through a reference variable of its own"
  (walksClean "rebound alias" reboundAlias)

/-! ## A row at operands of one value gives its value [OP-17] -/

/-- Whether the facts a row publishes at operands of one value each hold of
the result `z` and of neither neighbour of it. -/
def exactAt (o : Op) (row : ScalarRow) (vs : List (IntTy × Int)) (z : Int) : Bool :=
  let t := (vs.head?.map (·.1)).getD .i32
  let tys := vs.map (·.1.ty)
  let facts := row.facts o { tys := tys, itvs := vs.map fun v => some (Itv.single v.2) }
  let hold := fun r => facts.all fun f =>
    OpFactTesting.holds 33 f (appEnv tys (vs.map fun v => v.1.val v.2) t.ty (t.val r))
  hold z && !hold (z - 1) && !hold (z + 1)

#eval expectEq "control: +wrap without an overflow" (exactAt .addWrap rowAddWrap [(.i32, 2), (.i32, 1)] 3) true
#eval expectEq "+wrap at an overflow" (exactAt .addWrap rowAddWrap [(.i32, 2147483647), (.i32, 1)] (-2147483648)) true
#eval expectEq "ishl.wrap at an overflow" (exactAt .ishlWrap rowIshlWrap [(.i32, 1073741824), (.u32, 1)] (-2147483648)) true
#eval expectEq "irotl" (exactAt .irotl rowIrot [(.i32, 1), (.u32, 1)] 2) true
#eval expectEq "ibswap" (exactAt .ibswap rowIbswap [(.i32, 1)] 16777216) true
#eval expectEq "ixor" (exactAt .ixor rowIxor [(.i32, 5), (.i32, 1)] 4) true
#eval expectEq "%" (exactAt .rem rowRem [(.i32, 7), (.i32, 4)] 3) true

end OwnFixture.DraftReferenceGaps
