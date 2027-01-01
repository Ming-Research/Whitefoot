import Fixtures.ChapterSetting

/-!
# A clause about a row's result at a value the source computed [DER-1]

A `requires` clause says something of a row's result at each element of a
window, and the source reads an element, applies the row and asks of the result.
The obligation names the computed value alone. The reads behind its operands are
in the problem too, so the clause is instantiated at the element the source
read. The setting is the operation table's own, so what each row is said to give
is what it gives (`ChapterInput.rowValue`).

The first program is the conformance case
`der1-pos-a-clause-at-a-read-a-computed-operand-comes-down-to`, and the second
its control without the clause.
-/

namespace RowResultsTesting

open Kernel ChapterSettingCases

def f64 : Ty := .float 64
def floats : Ty := Ty.prelude "Slots" [f64]
def n (x : String) : Term := .name x
def elem (x : String) (i : Term) : Term := .index (n x) i
def rowOf (r : String) (args : List Term) : Term := .row r [] (args.foldr .cons .nil)
def zero : Term := .flt 64 0
/-- `fge(t, 0.0) is True`. -/
def atLeast (t : Term) : Rel := .isV (rowOf "fge" [t, zero]) false "True"
def all (lo hi : Int) (concl : Rel) (guards : List Rel := []) : Stated :=
  .range { name := "low", binders := [{ var := "k", lo := number lo, hi := number hi }], guards, concl := [concl] }
def four (x : String) : Stated := .rel (.cmp .eq (.measure (n x) "len") (number 4))

/-- The entry of a function of three windows of floats and one of integers, each
of four elements. -/
def entry (reqs : List Stated) : State σ :=
  stateAtEntry σ
    { fn := "shown", ctx := {},
      params := [("v", .owned floats, false), ("w", .owned floats, false), ("a", .owned (Ty.prelude "Slots" [Ty.u64]), false)],
      contract := { params := ["v", "w", "a"], result := "result", requires := [four "v", four "w", four "a"] ++ reqs,
                    ensures := [] } }

def readOne : List (Act σ) :=
  [.lit "i" (.int 64 false 1) (.owned Ty.u64), .read "one" "v" [.index "i"], .lit "zero" (.float 64 0) (.owned f64)]
def isTrue (x : String) (holds : String := "True") : Rel := .isV (n x) false holds

/-! ## One row -/

/-- `let one = v[1]; let made = fge(one, 0.0);`. -/
def made (reqs : List Stated) : State σ :=
  (entry reqs).applyAll (readOne ++ [.row "made" "fge" ["one", "zero"] (.owned Ty.bool)])

#guard derived (made [all 1 4 (atLeast (elem "v" (n "k")))]) (isTrue "made")
-- Without the clause, where the element lies outside its range, where it is of
-- another window, and where it says the other.
#guard !derived (made []) (isTrue "made")
#guard !derived (made [all 2 4 (atLeast (elem "v" (n "k")))]) (isTrue "made")
#guard !derived (made [all 1 4 (atLeast (elem "w" (n "k")))]) (isTrue "made")
#guard !derived (made [all 1 4 (.isV (rowOf "fge" [elem "v" (n "k"), zero]) true "True")]) (isTrue "made")
#guard derived (made [all 1 4 (.isV (rowOf "fge" [elem "v" (n "k"), zero]) true "True")]) (isTrue "made" "False")
-- Of another row, of the operands in the other order, and of another literal.
#guard !derived (made [all 1 4 (.isV (rowOf "fgt" [elem "v" (n "k"), zero]) false "True")]) (isTrue "made")
#guard !derived (made [all 1 4 (.isV (rowOf "fge" [zero, elem "v" (n "k")]) false "True")]) (isTrue "made")
#guard !derived (made [all 1 4 (.isV (rowOf "fge" [elem "v" (n "k"), .flt 64 1]) false "True")]) (isTrue "made")

/-! ## An element that changes

After `v[1] = new` a fresh result is of the new element, which the clause says
nothing of. What the clause said of the old result holds still [STATE-3]. -/

def changed : State σ :=
  (made [all 1 4 (atLeast (elem "v" (n "k")))]).applyAll
    [.read "new" "w" [.index "i"], .write "v" [.index "i"] (.value "new") "v1", .read "again" "v" [.index "i"],
     .row "after" "fge" ["again", "zero"] (.owned Ty.bool)]
#guard derived changed (isTrue "made")
#guard !derived changed (isTrue "after")
/-- A write of another element leaves the element, so the result is the old
one. -/
def beside : State σ :=
  (made [all 1 4 (atLeast (elem "v" (n "k")))]).applyAll
    [.read "new" "w" [.index "i"], .lit "j" (.int 64 false 2) (.owned Ty.u64), .write "v" [.index "j"] (.value "new") "v1",
     .read "again" "v" [.index "i"], .row "after" "fge" ["again", "zero"] (.owned Ty.bool)]
#guard derived beside (isTrue "after")

/-! ## An operand that a row computed -/

/-- `let size = fabs(one); let made = fge(size, 0.0);`. -/
def nested (reqs : List Stated) : State σ :=
  (entry reqs).applyAll (readOne ++ [.row "size" "fabs" ["one"] (.owned f64), .row "made" "fge" ["size", "zero"] (.owned Ty.bool)])
def sizeOf (x : String) : Term := rowOf "fabs" [elem x (n "k")]
#guard derived (nested [all 1 4 (atLeast (sizeOf "v"))]) (isTrue "made")
#guard !derived (nested []) (isTrue "made")
#guard !derived (nested [all 1 4 (atLeast (sizeOf "w"))]) (isTrue "made")
#guard !derived (nested [all 1 4 (atLeast (elem "v" (n "k")))]) (isTrue "made")
#guard !derived (nested [all 1 4 (atLeast (rowOf "fneg" [elem "v" (n "k")]))]) (isTrue "made")

/-! ## Two rounds of instances

The first clause leads from `a[0]` to a result of `v[0]`, and the second says
that result. A third clause in between asks for one round more than DER-1
makes. -/

def small : Rel := .cmp .le (elem "a" (n "k")) (number 4)
def first (reqs : List Stated) (more : List (Act σ) := []) : State σ :=
  (entry (all 0 1 small [atLeast (elem "v" (n "k"))] :: reqs)).applyAll
    ([.lit "i" (.int 64 false 0) (.owned Ty.u64), .read "x" "a" [.index "i"]] ++ more)
def goal : Rel := .cmp .le (n "x") (number 4)
def between : Stated := all 0 1 (atLeast (elem "v" (n "k"))) [atLeast (elem "w" (n "k"))]
#guard derived (first [all 0 1 (atLeast (elem "v" (n "k")))]) goal
#guard !derived (first []) goal
#guard !derived (first [all 0 1 (atLeast (elem "w" (n "k")))]) goal
#guard !derived (first [between, all 0 1 (atLeast (elem "w" (n "k")))]) goal
-- Where the obligation reads `v[0]` itself, the first round has the clause in between.
#guard derived (first [between, all 0 1 (atLeast (elem "w" (n "k")))] [.read "y" "v" [.index "i"]])
  (.truth2 .band goal (atLeast (n "y")))

end RowResultsTesting
