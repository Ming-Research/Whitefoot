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
/-- Bind the value node as a local before asking a source relation about it.
The read map resolves variable names through the roots of the state. -/
def localValue (x : String) : Act σ := .declare x x x (x ++ " version")

def isTrue (x : String) (holds : String := "True") : Rel := .isV (n x) false holds

open ObligationProblem

/-- Inspect the problem before the derivation. A result read must be linked
to its application even if the requested relation names only the local. -/
def translated (st : State σ) (g : Rel) : Option (Env σ × Der.Problem) := do
  let c ← prepareClauses st [] [] (.rel g)
  let E := envOf c.state c.typed c.made c.state.facts [] false c.goal
  let p ← problemOf c.state c.typed [] false c.goal [] c.made
  return (E, p)

def linked (E : Env σ) (x : String) : Bool :=
  E.reached.any fun m => m.name == x && (rowTr E m).toOption.any fun ls => !ls.isEmpty

/-! ## One row -/

/-- `let one = v[1]; let made = fge(one, 0.0);`. -/
def made (reqs : List Stated) : State σ :=
  (entry reqs).applyAll (readOne ++ [.row "made" "fge" ["one", "zero"] (.owned Ty.bool), localValue "made"])

def compared := translated (made [all 1 4 (atLeast (elem "v" (n "k")))]) (isTrue "made")
#guard compared.any fun (E, _) => E.typed.contains "one" && E.typed.contains "zero"
#guard compared.any fun (_, p) => p.schemas.length == 1 && p.rows.length == 1
#guard compared.any fun (E, _) => linked E "made"
#guard compared.any fun (_, p) => !(Der.complete p .negated).1.formed.isEmpty
#guard derived (made [all 1 4 (atLeast (elem "v" (n "k")))]) (isTrue "made")
-- Without the clause, where the element lies outside its range, where it is of
-- another window, and where it says the other.
#guard (made []).WellFormed && derived (made []) (.truth2 .bor (isTrue "made") (isTrue "made" "False"))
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
     .row "after" "fge" ["again", "zero"] (.owned Ty.bool), localValue "after"]
#guard derived changed (isTrue "made")
#guard !derived changed (isTrue "after")
/-- A write of another element leaves the element, so the result is the old
one. -/
def beside : State σ :=
  (made [all 1 4 (atLeast (elem "v" (n "k")))]).applyAll
    [.read "new" "w" [.index "i"], .lit "j" (.int 64 false 2) (.owned Ty.u64), .write "v" [.index "j"] (.value "new") "v1",
     .read "again" "v" [.index "i"], .row "after" "fge" ["again", "zero"] (.owned Ty.bool), localValue "after"]
#guard derived beside (isTrue "after")

/-! ## An operand that a row computed -/

/-- `let size = fabs(one); let made = fge(size, 0.0);`. -/
def nested (reqs : List Stated) : State σ :=
  (entry reqs).applyAll (readOne ++ [.row "size" "fabs" ["one"] (.owned f64), .row "made" "fge" ["size", "zero"] (.owned Ty.bool), localValue "made"])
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
    ([.lit "i" (.int 64 false 0) (.owned Ty.u64), .read "x" "a" [.index "i"], localValue "x"] ++ more)
def goal : Rel := .cmp .le (n "x") (number 4)
def between : Stated := all 0 1 (atLeast (elem "v" (n "k"))) [atLeast (elem "w" (n "k"))]
/-- The length reads request the windows' types without selecting any
element. Only the application in the first instance can select v[0]. -/
def withWindows (g : Rel) : Rel :=
  .truth2 .band g (.truth2 .band (.cmp .eq (.measure (n "v") "len") (number 4))
    (.cmp .eq (.measure (n "w") "len") (number 4)))

def two := first [all 0 1 (atLeast (elem "v" (n "k")))]
def three := first [between, all 0 1 (atLeast (elem "w" (n "k")))]
def seeded := first [between, all 0 1 (atLeast (elem "w" (n "k")))]
  [.read "y" "v" [.index "i"], localValue "y"]

#guard derived two (withWindows goal)
#guard !derived three (withWindows goal)
#guard derived seeded (withWindows (.truth2 .band goal (atLeast (n "y"))))

/-- Count selected schemas independently of the verdict. -/
def selected (st : State σ) (g : Rel) : Option (List Nat × List Nat) := do
  let (_, p) ← translated st g
  let (init, schemas) := Der.St.init p .negated
  let opened := Der.openAll p init
  let one := (Der.instRound schemas opened (p.storage opened.reads) opened.allLits).1
  return (one.formed.map (·.1), (Der.complete p .negated).1.formed.map (·.1))
#guard selected two goal == some ([0], [0, 1])
#guard selected three goal == some ([0], [0, 1])
#guard selected seeded (.truth2 .band goal (atLeast (n "y"))) == some ([0, 1], [0, 1, 2])
#guard selected two (withWindows goal) == some ([0], [0, 1])
#guard selected three (withWindows goal) == some ([0], [0, 1])
#guard selected seeded (withWindows (.truth2 .band goal (atLeast (n "y")))) == some ([0, 1], [0, 1, 2])

#guard derived (first [all 0 1 (atLeast (elem "v" (n "k")))]) goal
#guard !derived (first []) goal
#guard !derived (first [all 0 1 (atLeast (elem "w" (n "k")))]) goal
#guard !derived (first [between, all 0 1 (atLeast (elem "w" (n "k")))]) goal
-- Where the obligation reads `v[0]` itself, the first round has the clause in between.
#guard derived (first [between, all 0 1 (atLeast (elem "w" (n "k")))] [.read "y" "v" [.index "i"], localValue "y"])
  (.truth2 .band goal (atLeast (n "y")))

/-! ## A result of an operand read again

Reads of one field on both sides of a step that leaves it are one value, and so
are the results of one row at the two [STATE-3]. The state keeps both names,
since a join finds a part by its version [STATE-4], and the problem compares the
results at their operands. What `ixor` gives has no other fact. -/

namespace Again

def u16 : Ty := .int 16 false
/-- The type of `p.head`. -/
def headT : Ty := Ty.prelude "Array" [Ty.u8] [.lit 2]
/-- `let x = p.tail; let first = ixor(x, k); ...; let y = p.tail; let last = ...`, with the step `between`. -/
def start : State σ := (stateAtEntry σ
    { fn := "shown", ctx := {}, params := [("p", .owned pairT, false), ("h", .owned headT, false), ("z", .owned u16, false)],
      contract := { params := ["p", "h", "z"], result := "result", requires := [], ensures := [] } }).applyAll
  [.lit "k" (.int 16 false 7) (.owned u16), .read "vh" "h" [], .read "vz" "z" [], .form "rp" "p" [] (.ref (.one pairT)) none,
   .read "x" "p" [.field "tail"]]
def twice (r : String) (first last : List String) (between : State σ → State σ) : State σ :=
  (between (start.applyAll [.row "first" r first (.owned u16), localValue "first"])).applyAll
    [.read "y" "p" [.field "tail"], .row "last" r last (.owned u16), localValue "last"]
def put (field v : String) (st : State σ) : State σ := st.applyAll [.write "p" [.field field] (.value v) "p1"]
/-- A call that writes the field of `p`, through a reference to `p`. -/
def called (field : String) (st : State σ) : State σ :=
  let p0 := (st.rootVer "p").getD ""
  (st.addNode "p1" (.ver (.region p0 p0 ⟨"p", "rp", none, []⟩ { path := [.field field] })) (.owned pairT)).setRoot "p" "p1"
def same : Rel := .cmp .eq (n "first") (n "last")

def repeated := translated (twice "ixor" ["x", "k"] ["y", "k"] (put "head" "vh")) same
#guard repeated.any fun (E, _) => E.typed.contains "x" && E.typed.contains "y"
#guard repeated.any fun (E, _) => linked E "first" && linked E "last"
#guard repeated.any fun (_, p) => p.rows.length == 1 && decide p.WellFormed
#guard [put "head" "vh", called "head"].all fun step =>
  let st := twice "ixor" ["x", "k"] ["y", "k"] step
  st.canon "x" != st.canon "y" && st.oneValue 9 "x" "y" &&
    st.oneValue 9 "first" "last" && derived st same
-- The measured field has the same identity across a sibling write,
-- including a call whose effect names that sibling.
def measured (step : State σ → State σ) : State σ :=
  (step (start.applyAll [.read "oldHead" "p" [.field "head"]])).applyAll
    [.read "newHead" "p" [.field "head"]]
#guard [put "tail" "vz", called "tail"].all fun step =>
  (measured step).WellFormed && (measured step).oneValue 9 "oldHead" "newHead"
#guard [put "head" "vh", called "head"].all fun step =>
  (measured step).WellFormed && !(measured step).oneValue 9 "oldHead" "newHead"
-- A step that may change the field, another row's operand and another order.
#guard [put "tail" "vz", called "tail"].all fun step =>
  let st := twice "ixor" ["x", "k"] ["y", "k"] step
  st.WellFormed && !st.oneValue 9 "x" "y" && !derived st same
#guard !derived (twice "ixor" ["x", "k"] ["y", "vz"] (put "head" "vh")) same
#guard !derived (twice "ixor" ["x", "k"] ["k", "y"] (put "head" "vh")) same
-- The exact product's operands stand in either order.
#guard derived (twice "*" ["x", "vz"] ["y", "vz"] (put "head" "vh")) same
#guard derived (twice "*" ["x", "vz"] ["vz", "y"] (put "head" "vh")) same
#guard !derived (twice "*" ["x", "vz"] ["vz", "y"] (put "tail" "vz")) same

/-! A join finds the bound of a field and the length of a window under the
version each input leaves, where an arm writes beside them [STATE-4]. -/

/-- `if z < 9 { set p.f = v; }`, or a write of an element of `h`. -/
def forked (reqs : List Stated) (arm : Act σ) : State σ :=
  let st := (stateAtEntry σ
    { fn := "shown", ctx := {}, params := [("p", .owned pairT, false), ("h", .owned headT, false), ("z", .owned u16, false),
        ("a", .owned (Ty.prelude "Slots" [Ty.u64]), false)],
      contract := { params := ["p", "h", "z", "a"], result := "result", requires := reqs, ensures := [] } }).applyAll
    [.lit "nine" (.int 16 false 9) (.owned u16), .read "vh" "h" [], .read "vz" "z" [], .read "x" "p" [.field "tail"],
     .lit "i" (.int 64 false 1) (.owned Ty.u64), .lit "six" (.int 64 false 6) (.owned Ty.u64),
     .row "small" "<" ["vz", "nine"] (.owned Ty.bool)]
  join σ "if" st [st.applyAll [.branch "small" true "if", arm], st.applyAll [.branch "small" false "if"]]
def tail : Term := .field (n "p") "tail"
def bounded : Stated := .rel (.cmp .le tail (number 5))
#guard derived (forked [bounded] (.write "p" [.field "head"] (.value "vh") "p1")) (.cmp .le tail (number 5))
#guard !derived (forked [bounded] (.write "p" [.field "tail"] (.value "vz") "p1")) (.cmp .le tail (number 5))
#guard derived (forked [four "a"] (.write "a" [.index "i"] (.value "six") "a1")) (.cmp .eq (.measure (n "a") "len") (number 4))
#guard !derived (forked [four "a"] (.write "a" [.index "i"] (.value "six") "a1")) (.cmp .eq (.measure (n "a") "len") (number 5))

end Again

end RowResultsTesting

namespace RowResultsTesting
open Kernel ChapterSettingCases

/-! OP-17 uses the operand's type as well as its value. In particular the
bits of 0.5 do not denote an integer that can be converted exactly. -/
def converts (x : Term) : Rel := .bare (.row "cvt.defined" ["f64", "i32"] (.cons x .nil))
def half : Term := .flt 64 0x3fe0000000000000
def bound : Rel := .cmp .le (elem "a" (number 0)) (number 4)
def givenConversion (x : Term) : State σ :=
  entry [.rel (.truth2 .bor (.truth1 .bnot (converts x)) bound)]

#guard derived (entry []) (converts zero)
#guard derived (entry []) (.truth1 .bnot (converts half))
#guard derived (givenConversion zero) bound
#guard !derived (givenConversion half) bound
#guard !derived (entry []) (converts (elem "v" (number 0)))
#guard !derived (entry []) (.truth1 .bnot (converts (elem "v" (number 0))))
#guard derived (entry [all 0 1 (converts (elem "v" (n "k")))]) (converts (elem "v" (number 0)))

/-! DER-1 reaches the read behind an integer application in a comparison. -/
def swappedUnder (lo : Int) (clause : Term → Rel) : State σ :=
  (entry [all lo 4 (clause (rowOf "ibswap" [elem "a" (n "k")]))]).applyAll
    [.lit "idx" (.int 64 false 1) (.owned Ty.u64), .read "word" "a" [.index "idx"],
     .row "swapped" "ibswap" ["word"] (.owned Ty.u64), localValue "swapped"]

def swapped (lo : Int) := swappedUnder lo fun t => .cmp .le t (number 4)

#guard (swapped 1).WellFormed
#guard derived (swapped 1) (.cmp .le (n "swapped") (number 4))
#guard !derived (swapped 1) (.cmp .le (n "swapped") (number 3))
#guard !derived (swapped 2) (.cmp .le (n "swapped") (number 4))

/-- REL-2 permits a computed value inside an affine expression on either
side. The selected tuple supplies exactly the same bound in each case. -/
def affineBound (clause : Term → Rel) : Bool :=
  let inside := swappedUnder 1 clause
  let outside := swappedUnder 2 clause
  let goal := fun z => Rel.cmp .le (n "swapped") (number z)
  inside.WellFormed && outside.WellFormed && derived inside (goal 4) &&
    !derived inside (goal 3) && !derived outside (goal 4)

#guard affineBound fun t => .cmp .le (.add t (number 1)) (number 5)
#guard affineBound fun t => .cmp .le (number 1) (.sub (number 5) t)
#guard affineBound fun t => .cmp .le (.mul (number 2) (.add (number 1) t)) (number 10)
#guard affineBound fun t => .cmp .le (.sub (.mul t (number 2)) (number 1)) (number 7)

/-! STATE-3. Both effect entries select in the incoming Pair. Its head is
an array of two bytes. A later entry must not discard the first one's path. -/
namespace FieldEffect

def cell (i : Int) : Term := .index (.field (n "p") "head") (number i)
def kept : Rel := .cmp .eq (cell 1) (.lit 8 false 5)
def before : State σ := (stateAtEntry σ
    { fn := "shown", ctx := {}, params := [("p", .owned pairT, false)],
      contract := { params := ["p"], result := "result", requires := [.rel kept], ensures := [] } }).applyAll
  [.lit "i" (.int 64 false 0) (.owned Ty.u64), .lit "j" (.int 64 false 1) (.owned Ty.u64),
   .form "rp" "p" [] (.ref (.one pairT)) none]

def writeAt (st : State σ) (name idx : String) : State σ :=
  let old := (st.rootVer "p").getD ""
  let base := (before.rootVer "p").getD ""
  (st.addNode name (.ver (.region old base ⟨"p", "rp", none, []⟩
    { path := [.field "head", .index idx] })) (.owned pairT)).setRoot "p" name

def once := writeAt before "p1" "i"
#guard derived before kept
#guard once.WellFormed
#guard derived once kept
#guard derived (writeAt once "p2" "i") kept
#guard !derived (writeAt once "p2" "j") kept
#guard !derived (writeAt (writeAt before "p1" "j") "p2" "i") kept

end FieldEffect
end RowResultsTesting

namespace RowResultsTesting
open Kernel ChapterSettingCases ObligationProblem

/-- Two chains of results, each using the preceding result twice. Comparing
the tips should visit just one distinct pair at each depth. -/
def twins : Nat → State σ × String × String
  | 0 => ((entry []).applyAll readOne, "one", "zero")
  | k + 1 =>
    let (st, x, y) := twins k
    let a := "left" ++ toString k
    let b := "right" ++ toString k
    (st.applyAll [.row a "fadd.strict" [x, x] (.owned f64),
      .row b "fadd.strict" [y, y] (.owned f64)], a, b)

def comparedPairs (k : Nat) : ComparedOperands :=
  let (st, a, b) := twins k
  let E : Env σ := { st, typed := [] }
  E.compareOperands st.nodes.length a b []

#guard (let (st, a, _) := twins 20
        let E : Env σ := { st, typed := [], relationSize := 31 }
        match E.operandTerm a with
        | .name x => x == a
        | t => decide (t.size ≤ 31))
#guard (comparedPairs 16).length == 17
#guard (comparedPairs 16).all fun p => !p.2

end RowResultsTesting
