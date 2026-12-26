import Fixtures.ViewsAgree
import Whitefoot.SecondCaseBodies

/-!
# More programs the views agree on

Each program holds a form `Fixtures/ViewsAgree.lean` has none of: a whole
program with counted loops, a copied element beside a written one, a
reference a loop carries, a reference to a measure passed and carried by a
loop, a named constant passed to be read, and two fields of one binding
written through two parameters.
-/

namespace ViewsFixture

open Kernel OwnFixture
open Probe.Calls (Clause ent)

/-! ## The second whole program

`main` fills an array through `fill`, sums it through `total` and tests the
sum (`Whitefoot/SecondCaseBodies.lean`). The states answer as part L8's do. -/

def secondCase : Both where
  low := { prog := secondCaseProg }
  prog := [
    fn 0 (bnd [] []) [
      step 1, (callTo 1 [.ref [own SecondCaseBody.valuesM], litArg, litArg], [2], []),
      (callTo 2 [.ref [own SecondCaseBody.valuesM]] 1, [3], []), step 4, (.other, [5, 7], []), step 6, done, step 8,
      done],
    fn 1 (bnd [refP "values" "Array<u64>", valP "count" "u64", valP "base" "u64"] [ent .writes "values" []]) [
      step 1, (.other, [2, 6], []), step 3, step 4 [wr (par "values" [.index "i"])], step 5, step 1, step 7, done],
    fn 2 (bnd [refP "values" "Array<u64>"] [ent .reads "values" []] ["u64"]) [
      step 1, step 2, (.other, [3, 7], []), step 4 [rd (par "values" [.index "n"])], step 5, step 6, step 2, step 8,
      gives "u64"]]
  nodes := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8]]
  tc := secondCaseCells
  answers := secondCasePr

/-! ## A copied element beside a written one -/

/-- `f(v: &a, x: a[1], i: 0)`, whose row is `writes(v[i])` and whose body is
`v[i] = x`. The element is read before the callee runs. -/
def copiedElement : Both where
  low := { prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "a"), .own (bare (at_ "a" [.index "Array<u64>" (.at 104)])), .own (lit (u 0))] [B "a"]
          [] false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
      { params := [("v", "Array<u64>", .ref), ("x", "u64", .own), ("i", "u64", .own)],
        row := [rowWrites "v"], syms := [(.at 100, "i")],
        nodes := [
          nd [.assign (via "v" [.index "Array<u64>" (.at 100)]) (.leaf (bare (B "x")))] [1],
          nd [.scopeExit [["x", "i"]]] [2],
          nd [retUnit] []] }],
           facts := [(0, .ltLen (.at 104) (B "a")), (0, .ne (.at 103) (.at 104)), (1, .ltLen (.at 100) (via "v"))] }
  prog := [
    fn 0 (bnd [] []) [step 1,
      (callTo 1 [.ref [own "a"], copyArg (own "a" [.index "one"]), litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "v" "Array<u64>", valP "x" "u64", valP "i" "u64"] [ent .writes "v" [.index "i"]])
      [step 1 [wr (par "v" [.index "i"])], step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/-! ## A reference a loop carries -/

/-- `walk(t: &OuterPair)`: `cur` starts at `t^.0`, the loop moves it to
`t^.1`, and after the loop `cur^.1 = 7` and `clear(cur^.0)` write below the
place it then names, which the loop head knows only to lie below `t^`. -/
def carried : Both where
  low := { prog := [{
      locals := [("t", "OuterPair", .own)],
      nodes := [
        nd [.init "t" (.leaf (lit (strct [strct [strct [u 1], u 2], strct [strct [u 3], u 4]])))] [1],
        nd [.call 1 [.ref (B "t")] [B "t"] [] false] [2],
        nd [.scopeExit [["t"]]] [3],
        nd [retStatus 0] []] },
      { params := [("t", "OuterPair", .ref)], row := [rowWrites "t"],
        locals := [("more", "bool", .own), ("cur", "Outer", .ref)],
        nodes := [
          nd [.init "more" (.leaf (lit (bool true)))] [1],
          nd [.formRef "cur" (via "t" [.field 0])] [2],
          nd [.branch (B "more")] [3, 5],
          nd [.formRef "cur" (via "t" [.field 1])] [4],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
          nd [.assign (via "cur" [.field 1]) (.leaf (lit (u 7)))] [6],
          nd [.call 2 [.ref (via "cur" [.field 0])] [via "cur" [.field 0, .field 0]] [] false] [7],
          nd [.scopeExit [["more", "cur", "t"]]] [8],
          nd [retUnit] []] },
      { params := [("r", "Inner", .ref)], row := [rowWrites "r" [.field 0]],
        nodes := [nd [.assign (via "r" [.field 0]) (.leaf (lit (u 0)))] [1], nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "t"]], [2], []), step 3, done],
    fn 1 (bnd [refP "t" "OuterPair"] [ent .writes "t" []]) [
      step 1, step 2, (.other, [3, 5], []), step 4, step 2, step 6 [wr (par "t" [.below 2 "cur", .field "1"])],
      (callTo 2 [.ref [par "t" [.below 2 "cur", .field "0"]]], [7], []), step 8, done],
    fn 2 (bnd [refP "r" "Inner"] [ent .writes "r" [.field "0"]]) [step 1 [wr (par "r" [.field "0"])], done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1]]

/-! ## References to a measure -/

/-- `read(&w.len)` and `walk(&w)` on a ring, where `walk` reads through a
reference its loop moves from `p^.len` to `p^.head`. The loop head knows it
only to lie below `p^`; `crossed` is what chapter 9's state holds of the
summaries of `walk` that crossed a measure. -/
def measuresWith (crossed : List (Nat × String)) : Both where
  low := { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 2 1 [some (u 1), some (u 2)])))] [1],
        nd [.call 1 [.ref (B "w")] [] [] false] [2],
        nd [.call 2 [.ref (at_ "w" [.measure Layout.len])] [] [] false] [3],
        nd [.scopeExit [["w"]]] [4],
        nd [retStatus 0] []] },
      { params := [("p", "Ring<u64>", .ref)], row := [rowReads "p"],
        locals := [("more", "bool", .own), ("r", "u64", .ref)],
        nodes := [
          nd [.init "more" (.leaf (lit (bool true)))] [1],
          nd [.formRef "r" (via "p" [.measure Layout.len])] [2],
          nd [.read (via "r"), .branch (B "more")] [3, 5],
          nd [.formRef "r" (via "p" [.measure Layout.head])] [4],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
          nd [.read (via "r")] [6],
          nd [.scopeExit [["more", "r"]]] [7],
          nd [retUnit] []] },
      { params := [("n", "u64", .ref)], row := [rowReads "n"],
        nodes := [nd [.read (via "n"), .scopeExit []] [1], nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"]], [2], []),
      (callTo 2 [.ref [own "w" [.measure "len"]]], [3], []), step 4, done],
    fn 1 (bnd [refP "p" "Ring<u64>"] [ent .reads "p" []]) [
      step 1, step 2, (.other, [3, 5], [rd (par "p" [.below 2 "r"])]), step 4, step 2,
      step 6 [rd (par "p" [.below 2 "r"])], step 7, done],
    fn 2 (bnd [refP "n" "u64"] [ent .reads "n" []]) [step 1 [rd (par "n")], done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], [0, 1]]
  crossed := [[], crossed]

def measures : Both := measuresWith [(2, "r")]

#eval expectNone "the clause that refuses a summary with its measure left out"
  (if (measuresWith []).refusedBy == ["accesses"] then []
    else (measuresWith []).refusedBy ++ ["no refusal by it alone"])

/-! ## A named constant -/

/-- `first(&C)`, whose body returns `r^.0`. -/
def constantRead : Both where
  low := { prog := [{
      consts := [("C", "Pair")], locals := [("x", "u64", .own)],
      nodes := [
        nd [.call 1 [.ref ⟨.constant "C", []⟩] [] ["x"] false] [1],
        nd [.scopeExit [["x"]]] [2],
        nd [retStatus 0] []] },
      { params := [("r", "Pair", .ref)], results := ["u64"], row := [rowReads "r" [.field 0]],
        nodes := [nd [.ret [.leaf (bare (via "r" [.field 0]))] none] []] }],
           consts := [("C", strct [u 1, u 2])] }
  prog := [
    fn 0 (bnd [] []) [(callTo 1 [.ref [⟨.constant "C", []⟩]] 1, [1], []), step 2, done],
    fn 1 (bnd [refP "r" "Pair"] [ent .reads "r" [.field "0"]] ["u64"]) [gives "u64" [rd (par "r" [.field "0"])]]]
  nodes := [[0, 1, 2], [0]]

/-! ## Two fields of one binding -/

/-- `set(&o.0, &o.1)`, whose row is `writes(a), writes(b)`. -/
def twoFields : Both where
  low := { prog := [{
      locals := [("o", "OuterPair", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [strct [u 1], u 2], strct [strct [u 3], u 4]])))] [1],
        nd [.call 1 [.ref (at_ "o" [.field 0]), .ref (at_ "o" [.field 1])]
          [at_ "o" [.field 0], at_ "o" [.field 1]] [] false] [2],
        nd [.scopeExit [["o"]]] [3],
        nd [retStatus 0] []] },
      { params := [("a", "Outer", .ref), ("b", "Outer", .ref)], row := [rowWrites "a", rowWrites "b"],
        nodes := [
          nd [.assign (via "a" [.field 1]) (.leaf (lit (u 5)))] [1],
          nd [.assign (via "b" [.field 1]) (.leaf (lit (u 6)))] [2],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1,
      (callTo 1 [.ref [own "o" [.field "0"]], .ref [own "o" [.field "1"]]], [2], []), step 3, done],
    fn 1 (bnd [refP "a" "Outer", refP "b" "Outer"] [ent .writes "a" [], ent .writes "b" []])
      [step 1 [wr (par "a" [.field "1"])], step 2 [wr (par "b" [.field "1"])], done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

def morePositives : List (String × Both) :=
  [("secondCase", secondCase), ("copiedElement", copiedElement), ("carried", carried), ("measures", measures),
    ("constantRead", constantRead), ("twoFields", twoFields)]

#eval expectNone "views that should agree" (morePositives.flatMap fun (n, x) => x.failures.map fun f => s!"{n}: {f}")

/-- A program whose functions have no contract is within the limit on
parameters: there is no clause for the row to stand without, and the
fixture's types carry no invariant. -/
theorem rowAlone (x : Both)
    (h : (x.prog.all fun f => f.boundary.requires.isEmpty && f.boundary.ensures.isEmpty) = true) :
    RowAloneSeparates x.prog x.states := by
  intro f hf i p q apart
  obtain ⟨needs, gives⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f hf)
  have needs : f.boundary.requires = [] := List.isEmpty_iff.mp needs
  have gives : f.boundary.ensures = [] := List.isEmpty_iff.mp gives
  have none : ∀ requirement, f.boundary.invariantReads requirement = [] := by
    intro requirement
    unfold Boundary.invariantReads
    refine List.flatMap_eq_nil_iff.mpr fun p _ => ?_
    split <;> rfl
  have empty : f.boundary.contractReads = [] := by
    unfold Boundary.contractReads
    rw [needs, gives, none, none]
    rfl
  have covers : comparedCovers f.boundary = f.boundary.rowCovers := by
    unfold comparedCovers selfFootprint footprintAt
    rw [empty, List.filter_nil]
    exact List.append_nil _
  unfold rowApart at apart
  rw [covers] at apart
  exact apart

theorem positives_within : ∀ x ∈ positives ++ morePositives, RowAloneSeparates x.2.prog x.2.states := by
  intro x hx
  have all : ((positives ++ morePositives).all fun x =>
      x.2.prog.all fun f => f.boundary.requires.isEmpty && f.boundary.ensures.isEmpty) = true := by decide
  exact rowAlone x.2 (List.all_eq_true.mp all x hx)

-- The loop's reference is known only below `t^` where the body writes it.
#guard match (carried.low.prog[1]?).bind fun b => ((analyzeBody cells (carried.pr 1) b).pass.ins[5]?).bind id with
  | some st => (resolve st (via "cur" [.field 1])) == [.cover ⟨.refParam "t", []⟩ (2, "cur") [.field 1] false]
  | none => false

end ViewsFixture
