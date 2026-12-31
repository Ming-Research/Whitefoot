import Fixtures.OwnershipCounterexamples
import Whitefoot.Attempts
import Whitefoot.DescribeStatements.Premises

/-!
# The mode a body declares for the slot of a returned value [REF-3]

A return that does not leave its activation at once keeps its values in
bindings of their own (`hiddenName`), and the row that returns takes them
back. `pair` returns two numbers in this way. In the first form its body
declares both slots as own. In the second it declares the first by reference,
and binds that reference in the node that keeps the values.

Chapter 7 judges a body as it is given, so each form meets every premise the
fixtures ask of a program, and its run has no finding. What separates the two
is the source: a function returns owned values only, so the body of a source
declares the slot as own. `ReturnSlotsOwned` says so, and holds of the first
form alone.
-/

namespace ReturnSlotModes

open Kernel OwnFixture OwnCounter

def first : String := hiddenName "ret0" [0]
def second : String := hiddenName "ret1" [0]

/-- `pair(&x)`, whose body keeps its two results before it returns them. -/
def pairOf (mode : BindMode) : Lowered :=
  let kept : Ev T := match mode with
    | .own => .init first (.leaf (bare (via "r")))
    | .ref => .formRef first (via "r")
  let given : Leaf T := match mode with
    | .own => bare (B first)
    | .ref => lit (u 5)
  { prog := [
      { results := ["Status"],
        locals := [("x", "u64", .own), ("a", "u64", .own), ("b", "u64", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (u 5)))] [1],
          nd [.call 1 [.ref (B "x")] [] ["a", "b"] false] [2],
          nd [.scopeExit [["x", "a", "b"]]] [3],
          nd [retStatus 0] []] },
      { params := [("r", "u64", .ref)], results := ["u64", "u64"], row := [rowReads "r"],
        locals := [(first, "u64", mode), (second, "u64", .own)],
        nodes := [
          nd [kept, .init second (.leaf (lit (u 1))), .scopeExit []] [1],
          nd [.ret [.leaf given, .leaf (bare (B second))] none] []] }] }

/-- Whether the slot is declared by reference, the rejections of chapter 7, whether the run is covered,
and the premises that judge a body's returns, results and places. -/
def judged (mode : BindMode) : Option Bool × List String × Bool × Bool × Bool × Bool :=
  let L := pairOf mode
  ((L.prog[1]?).bind fun b => (b.decl? first).map (·.2 == .ref), rejectionsOf L, coveredRun L,
    programReleasesOwners cells L.pr L.prog, resultsReceived cells L.prog, programPlacesNamed cells L.pr L.prog)

#eval expectEq "own slots" (judged .own) (some false, [], true, true, true, true)
#eval expectEq "a slot declared by reference" (judged .ref) (some true, [], true, true, true, true)

def pairBody (mode : BindMode) : Body T := ((pairOf mode).prog[1]?).getD {}

theorem own_kept : ReturnSlotsOwned ["a", "b"] (pairBody .own) [0] := by
  intro _ i lt t eq
  have own : ∀ i, i < 2 →
      ((pairBody .own).decl? (hiddenName s!"ret{i}" [0])).all (fun d => decide (d.2 = .own)) = true := by
    decide +kernel
  have at_ := own i lt
  rw [eq] at at_
  exact absurd at_ (by simp)

theorem ref_refused : ¬ ReturnSlotsOwned ["a", "b"] (pairBody .ref) [0] := by
  intro h
  exact h (by decide) 0 (by decide) "u64" (by decide +kernel)

end ReturnSlotModes
