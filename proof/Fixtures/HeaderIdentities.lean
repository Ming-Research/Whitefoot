import Fixtures.StateCounterexamples
import Fixtures.Lowering
import Whitefoot.StateAnswers

/-!
# A loop head's identities in both views (REF-1, parts L4, L8 and L9, #1205)

A loop whose body may rebind `r` to another range of `xs`. Chapter 7's
analysis of the body describes `r` at the head as `xs` followed by a range
whose two ends are the head's identities, and chapter 8's state at the head
holds a summary that saved the run `r` has. A re-slice of `r` up to
`hi` asks whether `hi` is at most the length of the described range. The state
answers it from the loop's bound on `r^.len`, and answers no without that
bound.
-/

namespace HeaderIdentity

open Kernel RelProbe StateProbe StateCounter
open StateCounter.EqualExtents (operands refTy whole)

/-! ## Chapter 7's view -/

/-- `r = &xs[lo..up]`, then a loop that re-slices `r` up to `hi` and forms
`r` again. -/
def body : Body String :=
  let xs : RPlace String := ⟨.binding "xs", []⟩
  let node (evs : List (Ev String)) (succ : List Nat) (back : Option Nat := none) : Node String :=
    { evs, succ, back, counted := none }
  { locals := [("xs", "Array<u64>", .own), ("lo", "u64", .own), ("up", "u64", .own), ("hi", "u64", .own),
      ("more", "bool", .own), ("r", "Range<u64>", .ref), ("s", "Range<u64>", .ref)]
    syms := [(0, "lo"), (1, "up"), (2, "lo"), (3, "up"), (4, "lo"), (5, "hi")]
    nodes := [
      node [.init "xs" (.leaf (OwnFixture.lit (.int 64 false 0))), .init "lo" (.leaf (OwnFixture.lit (.int 64 false 0))),
        .init "up" (.leaf (OwnFixture.lit (.int 64 false 2))), .init "hi" (.leaf (OwnFixture.lit (.int 64 false 1))),
        .init "more" (.leaf (OwnFixture.lit (.int 1 false 1)))] [1],
      node [.formRange "r" xs 0 1] [2],
      node [.branch ⟨.binding "more", []⟩] [3, 5],
      node [.formRange "s" ⟨.binding "r", [.deref]⟩ 4 5] [4],
      node [.formRange "r" xs 2 3, .scopeExit [["s"]]] [] (some 2),
      node [.scopeExit [["xs", "lo", "up", "hi", "more", "r"]]] []] }

/-- An end of the range the head describes. -/
def identity (e : Nat) : Sym := .header 2 "r" (.binding "xs") [.range] e

/-- The one location the analysis gives `r` on entry to a node. -/
def described (j : Nat) : Option (RPlace String) := do
  let st ← ((analyzeBody OwnFixture.cells (fun _ _ => true) body).pass.ins[j]?).join
  let g ← st.holders.find? (·.name == "r")
  match g.targets with
  | [.path p] => some p
  | _ => none

def range : RPlace String := ⟨.binding "xs", [.range "Array<u64>" (identity 0) (identity 1)]⟩

#guard described 2 == some range && described 3 == some range
#guard described 4 == some range

/-! ## The state's view -/

/-- The state on entering the loop, below a test that `hi` is less than the
length of `r`. -/
def entering : Cx :=
  let seed := operands.applyAll
    [.declare "hi" "hi" "i1" "hi0", .formRange "first" "size" "xs" [] refTy whole (lit 2),
     .declare "r" "r" "first" "r0"]
  let (st, m) := seed.valuesFor ["r"]
  st.applyAll [.row "c" "<" ["i1", (m.length "r").getD ""] T.bool, .branch "c" true "if"]

/-- The loop, whose bound on `hi` may be left out. -/
def loop (bounded : Bool) : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })],
    summaries := [("r", [{ root := "xs", steps := [.run .range], mode := some .contiguous }])],
    invariants := if bounded then [.rel "bound" (.cmp .le (n "hi") (len (deref "r")))] else [] }

def head (bounded : Bool) : Cx := header cx ObligationProblem.derives entering (loop bounded)

/-- The state after a step of the body that forms another range and binds
`r` to it. -/
def later (bounded : Bool) : Cx := (head bounded).applyAll
  [.formRange "next" "size2" "xs" [] refTy EqualExtents.left (lit 1), .write "r" [] (.value "next") "r1"]

#guard entering.WellFormed && (loop true).formedIn entering [later true] && (head true).WellFormed
#guard (head false).WellFormed && (later true).WellFormed

def heads : Nat → Nat → Option String := fun fn l => if fn == 0 && l == 2 then some "H" else none

/-! ## The identities as values -/

def ends (st : Cx) : List (Option String) := [0, 1].map fun e => identityIn (heads 0) st (identity e)

-- The summary holds the run as one reference, whose two ends have no value.
#guard ends (head true) == [none, none] && ends (later true) == [none, none]
#guard (rangeLength (heads 0) (head true) range).isSome
#guard rangeLength (heads 0) (later true) range == rangeLength (heads 0) (head true) range
-- Another variable, loop, root or step kind has no length here, nor has a key set.
def lengthOf (l : Nat) (g : String) (root : SRoot) (tag : StepTag) : Option String :=
  let id := Sym.header l g root [tag]
  rangeLength (heads 0) (head true) ⟨root, [.range "Array<u64>" (id 0) (id 1)]⟩
#guard lengthOf 2 "r" (.binding "xs") .range == rangeLength (heads 0) (head true) range
#guard (lengthOf 3 "r" (.binding "xs") .range).isNone && (lengthOf 2 "s" (.binding "xs") .range).isNone
#guard (lengthOf 2 "r" (.binding "ys") .range).isNone && (lengthOf 2 "$keys" (.binding "xs") .range).isNone
#guard (lengthOf 2 "r" (.binding "xs") .page).isNone

/-! ## The answers -/

/-- The answer at the node that re-slices `r`, in a state. -/
def answer (st : Cx) (q : Query String) : Bool :=
  prOfStates ObligationProblem.derives heads [body] (fun _ _ => some st) 0 3 q

#guard answer (head true) (.leLen 5 range)
#guard answer (later true) (.leLen 5 range)
#guard !answer (head false) (.leLen 5 range)
#guard !answer (head true) (.ltLen 5 range)
#guard !prOfStates ObligationProblem.derives noHeads [body] (fun _ _ => some (head true)) 0 3 (.leLen 5 range)

/-! ## A subscript the loop rebinds

`r = &xs[i]`, formed again in the body. The path gives the place, and its
subscript is a value of the head's state. -/

namespace Element

def entering : Cx :=
  operands.applyAll [.form "first" "xs" [.index "i0"] (T.ref u64) none, .declare "r" "r" "first" "r0"]
def loop : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })],
    summaries := [("r", [{ root := "xs", steps := [.place (.index "*")] }])] }
def head : Cx := header cx ObligationProblem.derives entering loop
def later : Cx := head.applyAll
  [.form "next" "xs" [.index "i1"] (T.ref u64) none, .write "r" [] (.value "next") "r1"]

#guard loop.formedIn entering [later] && head.WellFormed && later.WellFormed

def subscript (l : Nat := 2) (g : String := "r") (root : SRoot := .binding "xs") : Sym :=
  .header l g root [.index] 0

#guard identityIn (heads 0) head subscript == (loop.indexPath "r" "xs" [.index "*"]).subscripts.head?
#guard (identityIn (heads 0) head subscript).isSome
#guard identityIn (heads 0) later subscript == identityIn (heads 0) head subscript
-- Another loop, variable or root has no value here, nor has a key set's identity.
#guard (identityIn (heads 0) head (subscript (l := 3))).isNone
#guard (identityIn (heads 0) head (subscript (g := "s"))).isNone
#guard (identityIn (heads 0) head (subscript (root := .binding "ys"))).isNone
#guard (identityIn (heads 0) head (subscript (g := "$keys"))).isNone

#guard answer head (.le subscript subscript)
#guard !answer head (.ne subscript subscript)

end Element

/-! ## Two reads of one length -/

/-- A second test of `r^.len` in the body. The head's bound and this one read
one length, each through a selection of its own. -/
def tested : Cx :=
  let (st, m) := (head true).valuesFor ["r"]
  let st := st.addFact "tested" [] (.rel (.cmp .le (n ((m.length "r").getD "")) (lit 5))) .branch
  st

#guard tested.WellFormed
#guard ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (len (deref "r")) (lit 5))) none)
#guard ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (n "hi") (len (deref "r")))) none)
#guard !ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (len (deref "r")) (lit 4))) none)
#guard answer tested (.leLen 5 range)

-- The invariant's range read is defined by the reference, and a read of a
-- name that holds no range is not.
#guard ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "r"))
#guard !ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "hi"))
#guard !ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "absent"))

end HeaderIdentity
