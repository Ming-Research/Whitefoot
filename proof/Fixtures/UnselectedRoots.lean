import Fixtures.HeaderIdentities
import Whitefoot.StateProof.Header.FreeAnswers

/-! # A header with two roots, of which a visit selects one

`r` may name an element of `xs` or of `ys`. The visit below selects `xs[1]`. -/

namespace HeaderIdentity.TwoRoots

open Kernel RelProbe StateProbe StateCounter Kernel.HeaderPaths
open StateCounter.EqualExtents (operands storage)

def seed : Cx := operands.applyAll
  [.lit "dataY" (storage 8) T.wordStorage, .declare "ys" "ys" "dataY" "ys0",
   .form "first" "xs" [.index "i1"] (T.ref u64) none, .declare "r" "r" "first" "r0"]

def loop : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })], summaries := [("r", [elementOf "xs", elementOf "ys"])] }

def head : Cx := header cx ObligationProblem.derives seed loop

def visit : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7)), ("ys", .owned (storage 8)), ("r", .ref EqualExtents.p1)] with
    history := [rootOf "r"] }

def before : SValuation := val visit [] [("first", .ref EqualExtents.p1)]

def during : SValuation := loop.atArrival seed seed visit before (loop.indexValues seed before)

def symbol (root : String) : Sym := Element.subscript (root := .binding root)

/-- The value the state names for the index under a root. -/
def named (root : String) : String := (identityIn (heads 0) head (symbol root)).getD ""

def content (v : SValuation) (root : String) : Option Held := contentIn (evalAll cx v head) (named root)

#guard seed.WellFormed && head.WellFormed && covers seed visit before && covers head visit during
#guard (identityIn (heads 0) head (symbol "xs")).isSome && (identityIn (heads 0) head (symbol "ys")).isSome &&
  named "xs" != named "ys"

-- The edge gives a content to the index under the selected root alone.
#guard sameHeld (content during "xs") (some (o 1)) && (content during "ys").isNone

-- The frame of the facts still reads the least value there, so the absence of
-- a content decides no comparison.
#guard (head.nodes.find? (·.name == named "ys")).any fun n =>
  sameHeld (frameHeld cx (evalAll cx during head) n) (some (.owned (.int 128 true 0)))

/-- The same visit with another integer under the root it did not select. -/
def supplied (k : Int) : SValuation := during.supply [(named "ys", some (o k))]

#guard [0, 1, 7].all fun k => covers head visit (supplied k) &&
  sameHeld (content (supplied k) "ys") (some (o k)) && sameHeld (content (supplied k) "xs") (some (o 1))

-- The index under the selected root is the storage's own: no other integer covers the visit.
#guard !covers head visit (during.supply [(named "xs", some (o 0))])

def number (k : Nat) : Valuation := fun i => if i = symbol "ys" then k else if i = symbol "xs" then 1 else 0

def holds (k : Nat) (q : Query String) : Bool := q.holds OwnFixture.cells (number k) visit.store ([], 0)

-- A comparison that is true only of the least value is not derived. The one
-- that is derived holds of every integer there.
#guard holds 0 (.le (symbol "ys") (symbol "xs")) && !holds 7 (.le (symbol "ys") (symbol "xs"))
#guard !answer head (.le (symbol "ys") (symbol "xs"))
#guard answer head (.le (symbol "ys") (symbol "ys")) && [0, 1, 7].all fun k => holds k (.le (symbol "ys") (symbol "ys"))

def target (root : String) : Loc String := .path ⟨.binding root, [.index "Array<u64>" (symbol root)]⟩

def described : AState String := { holders := [{ name := "r", targets := [target "xs", target "ys"] }] }

def selected (_ : Holder String) (l : Loc String) : Prop := l = target "xs"

theorem apart : symbol "xs" ≠ symbol "ys" := by simp [symbol, Element.subscript]

/-- The ownership side may keep any number under `ys`. -/
example (next : Valuation) (Known : Sym → Prop) (k : Nat) :
    Unselected 2 described selected Known next (fun i => if i = symbol "ys" then k else next i) := by
  constructor
  · rintro g _ _ l _ rfl i mem
    have same : i = symbol "xs" := by simpa [target, Loc.known, StepR.syms] using mem
    subst same
    exact ite_eq_right apart
  · intro i _ outer
    exact ite_eq_right fun same => outer "r" (.binding "ys") [.index] 0 same

/-- A change under the selected root is not such a freedom. -/
example (next : Valuation) (Known : Sym → Prop) :
    ¬ Unselected 2 described selected Known next (fun i => if i = symbol "xs" then next i + 1 else next i) := by
  intro free
  have same := free.delivered _ (List.mem_singleton.2 rfl) rfl (target "xs") List.mem_cons_self rfl (symbol "xs")
    (by simp [target, Loc.known, StepR.syms])
  simp at same

end HeaderIdentity.TwoRoots
