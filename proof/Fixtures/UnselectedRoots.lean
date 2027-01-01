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

/-! ## A later node of the body

A second holder `s` has one range, and the body binds `r` again before the
node that asks. The index under the root the visit did not select keeps the
ownership side's number there. -/

namespace Body

def opened : Cx := seed.applyAll
  [.declare "hi" "hi" "i1" "hi0", .formRange "run" "size" "xs" [] EqualExtents.refTy EqualExtents.whole (lit 2),
   .declare "s" "s" "run" "s0"]

/-- The state on entering the loop, below a test that `hi` is less than the
length of `s`. -/
def entering : Cx :=
  let (st, m) := opened.valuesFor ["s"]
  st.applyAll [.row "c" "<" ["i1", (m.length "s").getD ""] T.bool, .branch "c" true "if"]

/-- The loop, whose bound on `hi` may be left out. -/
def loop (bounded : Bool) : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] }), ("s", { path := [] })],
    summaries := [("r", [elementOf "xs", elementOf "ys"]), ("s", [runOf "xs"])],
    invariants := if bounded then [.rel "bound" (.cmp .le (n "hi") (len (deref "s")))] else [] }

def head (bounded : Bool) : Cx := header cx ObligationProblem.derives entering (loop bounded)

def steps : List (Act cx) :=
  [.form "next" "ys" [.index "i0"] (T.ref u64) none, .write "r" [] (.value "next") "r1"]

def later (bounded : Bool) : Cx := (head bounded).applyAll steps

def whole : Held := .range (pl "xs").run [EqualExtents.slot 0, EqualExtents.slot 1]

def next : Held := .ref ((pl "ys").below [Layout.slots, 0])

def arrival (r : Held) : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7)), ("ys", .owned (storage 8)), ("r", r), ("s", whole), ("hi", o 1)] with
    history := [rootOf "r", rootOf "s"] }

/-- The visit of the header, which selects `xs[1]` for `r`. -/
def visit : ArrivalAt cx := arrival (.ref EqualExtents.p1)

/-- The arrival at the later node, after `r` was bound to `ys[0]`. -/
def moved : ArrivalAt cx := arrival next

def before : SValuation :=
  let v := val visit [] [("first", .ref EqualExtents.p1), ("run", whole), ("size", o 2), ("next", next)]
  v.supply ((opened.valuesFor ["s"]).2.batch cx (pointFrame cx opened v visit))

/-- The valuation the visit gives, with the reads of the loop's bound. -/
def during (bounded : Bool) : SValuation :=
  let h := loop bounded
  let v := h.atArrival entering entering visit before (h.indexValues entering before)
  let values := headerValues cx ObligationProblem.derives entering h
  let ss := h.invariants.map HeaderInvariant.stated
  let m := (values.valuesFor (ss.flatMap Stated.names).eraseDups (requests := some (ss.flatMap Stated.readUses))).2
  v.supply (m.batch cx (pointFrame cx values v visit))

def index (bounded : Bool) : String := (identityIn (heads 0) (later bounded) (symbol "ys")).getD ""

/-- The same visit with the integer `k` under the root it did not select. -/
def supplied (bounded : Bool) (k : Int) : SValuation := (during bounded).supply [(index bounded, some (o k))]

#guard entering.WellFormed && covers entering visit before
#guard [true, false].all fun b => (loop b).formedIn entering [later b] && (head b).actsFormed steps &&
  (later b).WellFormed && (identityIn (heads 0) (later b) (symbol "ys")).isSome

-- The number reaches the later node, whether or not it is the least value.
#guard [true, false].all fun b => [0, 7].all fun k =>
  covers (head b) visit (supplied b k) && covers (later b) moved (supplied b k) &&
    sameHeld (contentIn (evalAll cx (supplied b k) (later b)) (index b)) (some (o k))

/-- An end of the range the head describes for `s`. -/
def bound (e : Nat) : Sym := .header 2 "s" (.binding "xs") [.range] e

def range : RPlace String := ⟨.binding "xs", [.range "Array<u64>" (bound 0) (bound 1)]⟩

/-- The ownership side's numbers: `hi`, which symbol 5 reads, is 1, and `s`
is `xs[0..2]`. -/
def number (k : Nat) : Valuation := fun i => if i = 5 then 1 else if i = bound 1 then 2 else TwoRoots.number k i

def holds (k : Nat) (q : Query String) : Bool := q.holds OwnFixture.cells (number k) moved.store ([], 0)

-- Against the fixed subscript, a comparison that is true only of the least
-- value is not derived.
#guard holds 0 (.lt (symbol "ys") 5) && !holds 7 (.lt (symbol "ys") 5)
#guard !answer (later true) (.lt (symbol "ys") 5)
-- The derived comparison that names the index holds at the other number.
#guard answer (later true) (.le (symbol "ys") (symbol "ys")) && holds 7 (.le (symbol "ys") (symbol "ys"))

-- The fixed subscript is compared with the length of `s` at that same number.
-- The answer comes from the loop's bound.
#guard answer (later true) (.leLen 5 range) && holds 7 (.leLen 5 range)
#guard !answer (later false) (.leLen 5 range)

/-! The length is the one the visit gave. It reaches the later node because `xs`
is still a storage there, whatever the length is. -/

def sized (n k : Nat) : Valuation := fun i => if i = bound 1 then n else number k i

def lengthIn (s : Store) (n k : Nat) : Option Nat := lenOf OwnFixture.cells (sized n k) s ([], 0) range

#guard [0, 1, 2].all fun n => lengthIn visit.store n 7 == some n && lengthIn moved.store n 7 == some n

example {n k m : Nat} (at_ : lengthIn visit.store n k = some m) : lengthIn moved.store n k = some m := by
  refine range_length ⟨?_, ?_⟩ rfl at_
  · exact fun _ _ => ⟨Place.binding ([], 0) "xs", rfl, by decide +kernel⟩
  · intro _ _ run
    cases (show some (Sel.one (Place.binding ([], 0) "xs")) = some (.elems _ _) from run)

/-- A store that no longer holds `xs` gives the same path no length. -/
def lost : Store := (arriveCx [("ys", .owned (storage 8)), ("s", whole)]).store

#guard (descriptor moved.store (Place.binding ([], 0) "xs")).isSome &&
  (descriptor lost (Place.binding ([], 0) "xs")).isNone && lengthIn lost 2 7 == none

end Body

end HeaderIdentity.TwoRoots
