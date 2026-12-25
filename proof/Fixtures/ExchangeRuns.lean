import Fixtures.OwnershipCounterexamples

/-!
# Exchanges run on the machine [OP-11]

Bodies whose exchange chapter 7 judges and the abstract machine runs. Where
one target may be a proper ancestor of the other, chapter 7 accepts the body
and part L4's premise `programArgsApart` must not hold, whichever operand is
written first and whether the target is written directly, reached through a
reference or left by a join (`probeAncestorExchange` reaches it through a
loop's cursor). Where every possible pair is equal or disjoint, the premises
hold, the run realizes the body with no finding, and the exchange leaves each
of its two places the other's old value.

This file names nothing of OP-11's own judgment, so the same checks run on a
model without it. `ExchangeTargets.lean` judges these bodies by OP-11 too.
-/

namespace ExchangeRuns

open Kernel OwnFixture OwnCounter

/-- A `WinNode` whose window holds nothing. -/
def leafNode : Owned := strct [storage 0 1 0 [none]]

/-- A `WinNode` whose window holds `v`. -/
def over (v : Owned) : Owned := strct [storage 1 1 0 [some v]]

/-- `x.w[0]`, a proper descendant of `x`. -/
def below : RPlace T := at_ "x" [.field 0, .index "Slots<WinNode>" 0]

/-- The derivation proves `0 < len` of `x.w`. -/
def bound : List (Nat × Query T) := [(0, .ltLen 0 (at_ "x" [.field 0]))]

/-- An exchange of two places of `x`. -/
def direct (v : Owned) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit v))] [1],
        nd [.swap p q, .scopeExit []] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }],
    facts := bound }

/-- The same with `r = &x.w[0]` formed before the exchange. -/
def viaRef (v : Owned) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit v))] [1],
        nd [.formRef "r" below] [2],
        nd [.swap p q, .scopeExit []] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }],
    facts := bound }

/-- `r` names `x.w[0]` or another binding `y`, as `inside` says at run time. -/
def joined (inside : Bool) (p q : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("y", "WinNode", .own), ("go", "bool", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (over (over leafNode)))), .init "y" (.leaf (lit leafNode)),
          .init "go" (.leaf (lit (bool inside)))] [1],
        nd [.branch (B "go")] [2, 3],
        nd [.formRef "r" below] [4],
        nd [.formRef "r" (B "y")] [4],
        nd [.swap p q, .scopeExit []] [5],
        nd [.scopeExit [["x", "y", "go", "r"]]] [6],
        nd [retStatus 0] []] }],
    facts := bound }

/-- `r` names `x` or `x.w[0]`; both operands go through it. -/
def oneCapture : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("go", "bool", .own), ("r", "WinNode", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (over (over leafNode)))), .init "go" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "go")] [2, 3],
        nd [.formRef "r" below] [4],
        nd [.formRef "r" (B "x")] [4],
        nd [.swap (via "r") (via "r"), .scopeExit []] [5],
        nd [.scopeExit [["x", "go", "r"]]] [6],
        nd [retStatus 0] []] }],
    facts := bound }

/-- An exchange of two bindings, holding two different nodes. -/
def twoBindings : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("y", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit leafNode)), .init "y" (.leaf (lit (over leafNode)))] [1],
        nd [.swap (B "x") (B "y"), .scopeExit []] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }] }

/-- An `Outer` of two numbers. -/
def outer (a b : Nat) : Owned := strct [strct [u a], u b]

/-- `f(rows, i, j)` exchanges `rows^[i].0` and `rows^[j].0`, the shape of
`own7-pos-exchange-of-field-ending-targets`. -/
def fieldEnding (i j : Nat) : Lowered :=
  { prog := [{
      locals := [("rows", "Array<Outer>", .own)],
      nodes := [
        nd [.init "rows" (.leaf (lit (full [outer 1 2, outer 3 4])))] [1],
        nd [.call 1 [.ref (B "rows"), .own (lit (u i)), .own (lit (u j))] [B "rows"] none false] [2],
        nd [.scopeExit [["rows"]]] [3],
        nd [retStatus 0] []] },
      { params := [("rows", "Array<Outer>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
        row := [rowWrites "rows"], syms := [(100, "i"), (101, "j")],
        nodes := [
          nd [.swap (via "rows" [.index "Array<Outer>" 100, .field 0])
            (via "rows" [.index "Array<Outer>" 101, .field 0]), .scopeExit []] [1],
          nd [retUnit] []] }],
    facts := [(1, .ltLen 100 ⟨.refParam "rows", []⟩), (1, .ltLen 101 ⟨.refParam "rows", []⟩)] }

/-- `f(a: &WinNode, b: &WinNode) writes(a), writes(b)` exchanges its
parameters' referents, with or without the row's answer that they are apart. -/
def twoParams (told : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("y", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit leafNode)), .init "y" (.leaf (lit (over leafNode)))] [1],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x", B "y"] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
      { params := [("a", "WinNode", .ref), ("b", "WinNode", .ref)], row := [rowWrites "a", rowWrites "b"],
        nodes := [nd [.swap (via "a") (via "b"), .scopeExit []] [1], nd [retUnit] []] }],
    facts := if told then apartBoth 1 ⟨.refParam "a", []⟩ ⟨.refParam "b", []⟩ else [] }

/-- `f(&x.0, &x)` with `writes(a), writes(b.1)` exchanges `a^` and `b^.1`:
the first target lies below the second parameter's, beside what is written. -/
def besideParam : Lowered :=
  { prog := [{
      locals := [("x", "OuterPair", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [outer 1 2, outer 3 4])))] [1],
        nd [.call 1 [.ref (at_ "x" [.field 0]), .ref (B "x")] [at_ "x" [.field 0], at_ "x" [.field 1]] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
      { params := [("a", "Outer", .ref), ("b", "OuterPair", .ref)], row := [rowWrites "a", rowWrites "b" [.field 1]],
        nodes := [nd [.swap (via "a") (via "b" [.field 1]), .scopeExit []] [1], nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "a", []⟩ ⟨.refParam "b", [.field 1]⟩ }

/-- The exchanges with a possible proper ancestor, in each operand order. -/
def ancestry : List (String × Lowered) := [
  ("x, x.w[0]", direct (over (over leafNode)) (B "x") below),
  ("x.w[0], x", direct (over (over leafNode)) below (B "x")),
  ("x.w[0], x with no node below", direct (over leafNode) below (B "x")),
  ("x, r^", viaRef (over (over leafNode)) (B "x") (via "r")),
  ("r^, x", viaRef (over (over leafNode)) (via "r") (B "x")),
  ("r^, x with no node below", viaRef (over leafNode) (via "r") (B "x")),
  ("x, joined r^", joined false (B "x") (via "r")),
  ("joined r^, x where r names x.w[0]", joined true (via "r") (B "x")),
  ("joined r^, x where r names y", joined false (via "r") (B "x"))]

/-- The exchanges every possible pair of whose targets is equal or disjoint,
each with the point it stands at and whether its two places are one. -/
def legal : List (String × Lowered × Pt × Bool) := [
  ("two bindings", twoBindings, (0, 1), false),
  ("one field of two elements", fieldEnding 0 1, (1, 0), false),
  ("one field of one element", fieldEnding 1 1, (1, 0), true),
  ("two slots of one window", swapSamePlace.low, (1, 0), false),
  ("two reference parameters", twoParams true, (1, 0), false),
  ("a parameter and a field beside its target", besideParam, (1, 0), false)]

/-- Whether the exchange at `pt` leaves each of the two places it writes the
value the other held before it: the last four accesses are the reads of the
two places and their writes in the same order. Two different places hold
different values before it, so a write of the wrong value shows. -/
def exchanged (L : Lowered) (pt : Pt) (one : Bool) : Bool :=
  match stepAt L pt with
  | some (m, _, .ok store es _) =>
    match (RowEvent.accesses es).reverse.take 4 with
    | [w2, w1, r2, r1] =>
      r1.kind == .read && r2.kind == .read && w1.kind == .write && w2.kind == .write &&
        r1.place == w1.place && r2.place == w2.place && (w1.place == w2.place) == one &&
        (m.store.get? r1.place).isSome && (m.store.get? r2.place).isSome &&
        (one || m.store.get? r1.place != m.store.get? r2.place) &&
        store.get? w1.place == m.store.get? r2.place && store.get? w2.place == m.store.get? r1.place
    | _ => false
  | _ => false

private def failed (name : String) (checks : List (String × Bool)) : List String :=
  checks.filterMap fun (what, ok) => if ok then none else some s!"{name}: {what}"

/-- What an exchange with a possible ancestor does not show. -/
def ancestryProblems : List String :=
  ancestry.flatMap fun (name, L) => failed name [
    ("chapter 7 accepts", (rejectionsOf L).isEmpty),
    ("formed", programFormed cells L.pr L.prog),
    ("the premise refuses", !programArgsApart cells L.pr L.prog)]

/-- What a legal exchange does not show. -/
def legalProblems : List String :=
  legal.flatMap fun (name, L, pt, one) => failed name [
    ("chapter 7 accepts", (rejectionsOf L).isEmpty),
    ("formed", programFormed cells L.pr L.prog),
    ("the premise holds", programArgsApart cells L.pr L.prog),
    ("every other premise holds", (premisesMissed L).isEmpty),
    ("realized", realizedThroughout (checkRun L)),
    ("no finding", (checkRun L).findings.isEmpty),
    ("the values are exchanged", exchanged L pt one)]

#eval expectNone "exchanges with a possible ancestor" ancestryProblems
#eval expectNone "legal exchanges" legalProblems

/-! The judgment is conservative: it compares every target of one operand with
every target of the other, so it refuses `oneCapture`, whose two operands name
one place in every run, and two parameters nothing tells apart. -/
#guard !programArgsApart cells oneCapture.pr oneCapture.prog
#guard !programArgsApart cells (twoParams false).pr (twoParams false).prog

end ExchangeRuns
