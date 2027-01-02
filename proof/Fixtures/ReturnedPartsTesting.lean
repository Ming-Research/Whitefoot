import Fixtures.ReadBodyRows

/-!
# Lists that return parts, against the specification

The expected values here come from the specification and not from either
reading of the source. A field that is consumed ends its owner, and each
owned part left behind is released then [WIN-3]. An activation that ends
releases its bindings in reverse declaration order, and a value's parts in
declaration order [STOR-3]. Expressions of a return are evaluated in order
[GRAM-13].
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone)

local instance returnedTyDecEq : DecidableEq Ty := Ty.decEq

private def parts : String :=
  "struct Two { left: Shared<u64>; right: Shared<u8>; } " ++
  "struct Outer { inner: Two; other: Shared<u8>; } " ++
  "struct Pair { n: u64; h: Shared<u64>; } " ++
  "nocopy struct Token { k: u64; } struct Hold { t: Token; h: Shared<u64>; } "

private def takeWide : String :=
  "fn g(a: Shared<u64>) -> result: Shared<u64> pure { return move a; } "

private def takeNarrow : String :=
  "fn h(a: Shared<u8>) -> result: Shared<u8> pure { return move a; } "

/-- `n` owners of two handles each, named `p0`, `p1` and so on. The objects are
numbered in the order of their creation: `p0` holds 0 and 1, `p1` 2 and 3. -/
private def owners (n : Nat) : String :=
  String.join ((List.range n).map fun i =>
    s!"let a{i} = shared_new::<u64>(value: 1_u64); let b{i} = shared_new::<u8>(value: 2_u8); " ++
    s!"let p{i} = Two(left: move a{i}, right: move b{i}); ")

private def pairs : String :=
  "let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
  "let p = Pair(n: 3_u64, h: move a); let q = Pair(n: 4_u64, h: move b); "

/-- The objects whose handles a run ends, in order. Every object of these
programs has one handle, so each must occur once. -/
private def handleEnds (inp : Inputs Ty) : Option (List Nat) := do
  let r ← (readBodies inp).toOption
  let code : SourceCodeK := { source := inp.src, params := r.params inp.tc inp.prm }
  let last ← (FirstCaseProbe.picked code {} 900 (Machine.start code)).getLast?
  guard last.ended.isSome
  return last.trace.toList.filterMap fun e => match e.kind with
    | .handleEnd o => some o.2
    | _ => none

/-- A function `f`, what `main` does with it and the handles the run ends. -/
private def lists : List (String × String × String × List Nat) := [
  ("three items of two types",
    "fn f(p: Two, q: Two, r: Two) -> (x: Shared<u64>, y: Shared<u8>, z: Shared<u64>) pure " ++
      "{ return g(a: move p.left), h(a: move q.right), move r.left; }",
    owners 3 ++ "let (x, y, z) = f(p: move p0, q: move p1, r: move p2);",
    [1, 2, 5, 4, 3, 0]),
  ("two operands in each item, their types in the other order",
    "fn keep(a: Shared<u64>, b: Shared<u8>) -> result: Shared<u64> pure { return move a; } " ++
    "fn other(a: Shared<u8>, b: Shared<u64>) -> result: Shared<u8> pure { return move a; } " ++
    "fn f(p: Two, q: Two, r: Two, s: Two) -> (x: Shared<u64>, y: Shared<u8>) pure " ++
      "{ return keep(a: move p.left, b: move q.right), other(a: move r.right, b: move s.left); }",
    owners 4 ++ "let (x, y) = f(p: move p0, q: move p1, r: move p2, s: move p3);",
    [1, 2, 3, 4, 7, 6, 5, 0]),
  ("a construction of two parts beside a call",
    "fn f(p: Two, q: Two, r: Two) -> (x: Two, y: Shared<u64>) pure " ++
      "{ return Two(left: move p.left, right: move q.right), g(a: move r.left); }",
    owners 3 ++ "let (x, y) = f(p: move p0, q: move p1, r: move p2);",
    [1, 2, 5, 4, 0, 3]),
  ("a part of a part",
    "fn f(o: Outer, q: Two) -> (x: Shared<u8>, y: Shared<u64>) pure " ++
      "{ return h(a: move o.inner.right), g(a: move q.left); }",
    owners 1 ++ "let c = shared_new::<u8>(value: 3_u8); let o = Outer(inner: move p0, other: move c); " ++
      "let d = shared_new::<u64>(value: 4_u64); let e = shared_new::<u8>(value: 5_u8); " ++
      "let q = Two(left: move d, right: move e); let (x, y) = f(o: move o, q: move q);",
    [0, 2, 4, 3, 1]),
  ("a part that is a struct",
    "fn same(t: Two) -> result: Two pure { return move t; } " ++
    "fn f(o: Outer, q: Two) -> (x: Two, y: Shared<u64>) pure " ++
      "{ return same(t: move o.inner), g(a: move q.left); }",
    owners 1 ++ "let c = shared_new::<u8>(value: 3_u8); let o = Outer(inner: move p0, other: move c); " ++
      "let d = shared_new::<u64>(value: 4_u64); let e = shared_new::<u8>(value: 5_u8); " ++
      "let q = Two(left: move d, right: move e); let (x, y) = f(o: move o, q: move q);",
    [2, 4, 3, 0, 1]),
  ("a list in a branch and another after it",
    "fn f(p: Two, q: Two, n: u64) -> (x: Shared<u64>, y: Shared<u8>) pure " ++
      "{ if n < 1_u64 { return g(a: move p.left), h(a: move q.right); } return g(a: move q.left), h(a: move p.right); }",
    owners 4 ++ "let (x, y) = f(p: move p0, q: move p1, n: 0_u64); let (z, w) = f(p: move p2, q: move p3, n: 1_u64);",
    [1, 2, 7, 4, 5, 6, 3, 0]),
  ("a list in a loop whose body also takes a part",
    "fn f(n: u64, p: Two, q: Two) -> (x: Shared<u64>, y: Shared<u8>) pure { for (i in 0_u64 .. n) { " ++
      "if i == 1_u64 { return g(a: move p.left), h(a: move q.right); } " ++
      "let a = shared_new::<u64>(value: i); let b = shared_new::<u8>(value: 2_u8); " ++
      "let t = Two(left: move a, right: move b); let l = move t.left; } " ++
      "return g(a: move q.left), h(a: move p.right); }",
    owners 4 ++ "let (x, y) = f(n: 2_u64, p: move p0, q: move p1); let (z, w) = f(n: 0_u64, p: move p2, q: move p3);",
    [9, 8, 1, 2, 7, 4, 5, 6, 3, 0]),
  ("two parts taken by one let in a loop",
    "fn f(n: u64) -> result: unit pure { for (i in 0_u64 .. n) { " ++ owners 2 ++
      "let t = Two(left: move p0.left, right: move p1.right); } return unit; }",
    "f(n: 2_u64);",
    [1, 2, 0, 3, 5, 6, 4, 7]),
  ("two parts taken by one let in a branch",
    "fn f(p: Two, q: Two, n: u64) -> result: unit pure { if n < 1_u64 { " ++
      "let t = Two(left: move p.left, right: move q.right); } else { let u = move p; let v = move q; } return unit; }",
    owners 4 ++ "f(p: move p0, q: move p1, n: 0_u64); f(p: move p2, q: move p3, n: 1_u64);",
    [1, 2, 0, 3, 6, 7, 4, 5]),
  ("two parts passed by a self-tail call",
    "fn f(n: u64, a: Shared<u64>, b: Shared<u8>) -> result: Two pure { " ++
      "if n < 1_u64 { return Two(left: move a, right: move b); } " ++
      "let c = shared_new::<u8>(value: 2_u8); let p = Two(left: move a, right: move c); " ++
      "let d = shared_new::<u64>(value: 3_u64); let q = Two(left: move d, right: move b); " ++
      "let m = n -wrap 1_u64; return musttail f(n: m, a: move p.left, b: move q.right); }",
    "let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u8>(value: 2_u8); let x = f(n: 2_u64, a: move a, b: move b);",
    [2, 3, 4, 5, 0, 1]),
  ("a field read before the owner's other part moves",
    "fn f(p: Pair, q: Pair) -> (x: u64, y: Shared<u64>, z: u64) pure { return p.n, g(a: move p.h), q.n; }",
    pairs ++ "let (x, y, z) = f(p: move p, q: move q);",
    [1, 0]),
  ("a saved copy beside a part in one item",
    "fn f(p: Pair, q: Pair) -> (x: Pair, y: Shared<u64>) pure { return Pair(n: q.n, h: move p.h), g(a: move q.h); }",
    pairs ++ "let (x, y) = f(p: move p, q: move q);",
    [1, 0]),
  ("an object made from a part beside a call",
    "fn f(p: Hold, q: Hold) -> (x: Shared<Token>, y: Shared<u64>) pure " ++
      "{ return shared_new::<Token>(value: move p.t), g(a: move q.h); }",
    "let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let s = Token(k: 3_u64); let t = Token(k: 4_u64); " ++
      "let p = Hold(t: move s, h: move a); let q = Hold(t: move t, h: move b); let (x, y) = f(p: move p, q: move q);",
    [0, 1, 2])]

/-- A program declares only the helpers it calls, so that its run reaches every
point of its bodies. -/
private def listText (f body : String) : String :=
  let called := fun (call text : String) => if f.contains call then text else ""
  withMain (parts ++ called " g(a:" takeWide ++ called " h(a:" takeNarrow ++ f) body

-- Ownership accepts each program, its bodies have the form chapter 7 asks,
-- and every step agrees with its node.
#eval expectNone "lists whose rows differ from their nodes" <| lists.flatMap fun (what, f, body, _) =>
  (compared (listText f body)).map fun d => s!"{what}: {d}\n"

-- Each handle ends once, where the specification ends it.
#eval expectNone "lists whose handles end elsewhere" <| lists.filterMap fun (what, f, body, want) =>
  let got := (inputsFrom (headText ++ listText f body)).bind handleEnds
  if got == some want then none else some s!"{what}: {got}, expected {want}\n"

/-! ## Values -/

mutual
private def ints : Owned → List Int
  | .int _ _ n => [n]
  | .agg _ _ ps => partInts ps
  | _ => []
private def partInts : Parts → List Int
  | .nil => []
  | .vacant rest => partInts rest
  | .full v rest => ints v ++ partInts rest
end

/-- The integers in each result of the function `f` of a text, entered with
the values given. -/
private def resultInts (text : String) (args : List (String × Owned)) : Option (List (List Int)) := do
  let inp ← inputsOf text
  let r ← (readBodies inp).toOption
  guard (checkOwnership inp.tc inRange r.prog).isEmpty
  guard (scopesClosed inp.tc inRange r.prog)
  let fn ← inp.src.fn? "f"
  let code : SourceCodeK := { source := inp.src, params := r.params inp.tc inp.prm }
  let start : EntryStart := { args := args.map fun (x, v) => (x, .owned v) }
  let last ← (FirstCaseProbe.picked code {} 300 (Machine.startAt (entryOf fn) [] start)).getLast?
  (← last.ended).mapM fun
    | .owned v => some (ints v)
    | _ => none

private def u64 (n : Int) : Owned := .int 64 false n
private def node (vs : List Owned) (heap : Bool := false) : Owned := .agg heap 0 (vs.foldr .full .nil)
private def box (v : Owned) : Owned := node [v] true
private def boxes (a b : Int) : Owned := node [box (u64 a), box (.int 8 false b)]

private def boxText (f : String) : String :=
  "struct Two { left: Box<u64>; right: Box<u8>; } struct Mix { n: u64; b: Box<u64>; } " ++
  "fn g(a: Box<u64>) -> result: Box<u64> pure { return move a; } " ++
  "fn h(a: Box<u8>) -> result: Box<u8> pure { return move a; } " ++
  "fn second(a: Box<u64>, b: Box<u64>) -> result: Box<u64> pure { return move b; } " ++ f

private def four : List (String × Owned) :=
  [("p", boxes 11 12), ("q", boxes 21 22), ("r", boxes 31 32), ("s", boxes 41 42)]

#eval expectEq "three items keep their own operands"
  (resultInts (boxText <| "fn f(p: Two, q: Two, r: Two, s: Two) -> (x: Box<u8>, y: Box<u64>, z: Box<u8>, w: Box<u64>) pure " ++
    "{ return h(a: move s.right), g(a: move q.left), move p.right, g(a: move r.left); }") four)
  (some [[42], [21], [12], [31]])

-- Operands of one type in one item, and the same callee in the next item.
#eval expectEq "two operands of one type keep their order"
  (resultInts (boxText <| "fn f(p: Two, q: Two, r: Two, s: Two) -> (x: Box<u64>, y: Box<u64>) pure " ++
    "{ return second(a: move p.left, b: move q.left), second(a: move s.left, b: move r.left); }") four)
  (some [[21], [31]])

#eval expectEq "a construction takes its own operands"
  (resultInts (boxText <| "fn f(p: Two, q: Two, r: Two, s: Two) -> (x: Two, y: Box<u64>, z: Box<u8>) pure " ++
    "{ return Two(left: move q.left, right: move p.right), g(a: move s.left), h(a: move r.right); }") four)
  (some [[21, 12], [41], [32]])

/-! A copied field is read where its expression stands, before a later item
ends its owner. -/
#eval expectEq "copied fields and parts of two owners"
  (resultInts (boxText <| "fn f(p: Mix, q: Mix) -> (x: u64, y: Mix, z: Box<u64>) pure " ++
    "{ return p.n, Mix(n: q.n, b: move p.b), g(a: move q.b); }")
    [("p", node [u64 1, box (u64 2)]), ("q", node [u64 3, box (u64 4)])])
  (some [[1], [3, 2], [4]])

/-! The two calls of #2293, run. The first offset is a field of the owner whose
token moves, so it is saved. The elements are 5, 7 and 9. -/
#eval expectEq "two calls that borrow an element and take a token"
  (resultInts ("nocopy struct Token { number: u64; } nocopy struct Slot { k: u64; token: Token; } " ++
    "fn look(at: &u64, token: Token) -> made: u64 reads(at) { return at^ +wrap token.number; } " ++
    "fn f(s: Slot, s2: Slot) -> (a: u64, b: u64) pure { let v = array_filled::<u64, 3>(value: 5_u64); " ++
    "set v[1_u64] = 7_u64; set v[2_u64] = 9_u64; " ++
    "return look(at: &v[s.k], token: move s.token), look(at: &v[1_u64], token: move s2.token); }")
    [("s", node [u64 2, node [u64 100]]), ("s2", node [u64 0, node [u64 200]])])
  (some [[109], [207]])

/-! ## Instances

The parts are copies at a type with copy and moves at the others [FN-2]. The
call between them makes the list one that is evaluated item by item. -/

private def genericText : String :=
  "struct Both<T: drop> { left: T; right: T; } fn one(n: u64) -> result: u64 pure { return n; } " ++
  "fn f<T: drop>(p: Both<T>, q: Both<T>) -> (x: T, n: u64, y: T) pure { return move p.left, one(n: 1_u64), move q.right; }"

#eval expectNone "instances of a list that returns parts" <|
  [("u64", Modules.Fixtures.prim "u64"), ("Box<u64>", Modules.Fixtures.boxOf (Modules.Fixtures.prim "u64"))].filterMap
    fun (at_, actual) =>
      let v := judged (genericInputs genericText actual)
      if v.isEmpty then none else some s!"{at_}: {v}\n"

/-! ## Refusals

Saving each item's operands apart must not hide that one item ended what a
later one uses. Each refused list stands beside the accepted order. -/

private def verdicts : List Program := [
  ("two parts of one owner", "fn f(p: Two) -> (x: Shared<u64>, y: Shared<u8>) pure { return g(a: move p.left), h(a: move p.right); }", ["OWN-17"]),
  ("one part twice", "fn f(p: Two) -> (x: Shared<u64>, y: Shared<u64>) pure { return g(a: move p.left), g(a: move p.left); }", ["OWN-17"]),
  ("a part after its owner", "fn f(p: Two) -> (x: Two, n: u64, y: Shared<u64>) pure { return move p, one(n: 1_u64), g(a: move p.left); }", ["OWN-17"]),
  ("a copy after the part", "fn f(p: Pair) -> (x: Shared<u64>, n: u64) pure { return g(a: move p.h), p.n; }", ["OWN-17"]),
  ("a copy before the part", "fn f(p: Pair) -> (n: u64, x: Shared<u64>) pure { return p.n, g(a: move p.h); }", []),
  ("a reference after the part", "fn f(p: Pair) -> (x: Shared<u64>, n: u64) pure { let r = &p.n; return g(a: move p.h), r^; }", ["REF-2"]),
  ("a reference before the part", "fn f(p: Pair) -> (n: u64, x: Shared<u64>) pure { let r = &p.n; return r^, g(a: move p.h); }", []),
  ("a part through a reference", "fn f(p: &Two, q: Two) -> (x: Shared<u64>, y: Shared<u8>) reads(p) { return g(a: move p^.left), h(a: move q.right); }", ["OWN-1"]),
  ("a copied part with move", "fn f(p: Pair, q: Pair) -> (x: Shared<u64>, n: u64) pure { return g(a: move p.h), one(n: move q.n); }", ["OWN-16"])]

#eval expectNone "lists whose verdict is not the specification's" <| verdicts.filterMap fun (what, text, rules) =>
  let v := verdictOf (parts ++ takeWide ++ takeNarrow ++ "fn one(n: u64) -> result: u64 pure { return n; } " ++ text)
  if v == rules then none else some s!"{what}: {v}, expected {rules}\n"

end Kernel.ReadBodies.Fixtures
