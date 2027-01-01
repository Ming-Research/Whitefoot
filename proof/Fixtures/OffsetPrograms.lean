import Fixtures.ReadBodyRows

/-!
# Source programs with an operand inside a subscript (#2145)

The bodies here come from the source reader, with no handwritten offset. The
construct table's rows, run on the machine, are the reference for the order of
the reads. The verdicts follow [EXEC-3, OP-12, OWN-17, REF-2, OWN-7] and the
conformance cases named beside them.
-/

namespace OffsetPrograms

open Kernel Kernel.ReadBodies Kernel.ReadBodies.Fixtures
open Kernel.Modules.Fixtures.Forms (headText mainText)
open OwnFixture (expectEq expectNone)

local instance : DecidableEq Ty := Ty.decEq

/-! ## The order of the reads, against the rows -/

private def f (row body : String) (result : String := "result: u64") : String :=
  s!"fn f(xs: &Array<u64, 4>, r: &u64) -> {result} {row} \{ {body} } "

private def reading := f "reads(xs), reads(r)"
private def writing := f "reads(xs), writes(xs), reads(r)"

/-- `xs` holds 1 in every slot, and `r` names a zero. -/
private def called (fns : String) (call : String := "let x = f(xs: &xs, r: &i);") : String :=
  withMain fns ("let xs = array_filled::<u64, 4>(value: 1_u64); let i = 0_u64; " ++ call)

private def second := "fn g(a: u64, n: u64) -> result: u64 pure { return n; } "

private def runs : List (String × String) := [
  ("four levels", called (reading "return xs^[xs^[xs^[r^]]];")),
  ("two operands of an operation", called (reading "return xs^[r^] +wrap xs^[xs^[r^]];")),
  ("a condition", called (reading "if xs^[r^] < xs^[xs^[r^]] { return 0_u64; } return 1_u64;")
    ("let x = f(xs: &xs, r: &i); let ys = array_filled::<u64, 4>(value: 1_u64); set ys[1_u64] = 2_u64; " ++
     "let y = f(xs: &ys, r: &i);")),
  ("an integer match", called (reading "match xs^[xs^[r^]] { 1_u64 => { return 0_u64; } else => { } } return 1_u64;")
    ("let x = f(xs: &xs, r: &i); let ys = array_filled::<u64, 4>(value: 0_u64); let y = f(xs: &ys, r: &i);")),
  ("two results", called (f "reads(xs), reads(r)" "return xs^[r^], xs^[xs^[r^]];" "(a: u64, b: u64)")
    "let (x, y) = f(xs: &xs, r: &i);"),
  ("a counted loop", called (reading "let s = 0_u64; for (i in 0_u64 .. 2_u64) { set s = xs^[xs^[i]]; } return s;")),
  ("two value arguments", called (second ++ reading "return g(a: xs^[r^], n: xs^[xs^[r^]]);")),
  ("a borrow before a value", called ("fn g(p: &u64, n: u64) -> result: u64 reads(p) { return p^; } " ++
    reading "return g(p: &xs^[r^], n: xs^[xs^[r^]]);")),
  ("a value after a move", withMain
    ("fn g(s: Shared<u64>, n: u64) -> result: u64 pure { return n; } " ++
     "fn f(j: Shared<u64>, xs: &Array<u64, 4>, r: &u64) -> result: u64 reads(xs), reads(r) " ++
     "{ return g(s: move j, n: xs^[r^]); }")
    ("let a = shared_new::<u64>(value: 1_u64); let xs = array_filled::<u64, 4>(value: 1_u64); " ++
     "let i = 0_u64; let x = f(j: move a, xs: &xs, r: &i);")),
  ("an assignment's target", called (writing "set xs^[xs^[r^]] = xs^[r^]; return xs^[r^];")),
  ("a target after its call", called (second ++ writing "set xs^[xs^[r^]] = g(a: xs^[r^], n: 2_u64); return xs^[r^];")),
  ("an update's target and later argument", called (second ++
    writing "set xs^[xs^[r^]] = g(a: xs^[xs^[r^]], n: xs^[r^]); return xs^[r^];")),
  ("an exchange", called (writing "swap(first: &xs^[r^], second: &xs^[xs^[r^]]); return xs^[r^];")),
  ("both endpoints and a captured length", called
    (reading "let t = &xs^[r^..xs^[0_u64]]; return xs^[t^.len];")),
  ("an operand below a range", called (reading "let t = &xs^[0_u64..2_u64]; return t^[t^[r^]];")),
  ("two composite positions", withMain
    ("fn f(m: &Array<Array<u64, 2>, 2>, r: &u64) -> result: u64 reads(m), reads(r) " ++
     "{ return m^[m^[0_u64][r^]][m^[r^][0_u64]]; }")
    ("let row = array_filled::<u64, 2>(value: 1_u64); let m = array_filled::<Array<u64, 2>, 2>(value: row); " ++
     "let i = 0_u64; let x = f(m: &m, r: &i);"))]

#eval expectNone "rows that differ from a node with a composite offset" <| runs.flatMap fun (what, text) =>
  (compared text).map fun d => s!"{what}: {d}\n"

/-! ## Verdicts, with answers that hold of the written offsets -/

private def literal? (a : Tree) : Option Nat :=
  match a.tokens.map (·.text) with
  | [x] => ((x.splitOn "_").head?).bind String.toNat?
  | _ => none

/-- Literals compare by value. Other offsets are unrelated, or, where
`distinct`, two spelled differently hold different values. Bounds hold. -/
private def answer (captures : List (Sym × SPos × Nat × Tree)) (distinct : Bool) : Query Ty → Bool :=
  let atom := fun i => (captures.find? (·.1 == i)).map (·.2.2.2)
  let value := fun i => (atom i).bind literal?
  let compare := fun (a b : Sym) (p : Nat → Nat → Bool) => match value a, value b with
    | some m, some n => p m n
    | _, _ => false
  fun
    | .ne a b => match value a, value b with
      | some m, some n => m != n
      | _, _ => distinct && (atom a).map (·.tokens.map (·.text)) != (atom b).map (·.tokens.map (·.text))
    | .lt a b => compare a b fun m n => decide (m < n)
    | .le a b => value a == some 0 || compare a b fun m n => decide (m ≤ n)
    | .apart .. => false
    | _ => true

private def rulesOf (text : String) (distinct : Bool) : List String :=
  match inputsFrom (headText ++ text ++ mainText) with
  | none => ["no program"]
  | some inp => match readBodies inp with
    | .error us => [showUnread us]
    | .ok r =>
      let pr := fun k (_ : Nat) => answer ((((r.parts[k]?).bind (·.2)).map (·.captures)).getD []) distinct
      ((checkOwnership inp.tc pr r.prog).map (·.rule)).eraseDups

private def decls : String :=
  "const codes: Array<u64, 3> = [0_u64, 1_u64, 2_u64]; struct Row { pos: u64; link: Box<u64>; } " ++
  "fn take(s: Row, n: u64) -> result: u64 pure { return n; } " ++
  "fn borrow(s: Row, n: &u64) -> result: u64 pure { return 0_u64; } " ++
  "fn range(s: Row, n: &[u64]) -> result: u64 pure { return 0_u64; } " ++
  "fn keep(old: Row, seen: u64) -> result: Row pure { return move old; } " ++
  "fn keeps(old: Row, seen: &u64) -> result: Row pure { return move old; } " ++
  "fn kept(old: Row, seen: &[u64]) -> result: Row pure { return move old; } " ++
  "fn one(old: Row, seen: &Row) -> result: Row pure { return move old; } " ++
  "fn over(old: Row, seen: &[Row]) -> result: Row pure { return move old; } " ++
  "fn hold(old: Box<Array<u64, 2>>, seen: &[u64]) -> result: Box<Array<u64, 2>> pure { return move old; } "

private def body (text : String) : String :=
  "fn f(v: Array<Row, 2>, w: Array<Box<Array<u64, 2>>, 2>, s: Row, t: Row, a: Array<u64, 3>, i: u64, j: u64) -> result: unit pure { " ++
    text ++ " return unit; }"

/-- What a program shows, its body, and its rules where i and j are unrelated
and where they are proved different. -/
private def verdicts : List (String × String × List String × List String) := [
  -- [EXEC-3, OWN-17] an earlier argument has taken the owner.
  ("a direct read after a move", "let x = take(s: move s, n: a[s.pos]);", ["OWN-17"], ["OWN-17"]),
  ("a nested read after a move", "let x = take(s: move s, n: a[a[s.pos]]);", ["OWN-17"], ["OWN-17"]),
  ("the same reads of another owner", "let x = take(s: move s, n: a[a[t.pos]]);", [], []),
  ("a borrow after a move", "let x = borrow(s: move s, n: &a[s.pos]);", ["OWN-17"], ["OWN-17"]),
  ("an upper endpoint after a move", "let x = range(s: move s, n: &a[0_u64..s.pos]);", ["OWN-17"], ["OWN-17"]),
  ("an upper endpoint of another owner", "let x = range(s: move s, n: &a[0_u64..t.pos]);", [], []),
  ("a nested read through an ended reference", "let r = &s.pos; let x = take(s: move s, n: a[a[r^]]);", ["REF-2"], ["REF-2"]),
  -- [SET-1] the target's offsets follow the right side.
  ("a target after the move of its offset", "let r = &s.pos; set a[r^] = take(s: move s, n: 0_u64);", ["REF-2"], ["REF-2"]),
  ("a target after another move", "let r = &s.pos; set a[r^] = take(s: move t, n: 0_u64);", [], []),
  ("a direct target after the move", "set a[s.pos] = take(s: move s, n: 0_u64);", ["OWN-17"], ["OWN-17"]),
  -- own1-neg-update-reads-a-length-of-an-unproved-slot-for-a-later-index
  ("an update, a borrow, the same slot", "set v[i] = keeps(old: move v[i], seen: &codes[v[i].pos]);", ["OWN-17"], ["OWN-17"]),
  ("an update, a borrow, another slot", "set v[i] = keeps(old: move v[i], seen: &codes[v[j].pos]);", ["OWN-17"], []),
  -- own1-neg-update-reads-the-length-of-an-unproved-slot-for-a-later-range
  ("an update, an endpoint", "set v[i] = kept(old: move v[i], seen: &codes[0_u64..v[j].pos]);", ["OWN-17"], []),
  ("an offset saved before the update", "let n = v[j].pos; set v[i] = keeps(old: move v[i], seen: &codes[n]);", [], []),
  -- own1-neg-update-reads-a-length-through-the-window-of-its-slot
  ("an update, through its array", "let r = &v; set v[i] = keeps(old: move v[i], seen: &codes[r^[j].pos]);", ["OWN-17"], []),
  -- ref2-neg-update-reads-a-length-through-a-reference-to-an-unproved-slot-for-a-later-range
  ("an update, through a slot", "let r = &v[j]; set v[i] = keeps(old: move v[i], seen: &codes[r^.pos]);", ["REF-2"], []),
  -- `past` of own1-pos-update-reads-a-field-of-another-slot-through-a-range
  ("an update, through a range past it", "let p = &v[1_u64..2_u64]; set v[0_u64] = kept(old: move v[0_u64], seen: &codes[0_u64..p^[0_u64].pos]);", [], []),
  ("an update at a composite target", "set v[a[i]] = keeps(old: move v[a[i]], seen: &codes[a[j]]);", [], []),
  -- [EFF-5.2] leaves an unproved slot of a value to the call's comparison.
  ("an update, a value, another slot", "set v[i] = keep(old: move v[i], seen: codes[v[j].pos]);", [], []),
  ("a borrow, literal slots alike", "set v[0_u64] = keeps(old: move v[0_u64], seen: &codes[v[0_u64].pos]);", ["OWN-17"], ["OWN-17"]),
  ("a value, literal slots apart", "set v[0_u64] = keep(old: move v[0_u64], seen: codes[v[1_u64].pos]);", [], [])]

private def wrong (cases : List (String × String × List String × List String)) : List String :=
  cases.flatMap fun (what, text, plain, apart) => [(false, plain), (true, apart)].filterMap fun (distinct, rules) =>
    let v := rulesOf (decls ++ body text) distinct
    if v == rules then none else some s!"{what}, distinct {distinct}: {v}\n"

#eval expectNone "composite offsets whose verdict is not the specification's" (wrong verdicts)

/- [REF-2] A consumption ends a reference whose path or a prefix of it is
consumed. One slot is neither the range nor a prefix of it, so the range
stays valid. The last program has no composite offset. -/
#eval expectNone "a range over the taken slot whose verdict is not the specification's" (wrong [
  -- own1-neg-update-reads-a-field-of-its-taken-slot-through-a-range
  ("an update, through a range", "let p = &v[0_u64..2_u64]; set v[0_u64] = kept(old: move v[0_u64], seen: &codes[0_u64..p^[0_u64].pos]);", ["OWN-17"], ["OWN-17"]),
  -- own1-neg-update-of-a-slot-through-a-range-reads-a-field-of-an-unproved-slot,
  -- and `through` of own1-pos-update-reads-a-field-of-another-slot-through-a-range
  ("an update and a read through one range", "let p = &v[0_u64..2_u64]; set p^[i] = kept(old: move p^[i], seen: &codes[0_u64..p^[j].pos]);", ["OWN-17"], []),
  -- `length` of the same accepted case
  ("the range's length as an endpoint", "let p = &v[0_u64..2_u64]; set v[0_u64] = kept(old: move v[0_u64], seen: &codes[0_u64..p^.len]);", [], []),
  ("the range's length as a value", "let p = &v[0_u64..2_u64]; set v[0_u64] = keep(old: move v[0_u64], seen: p^.len);", [], [])])

/- [REF-2, OP-12] A reference a later argument forms names a place that exists
only where it is told from the taken slot [OWN-7], though the callee's empty
row compares nothing. A place known to be the taken slot's is OWN-17's. -/
#eval expectNone "a later borrow whose verdict is not the specification's" (wrong [
  -- ref2-neg-update-forms-a-later-reference-through-a-range-over-its-slot
  ("a borrow through a range over the slot", "let part = &w[0_u64..2_u64]; set w[0_u64] = hold(old: move w[0_u64], seen: &part^[0_u64].inner[0_u64..2_u64]);", ["REF-2"], ["REF-2"]),
  -- ref2-pos-update-beside-references-through-a-range-past-its-slot
  ("a borrow through a range past the slot", "let part = &w[1_u64..2_u64]; set w[0_u64] = hold(old: move w[0_u64], seen: &part^[0_u64].inner[0_u64..2_u64]);", [], []),
  ("an update and a borrow through one range", "let part = &w[0_u64..2_u64]; set part^[i] = hold(old: move part^[i], seen: &part^[j].inner[0_u64..2_u64]);", ["REF-2"], []),
  -- ref2-neg-update-forms-a-later-reference-to-an-unproved-slot: one slot is
  -- no run, so a place that may equal the target already ends it.
  ("a direct borrow of a slot", "set v[i] = one(old: move v[i], seen: &v[j]);", ["REF-2"], []),
  ("a direct borrow in a slot", "set w[i] = hold(old: move w[i], seen: &w[j].inner[0_u64..2_u64]);", ["REF-2"], []),
  -- own1-neg-update-forms-a-later-reference-in-its-taken-field
  ("a direct borrow in the taken slot", "set w[0_u64] = hold(old: move w[0_u64], seen: &w[0_u64].inner[0_u64..2_u64]);", ["OWN-17"], ["OWN-17"]),
  -- The taken slot is neither the range nor a prefix of it.
  ("the range itself, bound before", "let part = &v[0_u64..2_u64]; set v[0_u64] = over(old: move v[0_u64], seen: part);", [], []),
  ("the range itself, formed in the argument", "set v[0_u64] = over(old: move v[0_u64], seen: &v[0_u64..2_u64]);", [], [])])

/- [EFF-5.2] A range that outlives the take still reaches the taken slot.
Chapter 7 leaves an unproved slot of a value argument to the comparison of
the arguments, which must then refuse it. After the update the slot holds a
value again and the range was never ended [REF-2, OP-12]. -/
private def valueThroughRange (text : String) : Option (List (List String × Bool)) := do
  let inp ← inputsFrom (headText ++ decls ++ body ("let p = &v[0_u64..2_u64]; " ++ text) ++ mainText)
  let r ← (readBodies inp).toOption
  return [false, true].map fun distinct =>
    let pr := fun k (_ : Nat) => answer ((((r.parts[k]?).bind (·.2)).map (·.captures)).getD []) distinct
    (((checkOwnership inp.tc pr r.prog).map (·.rule)).eraseDups, programArgsApart inp.tc pr r.prog)

#eval expectEq "a value read through a range that outlives the take"
  (["set p^[i] = keep(old: move p^[i], seen: p^[j].pos);",
    "set p^[i] = keep(old: move p^[i], seen: codes[p^[j].pos]);",
    "set v[i] = keep(old: move v[i], seen: 0_u64); let n = p^[j].pos;"].map valueThroughRange)
  [some [([], false), ([], true)], some [([], false), ([], true)], some [([], true), ([], true)]]

/- [OWN-17] Two equal literals select one slot, so the value read is in the
taken target whatever the argument's mode. The compiler agrees:
`CapturedIndex::provably_same` in `compiler/src/semantic/places.rs` decides
literals by value, and `check_commit_places_live` then refuses the read. -/
#eval expectEq "a value read of the taken literal slot"
  (rulesOf (decls ++ body "set v[0_u64] = keep(old: move v[0_u64], seen: codes[v[0_u64].pos]);") false) ["OWN-17"]

end OffsetPrograms
