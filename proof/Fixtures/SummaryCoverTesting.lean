import Fixtures.DeclaredPlaces
import Fixtures.LeavingAtomic
import Whitefoot.StateAcceptance

/-!
# More of what a header says of the references each input brings [REF-1]

`HeaderInfo.describesInput` makes the formation of a loop's header refuse a
summary that leaves out what an input brings. Programs the draft accepts must
not be refused for it. Those of `SummaryCover.lean` and
`ReboundReferences.lean` bind a reference again in few steps. Here the reference
goes through several slices, elements of an array of structs or of arrays,
parameters, nested loops that exchange references, joins and value selections,
payloads of several variants, the nodes of a list, `continue` to an outer loop and an atomic
statement's state.

What each run holds is worked out by hand from the draft: a rebinding writes no
storage [REF-1], a write changes the place the reference names then [STATE-3],
and a `match` through a reference binds references [OWN-13]. Each program is
also asked without each location in turn: some header is then not formed.
-/

namespace DeclaredPlaces.SummaryCoverTesting

open Kernel Fixture

private def lines (body : List String) : List String := body.map ("  " ++ ·)
private def loop (n : Nat) (i : String) (body : List String) : List String :=
  [s!"for ({i} in 0_u64..{n}_u64) \{"] ++ lines body ++ ["}"]
private def main (decls : String) (body : List String) : String := program decls (lines body)
private def fn (sig : String) (body : List String) : String :=
  s!"fn work({sig} \{\n" ++ "".intercalate ((lines body).map (· ++ "\n")) ++ "  return 3_u64;\n}\n\n"

private def waits (body : List String) : String :=
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++ "".intercalate ((lines body).map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

private def words := ["let a = 1_u64;", "let b = 2_u64;", "let c = 3_u64;"]
private def readWords := ["let e = a;", "let o = b;", "let u = c;"]
private def four := "let v = array_filled::<u64, 4>(value: 1_u64);"
private def readFour := ["let e = v[0_u64];", "let o = v[1_u64];", "let u = v[2_u64];", "let t = v[3_u64];"]
private def rows := [four, "let w = array_filled::<Array<u64, 4>, 2>(value: v);", "let k = 0_u64;", "let n = 1_u64;"]
private def pairs := ["let p = Pair(left: 1_u64, right: 2_u64);", "let w = array_filled::<Pair, 2>(value: p);"]
private def twoDecl := "struct Two {\n  front: Array<u64, 4>;\n  back: Array<u64, 4>;\n}\n\n"
private def two := [four, "let t = Two(front: v, back: v);"]
private def sideDecl := "enum Side {\n  Near(gap: u64, dist: u64);\n  Far(span: u64);\n}\n\n"
private def matchSide (scrut : String) (near far : List String) := [s!"match {scrut} \{", "  Near(gap: g, dist: d) => {"] ++
  near.map ("    " ++ ·) ++ ["  }", "  Far(span: s) => {"] ++ far.map ("    " ++ ·) ++ ["  }", "}"]

/-- A program with the values its `main` holds at some moment: the binding, its
statement and the value, and the parameters it runs with. -/
structure Trial where
  what : String
  holds : List (String × Nat × Int)
  text : String
  prm : RowParams := params

private def slices : List Trial := [
  { what := "a slice of a slice, kept", holds := [("e", 3, 1), ("o", 4, 9), ("u", 5, 9), ("t", 6, 1)]
    text := main "" ([four, "let r = &v[0_u64..4_u64];"] ++
      loop 2 "i" ["let s = &r^[1_u64..r^.len];", "let q = &s^[0_u64..2_u64];", "set q^[0_u64] = 9_u64;", "set r = s;"] ++ readFour) },
  { what := "a slice of a slice of a slice, sliced again after", holds := [("e", 5, 1), ("o", 6, 9), ("u", 7, 9), ("t", 8, 8)]
    text := main "" ([four, "let r = &v[0_u64..4_u64];"] ++
      loop 2 "i" ["let s = &r^[1_u64..r^.len];", "let q = &s^[0_u64..2_u64];", "set q^[0_u64] = 9_u64;", "set r = &s^[0_u64..s^.len];"] ++
      ["let z = &r^[1_u64..2_u64];", "set z^[0_u64] = 8_u64;"] ++ readFour) },
  { what := "a run of an array that is an element", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 1)]
    text := main "" (rows ++ ["let r = &w[k][0_u64..3_u64];"] ++
      loop 2 "i" ["let s = &r^[1_u64..3_u64];", "set s^[0_u64] = 9_u64;", "set r = &w[n][1_u64..4_u64];"] ++
      ["let e = w[k][1_u64];", "let o = w[n][2_u64];", "let u = w[n][1_u64];"]) },
  { what := "runs of two fields, sliced below their prefix", holds := [("e", 4, 9), ("o", 5, 9), ("u", 6, 9)]
    text := main twoDecl (two ++ ["let r = &t.front[0_u64..2_u64];"] ++
      loop 3 "i" ["set r^[0_u64] = 9_u64;", "if i == 0_u64 {", "  set r = &t.back[0_u64..3_u64];", "} else {", "  set r = &r^[1_u64..r^.len];", "}"] ++
      ["let e = t.front[0_u64];", "let o = t.back[0_u64];", "let u = t.back[1_u64];"]) },
  { what := "an element of a run below a prefix, kept", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 9)]
    text := main twoDecl (two ++ ["let k = 1_u64;", "let r = &t.front[1_u64..3_u64];", "let x = &k;"] ++
      loop 3 "i" ["set x^ = 9_u64;", "set x = &r^[0_u64];", "set r = &t.back[1_u64..3_u64];"] ++
      ["let e = k;", "let o = t.front[1_u64];", "let u = t.back[1_u64];"]) } ]

private def elements : List Trial := [
  { what := "two fields of an array's elements", holds := [("e", 4, 9), ("o", 5, 9), ("u", 6, 2)]
    text := main pairDecl (pairs ++ ["let x = &w[0_u64].left;"] ++
      loop 2 "i" ["set x^ = 9_u64;", "set x = &w[i].right;"] ++
      ["let e = w[0_u64].left;", "let o = w[0_u64].right;", "let u = w[1_u64].right;"]) },
  { what := "an element and a field of another reference to it", holds := [("e", 5, 9), ("o", 6, 9), ("u", 7, 1)]
    text := main pairDecl (pairs ++ ["let h = &w[0_u64];", "let x = &h^.left;"] ++
      loop 2 "i" ["set x^ = 9_u64;", "set h = &w[1_u64];", "set x = &h^.right;"] ++
      ["let e = w[0_u64].left;", "let o = w[1_u64].right;", "let u = w[1_u64].left;"]) },
  { what := "an element of an element", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 1)]
    text := main "" (rows ++ ["let x = &w[k][3_u64];"] ++
      loop 2 "i" ["set x^ = 9_u64;", "let y = &w[n];", "set x = &y^[i];"] ++
      ["let e = w[k][3_u64];", "let o = w[n][0_u64];", "let u = w[n][1_u64];"]) } ]

private def parameters : List Trial := [
  { what := "fields of two parameters in nested loops", holds := [("e", 3, 9), ("o", 4, 9), ("u", 5, 3), ("t", 6, 9)]
    text := main (pairDecl ++ fn "a: &Pair, b: &Pair) -> made: u64 writes(a), writes(b)" (["let x = &a^.left;"] ++
        loop 2 "i" (loop 2 "j" ["set x^ = 9_u64;", "set x = &b^.right;"] ++ ["set x = &a^.right;"])))
      ["let p = Pair(left: 1_u64, right: 2_u64);", "let q = Pair(left: 3_u64, right: 4_u64);", "work(a: &p, b: &q);",
       "let e = p.left;", "let o = p.right;", "let u = q.left;", "let t = q.right;"] },
  { what := "the parameter itself", holds := [("e", 4, 9), ("o", 5, 9)]
    text := main (fn "a: &u64, b: &u64) -> made: u64 writes(a), writes(b)" (loop 2 "i" ["set a^ = 9_u64;", "set a = &b^;"]))
      (words ++ ["work(a: &a, b: &b);"] ++ readWords) },
  { what := "a parameter that goes through its own part", holds := [("e", 2, 9), ("o", 3, 9), ("u", 4, 9), ("t", 5, 1)]
    text := main (fn "part: &[u64]) -> made: u64 writes(part)" (["let x = &part^[0_u64];"] ++
        loop 3 "i" ["set x^ = 9_u64;", "set part = &part^[1_u64..part^.len];", "set x = &part^[0_u64];"]))
      ([four, "work(part: &v[0_u64..4_u64]);"] ++ readFour) },
  { what := "a parameter and a binding", holds := [("e", 4, 9)]
    text := main (fn "a: &u64) -> made: u64 writes(a)" (["let m = 5_u64;", "let x = &m;"] ++
        loop 2 "i" ["set x^ = 9_u64;", "set x = a;"])) (words ++ ["work(a: &a);"] ++ readWords) } ]

private def flows : List Trial := [
  { what := "references exchanged in both of two loops", holds := [("e", 8, 4), ("o", 9, 9), ("u", 10, 9)]
    text := main "" (words ++ ["let x = &a;", "let y = &b;", "let z = &c;"] ++
      loop 2 "i" (loop 2 "j" ["set x^ = 9_u64;", "let t = x;", "set x = y;", "set y = t;"] ++ ["let r = y;", "set y = z;", "set z = r;"]) ++
      ["set x^ = 4_u64;"] ++ readWords) },
  { what := "references handed on through three", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 9)]
    text := main "" (words ++ ["let x = &a;", "let y = &b;"] ++
      loop 3 "i" ["set x^ = 9_u64;", "set x = y;", "set y = &c;"] ++ readWords) },
  { what := "a join, then another rebinding", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 3)]
    text := main "" (words ++ ["let x = &a;", "let z = &a;"] ++
      loop 2 "i" ["set z^ = 9_u64;", "if i == 0_u64 {", "  set x = &b;", "} else {", "  set x = &c;", "}", "set z = x;", "set x = &a;"] ++ readWords) },
  { what := "a value selection of references", holds := [("e", 5, 9), ("o", 6, 9), ("u", 7, 9)]
    text := main "" (words ++ ["let x = &a;"] ++
      loop 3 "i" ["set x^ = 9_u64;", "let t = if i == 0_u64 {", "  give &b;", "} else {", "  give &c;", "}", "set x = t;"] ++ readWords) },
  { what := "a continue on one arm", holds := [("e", 5, 9), ("o", 6, 9), ("u", 7, 9)]
    text := main "" (words ++ ["let x = &a;"] ++
      loop 3 "i" ["set x^ = 9_u64;", "if i == 0_u64 {", "  set x = &b;", "  continue;", "}", "set x = &c;"] ++ readWords) },
  { what := "a continue of the outer loop", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 3)]
    text := main "" (words ++ ["let x = &a;", "let n = 0_u64;", "loop @outer {", "  set x^ = 9_u64;", "  if n == 2_u64 {", "    break;", "  }",
      "  loop {", "    set n = n + 1_u64;", "    set x = &b;", "    continue @outer;", "  }", "}"] ++ readWords) },
  { what := "two inner loops in a row", holds := [("e", 5, 9), ("o", 6, 9), ("u", 7, 9)]
    text := main "" (words ++ ["let x = &a;"] ++
      loop 2 "i" (loop 1 "j" ["set x^ = 9_u64;", "set x = &b;"] ++ loop 1 "k" ["set x^ = 9_u64;", "set x = &c;"]) ++ readWords) },
  { what := "a binding of the body on one arm, and back", holds := [("e", 5, 1), ("o", 6, 9), ("u", 7, 3)]
    text := main "" (words ++ ["let x = &a;"] ++
      loop 2 "i" ["let t = 5_u64;", "if i == 0_u64 {", "  set x = &t;", "}", "set x^ = 9_u64;", "set x = &b;"] ++ readWords) },
  { what := "the state of an atomic statement", holds := [("e", 5, 9), ("o", 6, 2)]
    text := waits (words ++ ["let cell = shared_new::<u64>(value: 3_u64);", "atomic value = &cell {", "  let x = &a;"] ++
      lines (loop 2 "i" ["set x^ = 9_u64;", "set x = &value^;"]) ++ ["}"] ++ readWords)
    prm := LeavingAtomic.withVariants [("main", binderName "cell" [3])] } ]

private def variants : List Trial := [
  { what := "payloads of two variants", holds := [("e", 4, 9), ("k", 1, 9)]
    text := main sideDecl (["let m = Near(gap: 1_u64, dist: 2_u64);", "let k = 5_u64;", "let x = &k;"] ++
      loop 2 "i" (["set x^ = 9_u64;"] ++ matchSide "&m" ["set x = g;"] ["set x = s;"]) ++
      ["let e = m.Near.gap;"]) },
  { what := "a variant replaced under the reference", holds := [("f", 7, 8), ("e", 8, 9)]
    text := main sideDecl (["let m = Near(gap: 1_u64, dist: 2_u64);", "let n = Far(span: 5_u64);", "let k = 5_u64;", "let x = &k;"] ++
      loop 2 "i" (["set x^ = 9_u64;", "set m = n;"] ++ matchSide "&m" ["set x = d;"] ["set x = s;"]) ++
      ["set x^ = 8_u64;", "let z = 0_u64;", "let f = m.Far.span;", "let e = k;"]) },
  { what := "payloads at two depths", holds := [("e", 4, 9), ("o", 5, 5)]
    text := main (choiceDecl ++ pairDecl ++ deepDecl) (["let d = deepen(count: 6_u64);", "let k = 1_u64;", "let x = &k;"] ++
      loop 2 "i" (["set x^ = 9_u64;", "match &d {", "  Flat() => {", "  }", "  Nested(inner: c, pair: q) => {", "    set x = &q^.left;",
        "    match c^ {", "      Missing() => {", "      }", "      Taken(amount: g, spare: s) => {", "        set x = s;", "      }", "    }", "  }", "}"]) ++
      ["let e = d.Nested.inner.Taken.spare;", "let o = d.Nested.pair.left;"]) } ]

/-! A cursor that goes down a list it does not know the length of. The
fixture's types have no box, so the tail lies in the node itself, which the
language refuses of a declared type; the steps down to a node are those of a
boxed one but for the field that unboxes it. -/

private def chainDecl := "enum Chain {\n  End();\n  Next(stamp: u64, tail: Chain);\n}\n\n"
private def chain := ["let z = End();", "let y = Next(stamp: 3_u64, tail: z);", "let w = Next(stamp: 2_u64, tail: y);",
  "let c = Next(stamp: 1_u64, tail: w);"]
private def descend (before : List String) := loop 2 "i" (before ++
  ["match x^ {", "  End() => {", "  }", "  Next(stamp: s, tail: r) => {", "    set s^ = 9_u64;", "    set x = r;", "  }", "}"])
private def readChain := ["let e = c.Next.stamp;", "let o = c.Next.tail.Next.stamp;", "let u = c.Next.tail.Next.tail.Next.stamp;"]

private def descents : List Trial := [
  { what := "a cursor down a list", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 3)]
    text := main chainDecl (chain ++ ["let x = &c;"] ++ descend [] ++ readChain) },
  { what := "a cursor and the node before it", holds := [("e", 8, 9), ("o", 9, 7), ("u", 10, 3)]
    text := main chainDecl (chain ++ ["let x = &c;", "let a = &c;"] ++ descend ["set a = x;"] ++ ["set a^.Next.stamp = 7_u64;"] ++ readChain) },
  { what := "a cursor down a parameter", holds := [("e", 5, 9), ("o", 6, 9), ("u", 7, 3)]
    text := main (chainDecl ++ fn "list: &Chain) -> made: u64 writes(list)" (["let x = list;"] ++ descend []))
      (chain ++ ["work(list: &c);"] ++ readChain) } ]

/-! Arms no run takes, whose input the final states leave out [STATE-4] and the
settling pass, which derives nothing, does not. -/

private def untaken : List Trial := [
  { what := "an arm never taken", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 3)]
    text := main "" (words ++ ["let k = 1_u64;", "let x = &a;"] ++
      loop 2 "i" ["set x^ = 9_u64;", "set x = &b;", "if k == 0_u64 {", "  set x = &c;", "}"] ++ readWords) },
  { what := "a next header never reached", holds := [("e", 6, 9), ("o", 7, 9), ("u", 8, 3)]
    text := main "" (words ++ ["let k = 1_u64;", "let x = &a;"] ++
      loop 2 "i" ["set x^ = 9_u64;", "if k == 0_u64 {", "  set x = &c;", "  continue;", "}", "set x = &b;"] ++ readWords) } ]

private def isHeader (q : SPt) : Bool := q.tag == "header"

/-- The headers of a code that are not formed. -/
private def unformedHeaders {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SPt :=
  let states := Kernel.statesOf c derives
  (unformedSteps c derives states).filter isHeader

/-- Each code with one location less in one summary, by what was taken. -/
private def lessOne {σ : StateSetting} (c : SrcCode σ) : List (String × SrcCode σ) :=
  c.table.flatMap fun (p, i) => match i with
    | .header e acts h => h.summaries.zipIdx.flatMap fun ((r, ls), k) =>
      (List.range ls.length).map fun n =>
        let h' := { h with summaries := h.summaries.zipIdx.map fun ((r, ls), j) => (r, if j == k then ls.eraseIdx n else ls) }
        (s!"{r} at {p.pos}, location {n}",
         { c with table := c.table.map fun (q, i) => (q, if q == p then .header e acts h' else i) })
    | _ => []

private def Trial.failures (t : Trial) (controlled : Bool := true) : List String :=
  problems t.what t.text none t.prm ++ unfinished t.what t.text t.prm ++
    (t.holds.filterMap fun (x, at_, n) =>
      if endHolds t.text x [at_] n t.prm then none else some s!"{t.what}: {x} never holds {n}") ++
    match treeOf t.text with
    | none => []
    | some tree =>
      let c := symOf tree none t.prm
      let less := lessOne c
      (if less.isEmpty then [s!"{t.what}: no header has a summary"] else []) ++
        if controlled then less.filterMap fun (what, c') =>
          if (unformedHeaders c' srcDerives).isEmpty then some s!"{t.what}: formed without {what}" else none
        else []

private def report (what : String) (ts : List Trial) (controlled : Bool := true) : IO Unit := do
  let bad := ts.flatMap (Trial.failures (controlled := controlled))
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

#eval report "slices" slices
#eval report "elements" elements
#eval report "parameters" parameters
#eval report "flows" flows
#eval report "variants" variants
#eval report "descents" descents
#eval report "arms never taken" untaken (controlled := false)

end DeclaredPlaces.SummaryCoverTesting
