import Fixtures.StateJudgments

/-!
# Which invariants are formed, in places the first programs leave out (#2029)

What each program expects is read from the specification alone:

- the roots of a loop header's invariant are the bindings live before the loop
  and the loop's counter, and those of an invariant statement the bindings live
  where it stands. Both also admit named consts and const generics [REL-3, REL-5];
- a range clause's variable is a lexical name, so it may not repeat an earlier
  variable of its clause, which is in scope at it, nor shadow a value that is
  live there, while disjoint expired scopes may reuse a spelling and a value
  may take a function's name [TYPE-6];
- `entry` and `unchanged` appear only in a postcondition [MSR-3], a referent is
  selected of a reference, and a product has a constant factor [REL-1];
- a reference a loop does not rebind on a way to its next iteration has at each
  iteration the version it entered with [REF-1, STATE-3, STATE-5], so its loop
  is formed.

A refused program differs from its accepted control in the fault alone. The
refusals the other judgments give are counted apart, so a refusal here is the
formation's; they give none but where a statement reads a name that has no
value there.
-/

namespace InvariantFormationTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

/-- A program and whether the formation of its invariants refuses it. -/
structure Asked where
  what : String
  text : String
  refused : Bool := false
  /-- Whether the faulty relation is over a name with no value there, so that
  the statement's own obligation is not derived either [REL-6]. -/
  valueless : Bool := false

/-- What differs from what a program expects: refusals of the formation, any
refusal of another judgment, and any step that is not formed. -/
def Asked.problems (a : Asked) : List String :=
  match treeOf a.text with
  | none => [s!"{a.what}: the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    let states := statesOf c srcDerives
    let others := (rowRejections sp c srcDerives).length + (subscriptRejections c srcDerives).length +
      (rangeRejections c srcDerives).length + (exitRejections sp src c srcDerives).length +
      (invariantRejections c srcDerives).length + (typeInvariantRejections c srcDerives).length +
      (entryRejections c srcDerives).length
    let formation := (stateRejections sp src c srcDerives).length - others
    (if (formation != 0) == a.refused then []
      else [s!"{a.what}: the formation refuses {formation}, and is to {if a.refused then "refuse it" else "accept it"}"]) ++
    (if (others != 0) == a.valueless then [] else [s!"{a.what}: the other judgments refuse {others}"]) ++
    (unformedSteps c srcDerives states).map (fun p => s!"{a.what}: the step to {p.fn} at {p.pos}, phase {p.phase}, is not formed") ++
    (incompleteFlow prm src c states).map fun p => s!"{a.what}: {p.fn} at {p.pos}, phase {p.phase}: the code does not go on"

def lines (body : List String) : List String := body.map ("  " ++ ·)

/-- A counted loop, with the header's invariants. -/
def loop (i : String) (invariants body : List String) : List String :=
  ["for (", "  " ++ ",\n    ".intercalate (s!"{i} in 0_u64..2_u64" :: invariants.map ("invariant " ++ ·)), ") {"] ++
    lines body ++ ["}"]

/-- The function the programs are, of two values and a reference it may write. -/
def of (what : String) (body : List String) (refused : Bool := false) (decls : String := "")
    (valueless : Bool := false) : Asked :=
  { what, refused, valueless
    text := fnProgram "work(a: u64, p: &u64) -> r: u64 writes(p)" ["requires a <= 3_u64", "requires p^ <= 3_u64"] (body ++ ["return 0_u64;"]) decls }

/-- The same body with the fault and without it. -/
def pair (what : String) (body : String → List String) (fault control : String) (decls : String := "")
    (valueless : Bool := false) : List Asked :=
  [of what (body fault) true decls valueless, of (what ++ ", the control") (body control) false decls]

def nothing : List String := ["let u = 1_u64;"]

/-! ## A range clause's variables [TYPE-6, REL-3] -/

def variables : List Asked :=
  pair "a variable named as the loop's counter"
    (fun x => loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) "i" "j" ++
  pair "a variable named as an earlier one of its clause"
    (fun x => loop "i" [s!"forall low(j in 0_u64..2_u64, {x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) "j" "k" ++
  pair "a second variable named as a parameter"
    (fun x => loop "i" [s!"forall low(j in 0_u64..2_u64, {x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) "a" "k" ++
  pair "a variable named as a local reference"
    (fun x => ["let q = p;"] ++ loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) "q" "k" ++
  -- The binding stays live to the end of its block, whatever it holds.
  pair "a variable named as a binding moved from"
    (fun x => ["let s = make_purse(first: 6_u64);", "let t = move s;"] ++
      loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) "s" "k" purseDecl ++
  [of "a variable named as an earlier loop's counter" (loop "i" [] nothing ++
      loop "j" ["forall low(i in 0_u64..2_u64): i <= 2_u64"] nothing),
   of "a variable named as a binding of a block that ended" (["if a == 1_u64 {", "  let t = 4_u64;", "}"] ++
      loop "i" ["forall low(t in 0_u64..2_u64): t <= 2_u64"] nothing),
   of "a variable named as a binding of the body" (loop "i" ["forall low(u in 0_u64..2_u64): u <= 2_u64"] nothing),
   of "a variable of two clauses of a header" (loop "i"
      ["forall low(j in 0_u64..2_u64): j <= 2_u64", "forall high(j in 0_u64..3_u64): j <= 3_u64"] nothing),
   of "a variable named as a function" (loop "i" ["forall low(work in 0_u64..2_u64): work <= 2_u64"] nothing)]

/-- A binding a started call will deliver is live once its statement is
complete, though it is joined only at its use [TYPE-6, WAIT-3]. -/
def pending (x : String) (refused : Bool) : Asked :=
  { what := s!"a variable {x} beside a started call's binding q", refused
    text := program ("fn hand(a: u64) -> r: u64 pure waits {\n  return a;\n}\n\nfn work() -> r: u64 pure waits {\n" ++
      String.join ((["let n = 2_u64;", "let q = spawn hand(a: n);"] ++
        loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing ++ ["let t = q;", "return t;"]).map
          ("  " ++ · ++ "\n")) ++ "}\n\n") [] }

/-! ## Where a binding is visible [TYPE-6]

A local binding is visible after its complete statement through the end of its
block, and an arm's binder in its arm's body, so a variable may have the name of
a binding only outside that. -/

def visible : List Asked :=
  let low := fun (x : String) => loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing
  let matched := fun (inside after : List String) => ["let c = choose(count: 3_u64);", "match c {", "  Missing() => {"] ++
    lines (lines after) ++ ["  }", "  Taken(amount: x, spare: y) => {"] ++ lines (lines inside) ++ ["  }", "}"]
  pair "a variable named as a binding of an enclosing block"
    (fun x => ["if a == 1_u64 {", "  let t = 4_u64;"] ++ lines (["if a == 1_u64 {"] ++ lines (low x) ++ ["}"]) ++ ["}"]) "t" "k" ++
  pair "a variable named as an outer loop's counter" (fun x => loop "o" [] (low x)) "o" "k" ++
  pair "a variable named as its arm's binder" (fun x => matched (low x) nothing) "x" "k" choiceDecl ++
  [of "a variable named as another arm's binder" (matched nothing (low "x")) false choiceDecl,
   of "a variable named as an arm's binder after the match" (matched nothing nothing ++ low "x") false choiceDecl,
   of "a variable named as a binding of the other branch"
     (["if a == 1_u64 {", "  let t = 4_u64;", "} else {"] ++ lines (low "t") ++ ["}"]),
   of "a variable named as a later binding" (low "t" ++ ["let t = 4_u64;"]),
   of "a variable named as the binding its loop's block gives a value"
     (["let t = if a == 1_u64 {"] ++ lines (low "t") ++ ["  give 1_u64;", "} else {", "  give 2_u64;", "}"])]

/-- The same of a binding a started call will deliver, from a loop in a block
within its scope and from one in the block of a loop that starts it. -/
def pendingWithin (what x : String) (refused : Bool) (within : List String → List String) : Asked :=
  { what := s!"a variable {x} beside a started call's binding q, {what}", refused
    text := program ("fn hand(a: u64) -> r: u64 pure waits {\n  return a;\n}\n\nfn work() -> r: u64 pure waits {\n" ++
      String.join ((["let n = 2_u64;"] ++ within (loop "i" [s!"forall low({x} in 0_u64..2_u64): {x} <= 2_u64"] nothing) ++
        ["return 1_u64;"]).map ("  " ++ · ++ "\n")) ++ "}\n\n") [] }

def pendings : List Asked :=
  let start := "let q = spawn hand(a: n);"
  [("in a block", fun l => [start, "if n == 2_u64 {"] ++ lines l ++ ["}", "let t = q;"]),
   ("in a loop", fun l => loop "o" [] ([start] ++ l ++ ["let t = q;"])) ].flatMap
    (fun (what, within) => [pendingWithin what "q" true within, pendingWithin what "k" false within]) ++
  -- Before its statement `q` is not visible, nor after its block.
  [pendingWithin "before it starts" "q" false fun l => l ++ [start, "let t = q;"],
   pendingWithin "after its block" "q" false fun l => ["if n == 2_u64 {", "  " ++ start, "  let t = q;", "}"] ++ l]

/-! ## The roots and the forms [REL-3, REL-5] -/

def forms : List Asked :=
  pair "a header's read of a binding of the body" (fun x => loop "i" [s!"low: {x} <= 3_u64"] ["let t = 1_u64;"]) "t" "a" ++
  pair "an earlier loop's counter" (fun x => loop "i" [] nothing ++ [s!"invariant low: {x} <= 3_u64;"]) "i" "a"
    (valueless := true) ++
  pair "a binding of a block that ended"
    (fun x => ["if a == 1_u64 {", "  let t = 2_u64;", "}", s!"invariant low: {x} <= 3_u64;"]) "t" "a" (valueless := true) ++
  pair "a header's product" (fun x => loop "i" [s!"low: {x} * a <= {x} * a"] nothing) "a" "2_u64" ++
  pair "the entry former in an end of a range"
    (fun x => loop "i" [s!"forall low(j in 0_u64..{x}^): 0_u64 <= j"] nothing) "entry(p)" "p" ++
  pair "the entry former in a guard"
    (fun x => loop "i" [s!"forall low(j in 0_u64..2_u64) when j <= {x}^: 0_u64 <= j"] nothing) "entry(p)" "p" ++
  pair "the entry former in a second invariant"
    (fun x => loop "i" ["low: a <= 3_u64", s!"kept: {x}^ <= 3_u64"] nothing) "entry(p)" "p" ++
  pair "an entry former in an inner block" (fun x => ["if a == 1_u64 {", s!"  invariant low: {x}^ <= 3_u64;", "}"]) "entry(p)" "p" ++
  [of "a read of the outer counter and the inner one" (loop "i" [] (loop "j" ["outer: i <= 2_u64", "inner: j <= 2_u64"] nothing)),
   of "a constant product" (loop "i" ["low: (2_u64 + 1_u64) * a <= 9_u64"] nothing)]

/-! ## Loops that leave a reference alone, or do not

Each loop's header reads through a reference, and each step is to be formed. -/

def references : List Asked :=
  let start := ["let k = 1_u64;", "let m = 2_u64;", "let q = &k;"]
  let low := "low: q^ <= 3_u64"
  [of "a rebinding before a break" (start ++ loop "i" [low] ["if i == 1_u64 {", "  set q = &m;", "  break;", "}"]),
   of "a rebinding before a continue" (start ++ loop "i" [low] ["if i == 1_u64 {", "  set q = &m;", "  continue;", "}"]),
   of "a rebinding in an inner loop that breaks" (start ++ loop "i" [low] (loop "j" [low] ["set q = &m;", "break;"])),
   of "a rebinding in an inner loop" (start ++ loop "i" [low] (loop "j" [low] ["set q = &m;"])),
   of "a reference left alone round two loops" (start ++ loop "i" [low] (loop "j" [low] ["set k = 2_u64;"])),
   of "a parameter left alone" (loop "i" ["low: p^ <= 3_u64"] ["set p^ = 2_u64;"]),
   of "an inner loop's reference to a binding of the outer body"
     (loop "i" [] (["let t = 2_u64;", "let q = &t;"] ++ loop "j" [low] ["let u = q^;"])),
   -- `e` points at a binding that ended before the loop, whose body has one of
   -- the same name.
   of "an ended reference no invariant reads" (["let k = 1_u64;", "let e = &k;", "if a == 1_u64 {", "  let t = 2_u64;", "  set e = &t;", "}"] ++
     loop "i" ["low: k <= 3_u64"] ["let t = 3_u64;"])]

def expectNothing (what : String) (bad : List String) : IO Unit :=
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

#eval expectNothing "the variables of range clauses" (variables.flatMap (·.problems))
#eval expectNothing "a variable beside a started call" ([pending "q" true, pending "k" false].flatMap (·.problems))
#eval expectNothing "where a binding is visible" (visible.flatMap (·.problems))
#eval expectNothing "where a started call's binding is visible" (pendings.flatMap (·.problems))
#eval expectNothing "the forms of invariants" (forms.flatMap (·.problems))
#eval expectNothing "references at loops" (references.flatMap (·.problems))

end InvariantFormationTesting
