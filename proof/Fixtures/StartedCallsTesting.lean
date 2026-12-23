import Fixtures.StartedCalls

/-!
# Where a started call's requirements are derived, beside other forms (#1837)

`StartedCalls.lean` checks starts that stand in a function's own block. Here
they stand in arms, loops and value initializers, take literals, moved values
and other starts' results, and follow joins of each kind. What each check has
to find is read off the draft: REL-3's requirement row (each requirement on
its own, in written order, in the state before the call's transfer), WAIT-3's
join sites, CALL-6 and STATE-2, STATE-5. A case named after a conformance case
of the active specification takes its situation from there.

REL-3's row does not tell a started call from an ordinary one, so a case that
waits for no join (`alike`) has to give the same findings with `spawn` left
out.
-/

namespace StartedCalls.Testing

open Kernel Fixture

private structure Case where
  what : String
  /-- Declarations before those `StartedCalls.program` gives. -/
  decls : String := ""
  body : List String
  /-- Each rejected call's site, with the number of the requirement. -/
  rejects : List (String × Nat) := []
  /-- Whether ordinary calls in place of the starts owe the same. -/
  alike : Bool := false

private def Case.failures (t : Case) : List String :=
  let want : Found := { rejected := t.rejects.map fun (s, i) => (s, some i) }
  let check := fun (what : String) (text : String) =>
    match foundIn text with
    | none => [s!"{what}: part L2's syntactic stages reject its source"]
    | some got => compared what got want
  let text := t.decls ++ program t.body
  check t.what text ++ if t.alike then check (t.what ++ ", as ordinary calls") (text.replace "spawn " "") else []

private def bothDecl := "fn both(v: u8, w: u8) -> r: u8 pure waits contract {\n  requires v >= 5_u8;\n  requires w >= 5_u8;\n} {\n  return v;\n}\n\n"

private def lessDecl := "fn less(low: u8, high: u8) -> r: u8 pure waits contract {\n  requires low < high;\n} {\n  return low;\n}\n\n"

/-- Its postconditions would give its own requirement. -/
private def sureDecl := "fn sure(x: u8) -> out: u8 pure waits contract {\n  requires x >= 5_u8;\n  ensures out <= x;\n" ++
  "  ensures out >= 5_u8;\n} {\n  return x;\n}\n\n"

private def idleDecl := "fn idle() -> r: u8 pure waits {\n  return 3_u8;\n}\n\n"

/-- A function that starts itself with `arg`. -/
private def downDecl (arg : String) := "fn down(v: u8) -> r: u8 pure waits contract {\n  requires v >= 5_u8;\n} {\n" ++
  s!"  let n = 1_u8;\n  spawn down(v: {arg});\n  return v;\n}\n\n"

private def ownDecl := DeclaredPlaces.purseDecl ++
  "fn own(token: Token) -> done: unit pure waits contract {\n  requires token.number >= 5_u64;\n} {\n" ++
  "  let n = token.number;\n  return unit;\n}\n\n"

private def stampDecl := "fn stamp(first: u64) -> made: Token pure contract {\n  ensures made.number >= 5_u64;\n} {\n" ++
  "  let token = Token(number: 6_u64, mark: first);\n  return move token;\n}\n\n"

private def arms : List Case := [
  { what := "whole-statement start in the arm whose condition gives its requirement", alike := true
    body := ["  if a >= 5_u8 {", "    spawn need(v: a);", "  }"] },
  { what := "bound start in the arm whose condition gives its requirement", alike := true
    body := ["  if a >= 5_u8 {", "    let q = spawn need(v: a);", "  }"] },
  { what := "start in the other arm", alike := true, rejects := [("[0, 1, 0].0 call", 0)]
    body := ["  if a >= 5_u8 {", "    let z = 1_u8;", "  } else {", "    spawn need(v: a);", "  }"] },
  { what := "start after a conditional one arm of which knows its requirement", alike := true, rejects := [("[1].0 call", 0)]
    body := ["  if a >= 5_u8 {", "    let z = 1_u8;", "  }", "  let q = spawn need(v: a);"] },
  { what := "start after an arm that returns where the requirement fails", alike := true
    body := ["  if a < 5_u8 {", "    return a;", "  }", "  spawn need(v: a);"] },
  { what := "start in an arm that delivers a value", alike := true
    body := ["  let x = if a >= 5_u8 {", "    spawn need(v: a);", "    give a;", "  } else {", "    give 1_u8;", "  }"] }]

private def loops : List Case := [
  -- Only the first iteration knows the binding's value [STATE-5].
  { what := "whole-statement start in a loop that overwrites its argument's binding", alike := true
    rejects := [("[1, 0, 0].0 call", 0)]
    body := ["  let b = 6_u8;", "  for (i in 0_u64..2_u64) {", "    spawn need(v: b);", "    set b = 1_u8;", "  }"] },
  { what := "bound start in a loop that overwrites its argument's binding", alike := true
    rejects := [("[1, 0, 0].0 call", 0)]
    body := ["  let b = 6_u8;", "  for (i in 0_u64..2_u64) {", "    let q = spawn need(v: b);", "    set b = 1_u8;", "  }"] },
  { what := "bound start in a loop that keeps its argument's binding", alike := true
    body := ["  let b = 6_u8;", "  for (i in 0_u64..2_u64) {", "    let q = spawn need(v: b);", "  }"] },
  { what := "start whose requirement a header invariant gives", alike := true
    body := ["  let b = 6_u8;", "  loop (", "    invariant ready: b >= 5_u8", "  ) {", "    if a == 1_u8 {", "      break;",
      "    }", "    spawn need(v: b);", "    set b = 7_u8;", "  }"] },
  { what := "the same loop without its invariant", alike := true, rejects := [("[1, 0, 1].0 call", 0)]
    body := ["  let b = 6_u8;", "  loop {", "    if a == 1_u8 {", "      break;", "    }", "    spawn need(v: b);",
      "    set b = 7_u8;", "  }"] },
  -- A join later in the body comes too late for the first iteration.
  { what := "start before the start whose join gives its requirement, in a loop", rejects := [("[0, 0, 0].0 call", 0)]
    body := ["  for (i in 0_u64..2_u64) {", "    let q = spawn need(v: a);", "    let p = spawn gate(x: a);", "  }"] }]

private def joins : List Case := [
  -- A start that names a binding is itself the statement that joins it.
  { what := "bound start of another start's result", body := ["  let p = spawn gate(x: a);", "  let q = spawn need(v: p);"] },
  { what := "whole-statement start of another start's result"
    body := ["  let p = spawn gate(x: a);", "  spawn need(v: p);"] },
  { what := "start that joins the call whose guarantee over its launch value it needs", decls := bothDecl
    body := ["  let p = spawn gate(x: a);", "  spawn both(v: p, w: a);"] },
  { what := "local invariant between the join at a start and the start", decls := bothDecl
    body := ["  let p = spawn gate(x: a);", "  invariant known: a >= 5_u8;", "  let q = spawn both(v: a, w: p);"] },
  -- `wait3-pos-spawned-postcondition-before-a-leaving-statement`.
  { what := "start in an arm that returns, which joins the call before the conditional"
    body := ["  let p = spawn gate(x: a);", "  if a < 7_u8 {", "    spawn need(v: a);", "    return a;", "  }", "  let t = p;"] },
  { what := "start in an arm that neither leaves nor names the pending call", rejects := [("[1, 0, 0].0 call", 0)]
    body := ["  let p = spawn gate(x: a);", "  if a < 7_u8 {", "    spawn need(v: a);", "  }", "  let t = p;"] },
  -- `wait3-pos-spawned-postcondition-at-block-end`.
  { what := "start after the block whose end joins the call that gives its requirement"
    body := ["  if a == 1_u8 {", "    return a;", "  } else {", "    let p = spawn gate(x: a);", "  }", "  spawn need(v: a);"] },
  -- `wait3-neg-spawn-requires-at-start`.
  { what := "bound start whose own guarantee would give its requirement", decls := sureDecl, rejects := [("[0].0 call", 0)]
    body := ["  let p = spawn sure(x: a);", "  let s = p;"] },
  -- `wait3-neg-second-guarantee-before-join`: each guarantee is over the
  -- value its own call was given.
  { what := "guarantee over a binding's earlier value", rejects := [("[4].0 call", 0)]
    body := ["  let b = a;", "  let p = spawn gate(x: b);", "  set b = 1_u8;", "  let s = p;", "  spawn need(v: b);", "  spawn need(v: a);"] },
  { what := "start after an ordinary call that gives its requirement"
    body := ["  let p = gate(x: a);", "  spawn need(v: a);"] }]

private def arguments : List Case := [
  { what := "literal that meets the requirement", alike := true, body := ["  spawn need(v: 6_u8);"] },
  { what := "literal that does not", alike := true, rejects := [("[0].0 call", 0)], body := ["  let q = spawn need(v: 1_u8);"] },
  { what := "no argument", decls := idleDecl, alike := true, body := ["  let q = spawn idle();", "  spawn idle();", "  let t = q;"] },
  { what := "second requirement unmet", decls := bothDecl, alike := true, rejects := [("[1].0 call", 1)]
    body := ["  let b = 6_u8;", "  spawn both(v: b, w: a);"] },
  { what := "first requirement unmet", decls := bothDecl, alike := true, rejects := [("[1].0 call", 0)]
    body := ["  let b = 6_u8;", "  let q = spawn both(v: a, w: b);"] },
  { what := "both requirements unmet, the first named", decls := bothDecl, alike := true, rejects := [("[0].0 call", 0)]
    body := ["  spawn both(v: a, w: a);"] },
  { what := "requirement between two arguments met", decls := lessDecl, alike := true
    body := ["  let b = 1_u8;", "  let c = 2_u8;", "  spawn less(low: b, high: c);"] },
  { what := "requirement between two arguments given in the other order", decls := lessDecl, alike := true
    rejects := [("[2].0 call", 0)], body := ["  let b = 1_u8;", "  let c = 2_u8;", "  spawn less(low: c, high: b);"] },
  { what := "one of three starts of a function unmet", alike := true, rejects := [("[2].0 call", 0)]
    body := ["  let b = 6_u8;", "  spawn need(v: b);", "  let q = spawn need(v: a);", "  spawn need(v: b);"] },
  { what := "two starts unmet, each named", alike := true, rejects := [("[0].0 call", 0), ("[1].0 call", 0)]
    body := ["  spawn need(v: a);", "  let q = spawn need(v: a);"] },
  { what := "binding overwritten between two starts", alike := true, rejects := [("[3].0 call", 0)]
    body := ["  let b = 6_u8;", "  spawn need(v: b);", "  set b = 1_u8;", "  spawn need(v: b);"] },
  { what := "function that starts itself with its own argument", decls := downDecl "v", alike := true, body := [] },
  { what := "function that starts itself with a value below its requirement", decls := downDecl "n", alike := true
    rejects := [("[1].0 call", 0)], body := [] },
  -- The fixtures' stand-in derivation takes a field of a value as an atom of
  -- its own (`Term.lin`), so the bound comes from a contract that names it.
  { what := "moved value whose field another call's guarantee bounds", decls := ownDecl ++ stampDecl, alike := true
    body := ["  let token = stamp(first: 6_u64);", "  let q = spawn own(token: move token);"] },
  { what := "moved parameter whose field its function's own requirement bounds", alike := true, body := []
    decls := ownDecl ++ "fn pass(token: Token) -> done: unit pure waits contract {\n  requires token.number >= 5_u64;\n} {\n" ++
      "  spawn own(token: move token);\n  return unit;\n}\n\n" },
  { what := "moved value whose field is below its requirement", decls := ownDecl, alike := true, rejects := [("[1].0 call", 0)]
    body := ["  let token = Token(number: 1_u64, mark: 4_u64);", "  let q = spawn own(token: move token);"] },
  { what := "moved part of which nothing is known, whole statement", decls := ownDecl, alike := true
    rejects := [("[1].0 call", 0)], body := ["  let s = make_purse(first: 6_u64);", "  spawn own(token: move s.token);"] },
  { what := "moved part of which nothing is known, bound", decls := ownDecl, alike := true
    rejects := [("[1].0 call", 0)], body := ["  let s = make_purse(first: 6_u64);", "  let q = spawn own(token: move s.token);"] }]

/-- Neither form of start of a function that takes a reference, which WAIT-3
rejects, passes for a checked call. -/
private def referenceFailures : List String :=
  ["  spawn peek(v: &b);", "  let q = spawn peek(v: &b);"].flatMap fun start =>
    let text := "fn peek(v: &u8) -> r: u8 reads(v) waits {\n  return v^;\n}\n\n" ++ program ["  let b = 6_u8;", start]
    match foundIn text with
    | none => [s!"{start}: part L2's syntactic stages reject its source"]
    | some got => if got.missing == [({ fn := "start", pos := [1] }, "peek")] && !got.flow.isEmpty then []
      else [s!"{start}: found {repr got}"]

#eval report "started calls beside other forms" ((arms ++ loops ++ joins ++ arguments).flatMap Case.failures ++ referenceFailures)

end StartedCalls.Testing
