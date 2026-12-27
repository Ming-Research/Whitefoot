import Fixtures.InPlaceMoments

/-!
# Calls made in place that a run makes again, or one after another (#1995)

`InPlaceResults` and `InPlaceMoments` run programs with one call made in place,
made once. An edge that is passed again computes its call's result again, from
operands that have changed since [OP-1, STATE-5], and a call can take the result
of another, stand in an activation that waits for one of the same function, or
deliver a value [GIVE-1]. In each program here:

- the run agrees with its symbolic code at every arrival (`failures`);
- a binding ends with the value written beside the program, which is worked out
  by hand from the operation table's rows [OP-1, OP-2] and from no part of the
  model;
- the three statements hold at every call made in place that
  `InPlaceMoments.seen` takes apart, of which there are as many as written
  beside the program;
- a witness that computes the results by another operation is found, but where no
  arrival reads a result (`unread`).
-/

namespace InPlaceResultsTesting

open Kernel DeclaredPlaces InPlaceResults

structure Program where
  what : String
  text : String
  /-- A binding of `main` with its position, and what it holds at last. -/
  x : String
  pos : SPos
  holds : Int
  /-- How many calls made in place `InPlaceMoments.seen` takes apart in the run. -/
  calls : Nat

/-- What `main` holds last at a binding of its own while it runs. -/
def lastHeld (text x : String) (pos : SPos) : Option Int :=
  (treeOf text).bind fun tree =>
    ((machines { source := readSource tree, params := InPlaceResults.params }).filterMap fun m =>
      match m.store.get? (Place.binding ([], 0) (binderName x pos)) with
      | some (.owned (.int _ _ z)) => some z
      | _ => none).getLast?

/-- A function whose loop leaves by a propagated failure [ERR-3]. -/
def climbDecl (before : List String) := sumDecl ++ "fn climb(n: u64) -> made: Sum pure {\n  let k = n;\n" ++
  "  for (i in 0_u64..3_u64) {\n" ++ String.join (before.map ("    " ++ · ++ "\n")) ++
  "    let v = propagate added(a: k, b: 1_u64);\n    set k = v;\n  }\n  return Ok(value: k);\n}\n\n"

/-- A program that takes the payload of `climb(n)`, or 7 of a failure. -/
def climbs (before : List String) (n : Nat) : String :=
  program (climbDecl before) [s!"  let r = climb(n: {n}_u64);", "  let k = 0_u64;", "  match r {", "    Ok(value: v) => {",
    "      set k = v;", "    }", "    Err(..) => {", "      set k = 7_u64;", "    }", "  }", "  let y = k;"]

/-- Each activation tests, takes one from its argument, waits for the next, and
adds its argument to what that gave. -/
def sumDown : String :=
  "fn sum(n: u64) -> made: u64 pure {\n  if below(a: n, b: 1_u64) {\n    return 0_u64;\n  }\n" ++
  s!"  let m = wrapped(a: n, b: {most}_u64);\n  let s = sum(n: m);\n  let t = wrapped(a: s, b: n);\n  return t;\n}\n\n"

/-- A return of a call's result out of a loop, on its third round. -/
def leaves : String :=
  "fn leave(n: u64) -> made: u64 pure {\n  let k = n;\n  for (i in 0_u64..5_u64) {\n    let keep = i;\n" ++
  "    if i == 2_u64 {\n      return wrapped(a: k, b: i);\n    }\n    set k = wrapped(a: k, b: 10_u64);\n  }\n" ++
  "  return 0_u64;\n}\n\n"

def programs : List Program := [
  { what := "set in a counted loop", x := "y", pos := [2], holds := 4, calls := 3
    text := program "" ["  let k = 1_u64;", "  for (i in 0_u64..3_u64) {", "    set k = wrapped(a: k, b: i);", "  }",
      "  let y = k;"] },
  -- The condition is computed four times, the last time to false.
  { what := "condition of a loop's exit", x := "y", pos := [2], holds := 3, calls := 7
    text := program "" ["  let k = 0_u64;", "  loop {", "    if below(a: k, b: 3_u64) {",
      "      set k = wrapped(a: k, b: 1_u64);", "      let j = k;", "    } else {", "      break;", "    }", "  }",
      "  let y = k;"] },
  -- Here the edge of each assignment passes the loop's header, which gives the
  -- arrival values of its own [STATE-5]. `seen` takes acts alone, so it leaves
  -- these three out; the run check does not.
  { what := "an assignment whose edge passes the header", x := "y", pos := [2], holds := 3, calls := 4
    text := program "" ["  let k = 0_u64;", "  loop {", "    if below(a: k, b: 3_u64) {",
      "      set k = wrapped(a: k, b: 1_u64);", "    } else {", "      break;", "    }", "  }", "  let y = k;"] },
  { what := "bound in a loop and read by the next call", x := "y", pos := [2], holds := 8, calls := 6
    text := program "" ["  let k = 1_u64;", "  for (i in 0_u64..3_u64) {", "    let h = wrapped(a: k, b: k);",
      "    let j = wrapped(a: h, b: 0_u64);", "    set k = j;", "  }", "  let y = k;"] },
  { what := "dropped in a loop", x := "y", pos := [2], holds := 1, calls := 3
    text := program "" ["  let k = 1_u64;", "  for (i in 0_u64..3_u64) {", "    wrapped(a: k, b: i);", "  }", "  let y = k;"] },
  -- The word wraps at 2^64 [OP-2].
  { what := "one after another", x := "z", pos := [2], holds := 1, calls := 3
    text := program "" [s!"  let x = wrapped(a: {most}_u64, b: 1_u64);", "  let y = wrapped(a: x, b: 1_u64);",
      "  let z = wrapped(a: x, b: y);"] },
  { what := "every step succeeds", x := "y", pos := [3], holds := 8, calls := 3, text := climbs [] 5 },
  { what := "every step succeeds, with a release", x := "y", pos := [3], holds := 8, calls := 3
    text := climbs ["let keep = i;"] 5 },
  { what := "the second step fails", x := "y", pos := [3], holds := 7, calls := 2, text := climbs [] (most - 1) },
  { what := "the second step fails, with a release", x := "y", pos := [3], holds := 7, calls := 2
    text := climbs ["let keep = i;"] (most - 1) },
  -- 0 and the largest word fit; that word and one more do not.
  { what := "a scrutinee whose arm changes", x := "y", pos := [3], holds := 1, calls := 2
    text := program sumDecl ["  let k = 1_u64;", "  let e = 0_u64;", "  for (i in 0_u64..2_u64) {",
      s!"    match added(a: i, b: {most}_u64) \{", "      Ok(value: v) => {", "        set k = v;", "      }",
      "      Err(..) => {", "        set e = 1_u64;", "      }", "    }", "  }", "  let y = e;"] },
  { what := "one arm of a branch in a loop", x := "y", pos := [2], holds := 3, calls := 1
    text := program "" ["  let k = 1_u64;", "  for (i in 0_u64..3_u64) {", "    if i == 1_u64 {",
      "      set k = wrapped(a: k, b: 2_u64);", "    }", "  }", "  let y = k;"] },
  { what := "delivered by an arm", x := "y", pos := [2], holds := 5, calls := 2
    text := program "" ["  let k = 2_u64;", "  let x = if below(a: k, b: 3_u64) {", "    give wrapped(a: k, b: 3_u64);",
      "  } else {", "    give 0_u64;", "  }", "  let y = x;"] },
  { what := "the other arm", x := "y", pos := [2], holds := 0, calls := 1
    text := program "" ["  let k = 3_u64;", "  let x = if below(a: k, b: 3_u64) {", "    give wrapped(a: k, b: 3_u64);",
      "  } else {", "    give 0_u64;", "  }", "  let y = x;"] },
  { what := "operands and a target through a reference", x := "y", pos := [4], holds := 10, calls := 2
    text := program "" ["  let k = 1_u64;", "  let r = &k;", "  set r^ = wrapped(a: r^, b: 4_u64);",
      "  set k = wrapped(a: r^, b: k);", "  let y = r^;"] },
  { what := "elements in a loop", x := "y", pos := [2], holds := 7, calls := 3
    text := program "" ["  let v = array_filled::<u64, 3>(value: 5_u64);", "  for (i in 0_u64..3_u64) {",
      "    set v[i] = wrapped(a: v[i], b: i);", "  }", "  let y = v[2_u64];"] },
  { what := "a field beside another", x := "y", pos := [3], holds := 6, calls := 2
    text := program pairDecl ["  let p = make_pair(first: 1_u64);", "  set p.left = wrapped(a: p.right, b: 0_u64);",
      "  set p.right = wrapped(a: p.left, b: p.right);", "  let y = p.right;"] },
  -- Three activations wait below the one that returns 0: 1 + 2 + 3.
  { what := "activations of one function", x := "y", pos := [1], holds := 6, calls := 10
    text := program sumDown ["  let x = sum(n: 3_u64);", "  let y = x;"] },
  { what := "one function called twice", x := "y", pos := [1], holds := 16, calls := 2
    text := program "fn plus(n: u64) -> made: u64 pure {\n  let keep = n;\n  return wrapped(a: n, b: 5_u64);\n}\n\n"
      ["  let x = plus(n: 6_u64);", "  let y = plus(n: x);"] },
  { what := "returned out of a loop", x := "y", pos := [1], holds := 23, calls := 3
    text := program leaves ["  let x = leave(n: 1_u64);", "  let y = x;"] },
  -- 2^32 + 5 and 2^33 + 6 keep their low 32 bits [OP-6].
  { what := "a conversion in a loop", x := "z", pos := [3], holds := 6, calls := 2
    text := program "" ["  let k = 4294967301_u64;", "  let n = 0_u32;", "  for (i in 0_u64..2_u64) {",
      "    set n = narrowed::<u64, u32>(a: k);", "    set k = 8589934598_u64;", "  }", "  let z = n;"] }]

/-- The programs whose code reads no result of a call made in place at an
arrival: one drops it, the other's returns take it out of their activation, as
in `InPlaceResults.unread`. What the operation gives there is compared at the
row (`Moment.given`), and with the value written by hand. -/
def unread : List String := ["dropped in a loop", "one function called twice"]

/-- What is wrong of a program, the first of each kind. -/
def Program.problems (p : Program) : List String :=
  let seen := InPlaceMoments.seen p.text
  (failures p.text).take 2 ++
  (let got := lastHeld p.text p.x p.pos
   if got == some p.holds then [] else [s!"holds {got}, not {p.holds}"]) ++
  (if seen.length == p.calls then [] else [s!"{seen.length} calls seen, not {p.calls}"]) ++
  ((seen.filter (!·.2.agrees)).take 1).map (fun x => s!"a call differs: {repr x}") ++
  (if (mistaken p.text).isEmpty == unread.contains p.what then [] else ["another operation's result: not as expected"])

#eval show IO Unit from do
  let bad := programs.filterMap fun p => match p.problems with
    | [] => none
    | xs => some s!"{p.what}: {xs}"
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end InPlaceResultsTesting
