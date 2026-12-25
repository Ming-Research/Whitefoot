import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# Conditionals and matches with blocks that run no statement

Each program has a block of a conditional or a `match` that holds no
statement to run, in the places such a block can stand. The code of each is
ordered, goes on from every point a run may reach, and gives every join an
input from as many points as it has inputs (`sharedInputs`). A run of each
satisfies STATE-1 at every machine, read with the input each join took.
-/

namespace EmptyBlocks

open Kernel DeclaredPlaces

def wrong (what text : String) : List String :=
  match treeOf text with
  | none => [s!"{what}: the source does not parse"]
  | some tree =>
    let c := symOf tree
    (if c.order.isEmpty then [s!"{what}: no code"] else []) ++
      (if c.order.eraseDups.length == c.order.length && SymCode.orderedOn c (c.table.map (·.1)) then []
        else [s!"{what}: not ordered"]) ++
      (sharedInputs c).map (fun p => s!"{what}: inputs of the join at {p.pos}, phase {p.phase} share a point") ++
      unfinished what text ++ problems what text

def main_ (body : List String) : String := program choiceDecl (["  let a = 1_u64;"] ++ body ++ ["  let z = a;"])

def programs : List (String × String) := [
  ("taken", main_ ["  if a == 1_u64 {", "  }"]),
  ("not taken", main_ ["  if a == 2_u64 {", "  }"]),
  ("both blocks", main_ ["  if a == 1_u64 {", "  } else {", "  }"]),
  ("the second block", main_ ["  if a == 2_u64 {", "    set a = 3_u64;", "  } else {", "  }"]),
  ("chained", main_ ["  if a == 2_u64 {", "  } else if a == 1_u64 {", "  } else {", "  }"]),
  ("nested", main_ ["  if a == 1_u64 {", "    if a == 2_u64 {", "    }", "  } else {", "  }"]),
  ("only an invariant", main_ ["  if a == 1_u64 {", "    invariant one: a == 1_u64;", "  } else {", "  }"]),
  ("counted", main_ ["  for (i in 0_u64..3_u64) {", "    if i == 1_u64 {", "    }", "  }"]),
  ("loop", main_ ["  loop {", "    if a == 4_u64 {", "      break;", "    } else {", "    }",
    "    if a == 2_u64 {", "    }", "    set a = 4_u64;", "  }"]),
  ("arms with binders", main_ ["  let c = choose(count: 2_u64);", "  match c {", "    Missing() => {", "    }",
    "    Taken(amount: x, spare: y) => {", "    }", "  }"]),
  ("a tested call", main_ ["  match choose(count: a) {", "    Missing() => {", "    }",
    "    Taken(amount: x, spare: y) => {", "    }", "  }"]),
  ("arms of a counted loop", main_ ["  for (i in 0_u64..3_u64) {", "    match choose(count: i) {", "      Missing() => {",
    "      }", "      Taken(amount: x, spare: y) => {", "      }", "    }", "  }"])]

#eval show IO Unit from do
  let bad := programs.flatMap fun (what, text) => wrong what text
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end EmptyBlocks
