import Fixtures.StateJudgments

/-!
# The length of a range reference bound again on one path [REF-4, STATE-4]

Each program forms `x` before a branch and binds it to another range of the
same array on one arm. The join bounds the length of the joined reference by
the lengths the two ends have, so an offset below the shorter one is below it
on every path, and an offset that only the longer one has is refused.
-/

namespace JoinedRanges

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

/-- `x` is `v[1..2]`, and `v[lo..hi]` where `a` is 1. -/
def rebound (lo hi : Nat) (after : List String) : String :=
  fnProgram "pick(a: u64) -> r: u64 pure" [] (["let v = array_filled::<u64, 4>(value: 1_u64);",
    "let x = &v[1_u64..2_u64];", "if a == 1_u64 {", s!"  set x = &v[{lo}_u64..{hi}_u64];", "}"] ++ after ++
    ["return a;"])

def check (what text : String) (refused : Refusals := {}) : IO Unit := do
  let bad := Judged.problems { what, text, refused } ++ unfinished what text (paramsFor [])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

#eval check "one length, an element" (rebound 2 3 ["set x^[0_u64] = 5_u64;"])
#eval check "one length, a range" (rebound 2 3 ["let y = &x^[0_u64..1_u64];"])
#eval check "two lengths, below the shorter" (rebound 1 3 ["set x^[0_u64] = 5_u64;"])
#eval check "one length, past it" (rebound 2 3 ["set x^[1_u64] = 5_u64;"]) { subscript := 1 }
#eval check "two lengths, past the shorter" (rebound 1 3 ["set x^[1_u64] = 5_u64;"]) { subscript := 1 }
#eval check "two lengths, a range past the shorter" (rebound 1 3 ["let y = &x^[0_u64..2_u64];"]) { range := 1 }

/-- A function whose body binds `x` to a range of `v` before `if a == 1`. -/
def arms (first : List String) (yes no after : List String) (clauses : List String := []) : String :=
  fnProgram "pick(a: u64, m: u64) -> r: u64 pure" (clauses.map ("requires " ++ ·))
    (["let v = array_filled::<u64, 4>(value: 1_u64);"] ++ first ++ ["if a == 1_u64 {"] ++ yes.map ("  " ++ ·) ++
      (if no.isEmpty then [] else ["} else {"] ++ no.map ("  " ++ ·)) ++ ["}"] ++ after ++ ["return a;"])

/-! A range of a range, whose first end is taken from the outer one's. -/

def inner : List String := ["let w = &v[1_u64..4_u64];", "let x = &w^[0_u64..1_u64];"]
#eval check "inside a range" (arms inner ["set x = &w^[1_u64..3_u64];"] [] ["set x^[0_u64] = 5_u64;"])
#eval check "inside a range, past it" (arms inner ["set x = &w^[1_u64..3_u64];"] [] ["set x^[1_u64] = 5_u64;"]) { subscript := 1 }

/-! Both arms bind the reference again. -/

def three : List String := ["let x = &v[0_u64..4_u64];"]
def onBoth : List String := ["set x = &v[0_u64..2_u64];"]
#eval check "both arms" (arms three onBoth ["set x = &v[1_u64..4_u64];"] ["set x^[1_u64] = 5_u64;"])
#eval check "both arms, past the shorter" (arms three onBoth ["set x = &v[1_u64..4_u64];"] ["set x^[2_u64] = 5_u64;"])
  { subscript := 1 }

/-! Endpoints that are names of literals, and endpoints that are parameters. -/

def named : List String := ["let i = 1_u64;", "let j = 3_u64;", "let x = &v[0_u64..1_u64];"]
#eval check "named ends" (arms named ["set x = &v[i..j];"] [] ["set x^[0_u64] = 5_u64;"])
#eval check "named ends, past the shorter" (arms named ["set x = &v[i..j];"] [] ["set x^[1_u64] = 5_u64;"]) { subscript := 1 }

def upTo : String := arms ["let x = &v[0_u64..2_u64];"] ["set x = &v[0_u64..m];"] [] ["set x^[1_u64] = 5_u64;"]
  ["2_u64 <= m", "m <= 4_u64"]
#eval check "a parameter as an end" upTo
#eval check "a parameter that may be less" (upTo.replace "2_u64 <= m" "1_u64 <= m") { subscript := 1 }

/-! The machine writes the element after each arm, and the state covers the
store at every step. -/

def ran (a : Nat) : String :=
  program "" ["  let v = array_filled::<u64, 4>(value: 1_u64);", "  let x = &v[1_u64..2_u64];", s!"  let a = {a}_u64;",
    "  if a == 1_u64 {", "    set x = &v[2_u64..3_u64];", "  }", "  set x^[0_u64] = 5_u64;", "  let first = v[1_u64];",
    "  let second = v[2_u64];"]
#eval show IO Unit from do
  let bad := [1, 2].flatMap fun a => problems s!"a run with {a}" (ran a)
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end JoinedRanges
