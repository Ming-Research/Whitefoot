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

end JoinedRanges
