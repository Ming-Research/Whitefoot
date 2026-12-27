import Fixtures.SavedPlaces
import Fixtures.StoreWays

/-!
# A run of slots that a parameter's older version does not have

`f(x: &Array, r: &Array)` is entered with both at one array of two elements, and
`set x^ = z;` replaces it by one of four, as in `StoreWays.lean`. The store has the
elements 2 and 3 then, and the version of `r^` does not. Do the acts alone
admit a run of those slots, directly or through a reference to `r^`?

A program cannot be so, for what bounds the run reads the length of `r^`.
-/

namespace OlderVersionRuns

open Kernel RelProbe StateProbe StateCounter StatementInstances StoreWays

def arrTy : T := T.ref (T.arr u64)
def slot (i : Nat) : Place := (pl "obj").below [Layout.slots, i]
def elements (lo hi : Nat) : Held := .range (pl "obj").run ((List.range (hi - lo)).map fun k => slot (lo + k))

def given (lo hi : Nat) : SValuation :=
  let more := [("size", u (Int.ofNat (hi - lo)))]
  { values [5, 6, 7, 8] with
    base := fun y => (more.lookup y).or ((values [5, 6, 7, 8]).base y)
    own := fun y => ([("run", elements lo hi), ("a", .ref (pl "obj"))] : List (String × Held)).lookup y }

/-- The write, and the run `r^[lo..hi]`, of the path or of the reference `a` to `r^`, which `s` binds. -/
def bound (ofReference : Bool) (lo hi : Nat) : List (Act σ) :=
  replaced [5, 6, 7, 8] ++ [.lit "lo" (u (Int.ofNat lo)) u64, .lit "hi" (u (Int.ofNat hi)) u64] ++
    (if ofReference then
      [.form "a" "r^" [] arrTy none, .slice "run" "size" "a" .contiguous "lo" "hi" arrTy (lit (Int.ofNat (hi - lo)))]
    else [.formRange "run" "size" "r^" [] arrTy (.interval .contiguous "lo" "hi" none) (lit (Int.ofNat (hi - lo)))]) ++
    [.declare "s" "s" "run" "s0"]

/-- The header of a loop that binds `s` again. -/
def loop : HeaderInfo :=
  { name := "H", writes := [("s", { path := [] })], summaries := [("s", [runOf "r^"])] }

def history : HistoryOf σ
  | .declare _ r .., _, _, old => rootOf r :: old
  | _, _, _, old => old

/-- Whether the acts are formed; where they are taken, whether the state covers what they leave, its locations are
those the header has, and the header's version names each element. -/
def judged (ofReference : Bool) (lo hi : Nat) : Bool × Option (Bool × Bool × List Bool) :=
  let acts := bound ofReference lo hi
  let st := start.applyAll acts
  (start.actsFormed acts, (takeActsWith history (given lo hi) start acts entered (given lo hi)).map fun (b, w) =>
    (coversB st b w, loop.describesInput st, (SavedPlaces.placesAt st st loop w b).map (·.placed)))

#eval SavedPlaces.expect ([false, true].flatMap fun parent =>
  [(0, 2), (2, 4)].filterMap fun (lo, hi) =>
    let result := judged parent lo hi
    if result == (true, some (true, true, [true, true])) then none
    else some s!"through reference {parent}, slots {lo}..{hi}: {repr result}")

end OlderVersionRuns
