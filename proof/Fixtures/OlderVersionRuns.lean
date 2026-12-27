import Fixtures.SavedPlaces
import Fixtures.StoreWays

/-!
# A run of slots that a parameter's older version does not have

`f(x: &Array, r: &Array)` is entered with both at one array of two elements, and
`set x^ = z;` replaces it by one of four, as in `StoreWays.lean`. The store has the
elements 2 and 3 then, and the version of `r^` does not. Do the acts alone
admit a run of those slots, directly or through a reference to `r^`?

This is a test of an implication about acts, not of an accepted source
program. In particular it supplies no proof of the upper bound [REF-4].
The fixture type `T.arr u64` admits both lengths.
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

/-- Compare what the store and the version name, for the same selected
target. A missing target, rejected act or uncovered arrival fails the test. -/
def judged (ofReference : Bool) (lo hi : Nat) : Option (List Bool × List Bool) := do
  let acts := bound ofReference lo hi
  let st := start.applyAll acts
  guard (start.actsFormed acts && start.temporariesKept [] acts && loop.formedIn st [] && loop.describesInput st)
  let (b, w) ← takeActsWith history (given lo hi) start acts entered (given lo hi)
  guard (coversB st b w)
  let [t] := incomingTargets st w "s" | none
  let some h := b.store.get? (pl "s") | none
  guard (targetAt σ st w b.store t h (T.arr u64))
  let some (.owned now) := rootContent st b "r^" | none
  let l := runOf "r^"
  let stored := (heldPlaces h).map fun p => l.names σ false now (T.arr u64) u64 p.path
  return (stored, (SavedPlaces.placesAt st st loop w b).map (·.placed))

-- The first two slots are present in both contents. The last two are
-- present only in the store, though the very same location was inferred.
#guard [false, true].all fun parent => judged parent 0 2 == some ([true, true], [true, true])
#guard [false, true].all fun parent => judged parent 2 4 == some ([true, true], [false, false])

end OlderVersionRuns
