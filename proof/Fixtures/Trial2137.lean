import Fixtures.KeptFactsCornersTesting
import Fixtures.RangeFactsTesting

/- Temporary evaluator comparison for #2137. -/
namespace Trial2137
open Kernel (StateSetting Stated)
open Kernel.Der
def timed {α : Type} (label : String) (f : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure f
  let u ← IO.monoMsNow
  IO.println s!"{label} {u-t} ms"
  return x

def answer (label : String) (f : Unit → Bool) : IO Bool := do
  let x ← timed label f
  IO.println s!"{label} result={x}"
  return x

open Kernel.ObligationProblem in
def mapped {σ : StateSetting} (st : Kernel.State σ) (g : Stated) : Option Problem := do
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let g' ← g.checkedValues σ m []
  problemOf t (mappedTyped st t m us) [] false g' [] (mappedMade m us)

open Kernel.ObligationProblem DerivedObligationsTesting in
def measureGoal {σ : StateSetting} (label : String) (st : Kernel.State σ) (g : Stated) : IO Unit := do
  unless st.WellFormed do throw (IO.userError s!"state {label}")
  let some p := mapped st g | throw (IO.userError s!"mapping {label}")
  unless decide p.WellFormed do throw (IO.userError s!"problem {label}")
  let e := elaborate p .negated
  unless e.ceiling.isNone do throw (IO.userError s!"ceiling {label}")
  let us := g.readUses
  let retry := us.any (fun u => u.selection.any fun a => (heldReferent false st us u.root a).isSome ||
        (heldReferent true st us u.root a).isSome)
  IO.println s!"{label} atoms={e.atomCount} retryPossible={retry}"
  let v ← answer label (fun _ => derived st g)
  if retry then
    let direct ← answer (label ++ " direct") (fun _ => derivesStated st [] [] g)
    IO.println s!"{label} retry={!direct}"
    if direct && !v then throw (IO.userError "lost direct proof")

end Trial2137

namespace RangeFactsTesting
open Kernel RelProbe StateProbe
open DerivedObligations (le lt)
def joined (k : Nat) : Runs := (List.range k).foldl (fun st i => Rebound.bumped st "vr" s!"call{i}")
  ((ite ((entered [("ws", .arr .pair, false), ("i", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "m") (len (n "ws"))), is (len (n "ws")) 9, Rebound.every]).applyAll [.read "vi" "i" [], .read "vm2" "m" []])
    [.form "ra" "ws" [.index "vi"] (.ref .pair) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "ws" [.index "vm2"] (.ref .pair) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []])
end RangeFactsTesting

namespace Trial2137
open KeptFactsCornersTesting KeptFactsCornersTesting.Ranges RangeFactsTesting.Rebound
open DerivedObligationsTesting (hi lo)
open DerivedObligations (le at_)
open RelProbe (lit)

def run : IO Unit := do
  let once := bumped RangeFactsTesting.Rebound.element "vr" "one"
  let one := (eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]
  let two := one.applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g1"]
  for (label, st) in [("one", once), ("two", twice), ("again", RangeFactsTesting.Rebound.again), ("joined", RangeFactsTesting.joined 2)] do
    measureGoal (label ++ " length") st length
    measureGoal (label ++ " hi i") st (.rel (le (hi (at_ "ws" "i")) (lit 5)))
    measureGoal (label ++ " every") st RangeFactsTesting.Rebound.every
  measureGoal "two hi i 4" twice (.rel (le (hi (at_ "ws" "i")) (lit 4)))
  measureGoal "206" one (viaR 5)
  measureGoal "207" two (viaR 5)
  measureGoal "204" (thru 2 (eitherI 5)) (viaR 4)
  measureGoal "200" (thru 1 (eitherI 5)) (viaR 5)
  measureGoal "201" (thru 2 (eitherI 5)) (viaR 5)
  measureGoal "143" (beside 2 (either [bound, hU "us" 5])) (viaR 5)
  measureGoal "145" (beside 2 (either [bound, hU "us" 6])) (viaR 6)
  measureGoal "198" (secret 2 (either [bound, hU "us" 5])) (viaR 5)
  measureGoal "calls hi i" Chains.calls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
  measureGoal "calls lo i" Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
  measureGoal "calls hi 5" Chains.calls (Elements.every hi 5)
  measureGoal "calls hi 4" Chains.calls (Elements.every hi 4)
  measureGoal "calls lo 4" Chains.calls (Elements.every lo 4)
  measureGoal "calls lo 5" Chains.calls (Elements.every lo 5)
end Trial2137
