import Fixtures.KeptFactsCornersTesting
namespace KeptFactsCornersTesting.Chains
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
def timed (name : String) (f : Unit → Bool) : IO Unit := do
  let a ← IO.monoMsNow
  let r ← if f () then pure "true" else pure "false"
  let b ← IO.monoMsNow
  IO.println s!"T {name} {r} {b - a} ms"
#eval timed "hi5" fun _ => derived calls (Elements.every hi 5)
#eval timed "hi4" fun _ => derived calls (Elements.every hi 4)
#eval timed "lo5" fun _ => derived calls (Elements.every lo 5)
#eval timed "lo4" fun _ => derived calls (Elements.every lo 4)
#eval timed "lo5i" fun _ => derived calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#eval timed "lo4i" fun _ => derived calls (.rel (le (lo (at_ "ws" "i")) (lit 4)))
end KeptFactsCornersTesting.Chains
