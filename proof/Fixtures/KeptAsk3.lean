import Fixtures.KeptProbeDefs
namespace KeptFactsCornersTesting.Chains
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open Chosen (atMost)
#eval ask "ranged2 hi5" (ranged 2) (Elements.every hi 5) false false
#eval ask "ranged1 lo5" (ranged 1) (Elements.every lo 5)
#eval ask "ranged2 hi4" (ranged 2) (Elements.every hi 4)
#eval ask "ranged2 lo5" (ranged 2) (Elements.every lo 5)
end KeptFactsCornersTesting.Chains
