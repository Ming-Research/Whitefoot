import Fixtures.KeptProbeDefs
namespace KeptFactsCornersTesting.Chains
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open Chosen (atMost)
#eval ask "calls lo5 one" calls (Elements.every lo 5) true
end KeptFactsCornersTesting.Chains
