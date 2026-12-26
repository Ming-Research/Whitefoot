import Fixtures.KeptProbeDefs
namespace KeptFactsCornersTesting.Chains
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open Chosen (atMost)
#eval ask "calls lo5 sizes" calls (Elements.every lo 5) false
#eval ask "calls hi5" calls (Elements.every hi 5)
#eval ask "calls hi4" calls (Elements.every hi 4)
#eval ask "calls lo5" calls (Elements.every lo 5)
end KeptFactsCornersTesting.Chains
