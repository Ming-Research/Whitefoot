import Fixtures.KeptProbeDefs
namespace KeptFactsCornersTesting.Chains
open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open Chosen (atMost)
#eval show_ calls (Elements.every lo 5)
#eval ask "ranged2 hi5" (ranged 2) (Elements.every hi 5)
#eval ask "ranged2 hi4" (ranged 2) (Elements.every hi 4)
#eval ask "ranged2 lo5" (ranged 2) (Elements.every lo 5)
#eval ask "ranged1 lo5" (ranged 1) (Elements.every lo 5)
#eval ask "literals2" (literals 2) (is (.index (n "xs") (lit 1)) 5)
#eval ask "whole2" (whole 2) (atMost (hi (n "t")) 8)
#eval ask "calls lo i" calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
end KeptFactsCornersTesting.Chains
