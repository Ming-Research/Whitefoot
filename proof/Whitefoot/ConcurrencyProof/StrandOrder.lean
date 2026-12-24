import Whitefoot.ConcurrencyLemmas

/-!
# The orders between strands and on bindings (#1930)

Proves `StrandsOrdered`, `ActivationsOrdered` and `BindingsOrdered`, each as
`x_of (h₁ : S₁) … : X` with `X` open in `open/` until its premises
are proved. `RaceFree.lean` names the premises each may take.
-/
