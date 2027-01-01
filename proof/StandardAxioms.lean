import Lean
import StandardAxioms.Instances
import Whitefoot
import Fixtures

/-!
Every declaration of the model and of its fixtures may depend on no axiom beyond Lean's
standard three. An unproved step (`sorry`, the axiom `sorryAx`), an evaluation
the kernel does not check (`native_decide`, which adds an axiom of its own) or
a new `axiom` would add one, and this file would fail to build.

The check enumerates the declarations of every module under `Whitefoot`, the
model of the specification, and under `Fixtures`, the programs and cases it
is tried on, so nothing has to be listed to be checked and nothing is exempt.
`lake exe coverage` requires `Whitefoot.lean` and `Fixtures.lean` to import
every module file under their directories, so every module is here. Each root must contribute declarations.
-/

open Lean Elab Command

#require_standard_axioms
