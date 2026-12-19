import Whitefoot.Arrivals
import Whitefoot.StateSource

/-!
# What a root of a state holds in a store

A state's roots are read in a store at the places `placesAt` gives them
(`Arrivals.lean`): a root that stands for what a reference points to, a
reference parameter's referent `x^` or the state an atomic statement's handle
reaches, is where the reference its binding holds points, and any other root
is its activation's binding of its name. These two definitions read a root's
content, and a reference parameter's version at the function's entry, by that
placement, for every reader of a state that decides STATE-1 against a store:
the state monitor of `Runs.lean` and the first case's states
(`Fixtures/FirstCaseStates.lean`).
-/

namespace Kernel

/-- What the store holds at the place of a root of an activation: the binding
of its name, or where the reference its referent root stands for points; `none`
where the root has no place or its place holds nothing. -/
def rootHeld (store : Store) (act : ActId) (r : String) : Option Held :=
  (placesAt store act referentBinding r).bind store.get?

/-- The content of a version with no cases at a function's entry, read from
the activation's entry store: a value parameter's version holds the binding's
value, and the version of a reference parameter's referent root holds what the
entry store holds where the reference then pointed. `params` lists the
function's parameters and `refParams` its reference parameters. -/
def entryBaseOf (entry : Store) (act : ActId) (params refParams : List String) (x : String) : Option Owned :=
  let held : Option Held :=
    match params.find? fun q => entryVerName q == x with
    | some q => entry.get? (Place.binding act q)
    | none =>
      match refParams.find? fun q => entryVerName (referentName q) == x with
      | some q => rootHeld entry act (referentName q)
      | none => none
  match held with
  | some (.owned o) => some o
  | _ => none

end Kernel
