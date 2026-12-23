import Whitefoot.Arrivals
import Whitefoot.StateSource

/-!
# What a root of a state holds in a store

A state's roots are read in a store at the places `placesAt` gives them
(`Arrivals.lean`): a root that stands for what a reference points to, a
reference parameter's referent `x^` or the state an atomic statement's handle
reaches, is where the reference its binding holds points, and any other root
is its activation's binding of its name. These definitions read a root's
content, and a reference parameter's version at the function's entry, by that
placement, for every reader of a state that decides STATE-1 against a store:
the state monitor of `Runs.lean` and the first case's states
(`Fixtures/FirstCaseStates.lean`).
-/

namespace Kernel

/-- What the store holds at the place of a root of an activation, `referent`
naming the binding that holds the reference a root stands for the referent of:
the binding of the root's name, or where that reference points; `none`
where the root has no place or its place holds nothing. A state keeps the
referent of a reference to a run as the run's elements in order, so that is
what such a root holds [REF-4]. -/
def rootHeldBy (referent : String → Option String) (store : Store) (act : ActId) (r : String) : Option Held :=
  match (referent r).bind fun x => store.get? (Place.binding act x) with
  | some (.range _ es _) => some (.owned (projectRange store es))
  | _ => (placesAt store act referent r).bind store.get?

/-- What a root of an activation holds, the binding of a referent root being
the one its name gives (`referentBinding`). -/
def rootHeld (store : Store) (act : ActId) (r : String) : Option Held :=
  rootHeldBy referentBinding store act r

/-- Where a root holds an integer, it is what its place holds. -/
theorem rootHeld_place {store : Store} {act : ActId} {r : String} {bits : Nat} {signed : Bool} {z : Int} {p : Place}
    (h : rootHeld store act r = some (.owned (.int bits signed z))) (hp : placesAt store act referentBinding r = some p) :
    rootHeld store act r = store.get? p := by
  unfold rootHeld rootHeldBy at h ⊢
  split
  · rename_i b es ks he
    simp [he, projectRange] at h
  · rw [hp]
    rfl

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

/-- The run a reference parameter held at the function's entry, by the name
the entry state gives the parameter's value there (`entryRoots`). A state
finds a run's elements by that value alone. -/
def entryRunOf (entry : Store) (act : ActId) (refParams : List String) (x : String) : Option Held :=
  match (refParams.find? fun q => "&" ++ q == x).bind fun q => entry.get? (Place.binding act q) with
  | some (.range b es keys) => some (.range b es keys)
  | _ => none

end Kernel
