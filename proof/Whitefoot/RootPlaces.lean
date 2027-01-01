module

public import Whitefoot.Arrivals
public import Whitefoot.StateSource

/-!
# What a root of a state holds in a store

A state's roots are read in a store at the places `placesAt` gives them
(`Arrivals.lean`): a root that stands for what a reference points to, a
reference parameter's referent `x^` or the state an atomic statement's handle
reaches, is where the reference its binding held pointed at the activation's
entry or at the statement's, and any other root is its activation's binding of
its name. These definitions read a root's content, and a reference parameter's version at the function's entry, by that
placement, for every reader of a state that decides STATE-1 against a store:
the state monitor of `Runs.lean` and the first case's states
(`Fixtures/FirstCaseStates.lean`).
-/

@[expose] public section


namespace Kernel

/-- What the store holds at the place of a root of an activation entered from
`entry`, `place` giving each root's place (`placesAt`) and `referent` naming
the binding that holds the reference a root stands for the referent of;
`none` where the root has no place or its place holds nothing. A state keeps
the referent of a reference to a run a parameter received as the run's
elements in order, so that is what such a root holds [REF-4]. -/
def rootHeldBy (referent : String → Option String) (entry store : Store) (place : String → Option Place)
    (act : ActId) (r : String) : Option Held :=
  match (if (constantOfRoot r).isSome then none else referent r).bind fun x => entry.get? (Place.binding act x) with
  | some (.range _ es _) => some (.owned (projectRange store es))
  | _ => (place r).bind store.get?

/-- What a root of an activation holds in one store, each reference read there:
what a read through the reference reaches at a point, and what a root held at
the activation's entry. The binding of a referent root is the one its name
gives (`referentBinding`), and a constant's root holds the constant's value. -/
def rootHeld (store : Store) (act : ActId) (r : String) : Option Held :=
  match constantOfRoot r with
  | some _ => store.get? (rootPlace act r)
  | none =>
    match referentBinding r with
    | some x =>
      match store.get? (Place.binding act x) with
      | some (.ref p _) => store.get? p
      | some (.range _ es _) => some (.owned (projectRange store es))
      | _ => none
    | none => store.get? (Place.binding act r)

/-- Where the referent of a binding holds an integer, the binding holds a
reference to one place, which holds it. -/
theorem rootHeld_int {store : Store} {act : ActId} {r x : String} {bits : Nat} {signed : Bool} {z : Int}
    (off : constantOfRoot r = none) (hr : referentBinding r = some x) (h : rootHeld store act r = some (.owned (.int bits signed z))) :
    ∃ p ks, store.get? (Place.binding act x) = some (.ref p ks) ∧
      store.get? p = some (.owned (.int bits signed z)) := by
  unfold rootHeld at h
  rw [off, hr] at h
  dsimp only at h
  split at h
  · rename_i p ks he
    exact ⟨p, ks, he, h⟩
  · simp [projectRange] at h
  · contradiction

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

/-- The reference a parameter held at the function's entry, by the name the
entry state gives the parameter's value there (`entryRoots`). A state finds a
run's elements, and the key sets of any reference, by that value alone. -/
def entryRunOf (entry : Store) (act : ActId) (refParams : List String) (x : String) : Option Held :=
  match (refParams.find? fun q => "&" ++ q == x).bind fun q => entry.get? (Place.binding act q) with
  | some (.owned _) | none => none
  | some h => some h

end Kernel
