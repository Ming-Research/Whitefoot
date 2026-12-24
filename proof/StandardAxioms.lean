import Lean
import WhitefootProof
import Whitefoot
import Fixtures

/-!
Every declaration of both models and of their fixtures may depend on no axiom beyond Lean's
standard three. An unproved step (`sorry`, the axiom `sorryAx`), an evaluation
the kernel does not check (`native_decide`, which adds an axiom of its own) or
a new `axiom` would add one, and this file would fail to build.

The check enumerates the declarations of every module under `WhitefootProof`,
the model of the active specification, under `Whitefoot`, the model of the
draft in `spec/next/`, and under `Fixtures`, the programs and cases both models
are tried on, so nothing has to be listed to be checked and nothing is exempt.
A module prefix is compared by name components, so `Whitefoot` does not take in
`WhitefootProof`. `lake exe coverage` requires `WhitefootProof.lean`,
`Whitefoot.lean` and `Fixtures.lean` to import every module file under their
directories, so every module is here. Each root must contribute declarations.
-/

open Lean Elab Command

/-- Fails unless every declaration of every module under `WhitefootProof`,
`Whitefoot` and `Fixtures` depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and each root contributes at least one
declaration. -/
elab "#require_standard_axioms" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`WhitefootProof, `Whitefoot, `Fixtures] do
    let mut checked : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      if root.isPrefixOf env.header.moduleNames[i]! then
        for name in env.header.moduleData[i]!.constNames do
          let axioms ← liftCoreM <| collectAxioms name
          let extra := axioms.toList.filter (fun a => !standard.contains a)
          unless extra.isEmpty do
            logError m!"{name} depends on {extra}"
          checked := checked + 1
    if checked == 0 then
      logError m!"found no declaration under {root} to check"
    else
      logInfo m!"{checked} declarations of {root} depend on no axiom beyond the standard three"

#require_standard_axioms
