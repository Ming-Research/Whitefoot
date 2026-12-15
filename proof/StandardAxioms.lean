import Lean
import WhitefootProof
import Whitefoot

/-!
Every declaration of both models may depend on no axiom beyond Lean's
standard three. An unproved step (`sorry`, the axiom `sorryAx`), an evaluation
the kernel does not check (`native_decide`, which adds an axiom of its own) or
a new `axiom` would add one, and this file would fail to build.

The check enumerates the declarations of every module under `WhitefootProof`,
the model of the active specification, and under `Whitefoot`, the model of
the draft in `spec/next/`, so nothing has to be listed to be checked. A
module prefix is compared by name components, so `Whitefoot` does not take in
`WhitefootProof`. `lake exe coverage` requires `WhitefootProof.lean` and
`Whitefoot.lean` to import every module file under their directories, so every
module is here; a library that contributes no declaration fails the check.
-/

open Lean Elab Command

/-- Fails unless every declaration of every module under `WhitefootProof` and
under `Whitefoot` depends on no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`, and each library contributes at least one declaration. -/
elab "#require_standard_axioms" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for lib in [`WhitefootProof, `Whitefoot] do
    let mut checked : Nat := 0
    let mut bad : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      if lib.isPrefixOf env.header.moduleNames[i]! then
        for name in env.header.moduleData[i]!.constNames do
          let axioms ← liftCoreM <| collectAxioms name
          let extra := axioms.toList.filter (fun a => !standard.contains a)
          unless extra.isEmpty do
            bad := bad + 1
          checked := checked + 1
    if bad != 0 then
      logError m!"TEMPORARY: {bad} declarations of {lib} depend on another axiom"
    if checked == 0 then
      logError m!"found no declaration of the library {lib} to check"
    else
      logInfo m!"{checked} declarations of {lib} depend on no axiom beyond the standard three"

#require_standard_axioms
