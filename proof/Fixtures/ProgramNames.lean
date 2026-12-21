import Whitefoot.Ownership
import Whitefoot.Modules.Inventory

/-!
# Chapter 7's names do not hide the module model's

A file under `Kernel` that imports the ownership model and writes
`open Modules (Program Target)` must read those two names as the module
model's. Lean looks a name up in the enclosing namespaces before an `open`,
so a `Kernel.Program` or a `Kernel.Target` of the ownership model would take
the name instead. `keepProgram` has no `Program` argument, as
`Modules.Program` has none, and `targetDomains` reads `Target.domains`, which
only `Modules.Target` has.
-/

namespace Kernel.ProgramNames

open Modules (Program Target Domain)

def keepProgram (p : Program) : Program := p

def targetDomains (t : Target) : List Domain := t.domains

example : OwnProgram Nat = List (Body Nat) := rfl

example : AssignTarget := .displaces

end Kernel.ProgramNames
