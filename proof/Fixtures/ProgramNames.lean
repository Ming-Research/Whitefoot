import Whitefoot.Ownership
import Whitefoot.Modules.Inventory
import Whitefoot.Rows
import Whitefoot.SourceSites
import Whitefoot.Permission
import Whitefoot.Boundary
import Whitefoot.OwnProofs.DistinctReleases

/-!
# Chapter 7's names do not hide the module model's

A file under `Kernel` that imports the ownership model and writes
`open Modules (Program Target)` must read those two names as the module
model's. Lean looks a name up in the enclosing namespaces before an `open`,
so a `Kernel.Program` or a `Kernel.Target` of the ownership model would take
the name instead. `keepProgram` has no `Program` argument, as
`Modules.Program` has none, and `targetDomains` reads `Target.domains`, which
only `Modules.Target` has. The same holds for `Params`, `Site`, `Rejection` and
`Param`: the rows' parameters, the source sites, the permission rejection and
the boundary parameter of the ownership model are `RowParams`, `SourceSite`,
`PermissionRejection` and `BoundaryParam` (`ExitPlaces.ReleaseSite` for the
release site of the exit proofs), so `paramsPrel`, `siteFile`, `rejectionSite`
and `paramKind` read fields only the module model's four have.
-/

namespace Kernel.ProgramNames

open Modules (Program Target Domain Params Site Rejection Param FileId)

def keepProgram (p : Program) : Program := p

def targetDomains (t : Target) : List Domain := t.domains

def paramsPrel (p : Params) : List (String × Domain) := p.prel

def siteFile (s : Site) : FileId := s.file

def rejectionSite (r : Rejection) : Site := r.site

def paramKind (p : Param) : String := p.kind

example : OwnProgram Nat = List (Body Nat) := rfl

example : AssignTarget := .displaces

end Kernel.ProgramNames
