module

public import Whitefoot.Realizes
public import Whitefoot.Rows

/-!
# What this part gives the construct table (part L2)

The construct table's rows take as parameters the
releases on each edge that leaves scopes, which a row's control carries
(`Control.scopeExit`), the release of a whole-statement start's result
(`Control.start`), and the resolution of a written place to the machine's
places at run time (`resolvePlace`, which `Realizes.lean` defines, since a
realized formation binds what it selects). Whichever of the two parts merges
second fits them here and only here.

Part L2's rows (`Rows.lean`) take the releases as `RowParams.release`, whose
type is the releases `edgeReleasesFor` gives, and `releaseParam` builds that
parameter from this part's analysis. The names that leave scope, the first
of what `edgeReleasesFor` gives, are every binding of the scopes, which the
rows name themselves from the source. The rows read through a reference
variable by `derefStep`, a plain reference's one place or a range
reference's element at a subscript's offset, as `resolvePlace` does, and a
field step by `RowParams.step`, which finds a field by where the source
selects it and so by the type it is taken of. The bodies are read from the
source at the points of its rows (`readBodies`, `ReadBodies/Body.lean`), each
binding named as the rows name its root, and `ReadBodies.params`
(`ReadBodies/Releases.lean`) gives the rows these parameters from them.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- The control parameters of an edge that leaves `scopes`, for activation
`act`: the names that leave scope, every binding of the scopes in their
order, and the releases `edgeReleases` derives, each the place of a binding
live on the edge with the walk of its declared type [STOR-3]. -/
def edgeReleasesFor (tc : TypeCells Ty) (b : Body Ty) (st : AState Ty) (scopes : List (List String))
    (act : ActId) : List String × List (Place × (Owned → List ObjId)) :=
  (scopes.flatten,
    (edgeReleases b st scopes).map fun (x, t) => (Place.binding act x, releaseWalk tc t))

/-- Part L2's release parameter from this part's analysis: on an edge from
point `pt` that leaves the bindings `gone`, the releases `edgeReleasesFor`
derives [STOR-3]. `edge` gives, for the point and those bindings, the body of
the point's function, the analysis state at the point and the scopes the
edge leaves. A body read off the derivation tree gives each binding a scope
of its own, the last declared first, as the rows' controls list the bindings
that leave scope. The releases and their order are those of one scope per
block with its bindings in declaration order (`edgeReleases`). -/
def releaseParam (tc : TypeCells Ty)
    (edge : SourcePt → List String → Body Ty × AState Ty × List (List String)) :
    SourcePt → ActId → List String → List (Place × (Owned → List ObjId)) :=
  fun pt act gone =>
    let (b, st, scopes) := edge pt gone
    (edgeReleasesFor tc b st scopes act).2

/-- Install the derived result release at each typed call site [WAIT-3].
`typesAt` gives the resolved callee's instantiated result types in ordinal
order. -/
def RowParams.withResultTypes (prm : RowParams) (tc : TypeCells Ty)
    (typesAt : SourcePt → SourceFn → Option (List Ty)) : RowParams :=
  { prm with resultRelease := fun pt callee => (typesAt pt callee).map (resultListWalk tc) }

end Kernel
