import Whitefoot.Realizes

/-!
# What this part gives the construct table (part L2)

The construct table's rows take two things of this part as parameters: the
releases on each edge that leaves scopes, which a row's control carries
(`Control.scopeExit`), and the resolution of a written place to the machine's
places at run time. Whichever of the two parts merges second fits them here
and only here.
-/

namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

/-- The control parameters of an edge that leaves `scopes`, for activation
`act`: the roots that leave scope, every binding of the scopes in their
order, and the releases `edgeReleases` derives, each the place of a binding
live on the edge with the walk of its declared type [STOR-3]. -/
def edgeReleasesFor (tc : TypeCells Ty) (b : Body Ty) (st : AState Ty) (scopes : List (List String))
    (act : ActId) : List Root × List (Place × (Owned → List ObjId)) :=
  (scopes.flatten.map (Root.binding act),
    (edgeReleases b st scopes).map fun (x, t) => (Place.binding act x, releaseWalk tc t))

/-- The run-time resolution of a written place [REF-1]: the referent step
through a local reference variable is replaced by what the variable holds, a
plain reference's place or a range reference's elements, captured when it was
formed, so an index the formation read is never read again; every other step
selects by the values its own symbols take in this step, `val`. -/
def resolvePlace (tc : TypeCells Ty) (b : Body Ty) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace Ty) : Option Sel :=
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    if b.isRef r then
      let start : Option Sel :=
        match st.root? (.binding act r) with
        | some (.ref q) => some (.one q)
        | some (.range b es) => some (.elems b es)
        | _ => none
      rest.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) start
    else concretize tc val st act p
  | _, _ => concretize tc val st act p

end Kernel
