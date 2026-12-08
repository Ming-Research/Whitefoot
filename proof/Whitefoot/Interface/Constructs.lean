import Whitefoot.Realizes
import Whitefoot.Rows

/-!
# What this part gives the construct table (part L2)

The construct table's rows take two things of this part as parameters: the
releases on each edge that leaves scopes, which a row's control carries
(`Control.scopeExit`), and the resolution of a written place to the machine's
places at run time. Whichever of the two parts merges second fits them here
and only here.

Part L2's rows (`Rows.lean`) take the releases as `Params.release`, whose
type is the releases `edgeReleasesFor` gives, and `releaseParam` builds that
parameter from this part's analysis. The roots that leave scope, the first
of what `edgeReleasesFor` gives, are every binding of the scopes, which the
rows name themselves from the source. The rows read through a reference
variable by `derefStep`, a plain reference's one place or a range
reference's element at a subscript's offset, as `resolvePlace` does, and a
field step by `Params.step`. What reads a body and its analysis points off
L2's derivation tree, naming each binding as the rows name its root, neither
part has written: until it is, the rows run under the provisional
parameters of `Fixtures/Provisional.lean`, which release nothing.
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

/-- Part L2's release parameter from this part's analysis: on an edge from
point `pt` that leaves the bindings `gone`, the releases `edgeReleasesFor`
derives [STOR-3]. `edge` gives, for the point and those bindings, the body of
the point's function, the analysis state at the point and the scopes the
edge leaves, innermost first, each in declaration order, which is what
reading a body off the derivation tree gives. -/
def releaseParam (tc : TypeCells Ty)
    (edge : SourcePt → List String → Body Ty × AState Ty × List (List String)) :
    SourcePt → ActId → List String → List (Place × (Owned → List ObjId)) :=
  fun pt act gone =>
    let (b, st, scopes) := edge pt gone
    (edgeReleasesFor tc b st scopes act).2

end Kernel
