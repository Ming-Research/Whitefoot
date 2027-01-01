import Fixtures.KernelRfl
import Fixtures.PendingProgram
import Fixtures.RowsRealized

/-! # The code of the pending case as a term

The kernel reads the source and its sites here from literals. The equalities
that relate them to `Pending.program` are evaluated here, not proved. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites
open Probe.RowsRealized (sourceExpr listExpr)

def natsExpr (xs : List Nat) : Lean.Expr := listExpr (Lean.mkConst ``Nat) (xs.map Lean.mkNatLit)
def soloExpr : SoloMember → Lean.Expr
  | .statement first here => Lean.mkApp2 (Lean.mkConst ``SoloMember.statement) (natsExpr first) (natsExpr here)
  | .iteration loop => Lean.mkApp (Lean.mkConst ``SoloMember.iteration) (natsExpr loop)
def solosExpr (xs : List SoloMember) : Lean.Expr := listExpr (Lean.mkConst ``SoloMember) (xs.map soloExpr)
def innerExpr (s : InnerSite) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``InnerSite.mk) #[natsExpr s.first, solosExpr s.outer, solosExpr s.members, Lean.toExpr s.joins]
def siteExpr (s : SourceSite) : Lean.Expr :=
  let form := match s.form with
    | .run => ``SiteForm.run
    | .loop => ``SiteForm.loop
    | .certified => ``SiteForm.certified
  Lean.mkAppN (Lean.mkConst ``SourceSite.mk) #[Lean.mkStrLit s.fn, natsExpr s.first, Lean.mkNatLit s.count, Lean.mkConst form, solosExpr s.outer,
    listExpr (Lean.mkConst ``InnerSite) (s.inner.map innerExpr)]

open Lean Elab Term in
elab "pending_source%" : term => return sourceExpr program.source

open Lean Elab Term in
elab "pending_sites%" : term => return listExpr (Lean.mkConst ``SourceSite) (program.code.sites.map siteExpr)

def src : Source := pending_source%
def sites : List SourceSite := pending_sites%

-- `sourceExpr` leaves out only the linked declarations, and there are none.
#guard sourceExpr src == sourceExpr program.source && program.source.linked.isEmpty
#guard sites.map siteExpr == program.code.sites.map siteExpr

/-- The rows of the program, with the walks that release a call statement's
result. `codeOf` gives none, so there a call of a `unit` function has no
destination, while chapter 9 has one for each declared result. -/
def base : SourceCodeK :=
  let c := codeOf src
  { c with params := { c.params with discarded := fun _ g => some (g.resultTypes.map fun _ => secondCaseWalk) } }
def termCode : Started SiteCode := ⟨⟨base, sites⟩, {}, EntryStart.formed_empty⟩

/-- The view of a site, without the point it is launched from. -/
def viewOf (s : SourceSite) : SiteView SitePlace :=
  (s.view src (((s.members base.params src).getD []).map (·.1))).getD (.run [])

end MemberProbe.CopyCases.Pending
