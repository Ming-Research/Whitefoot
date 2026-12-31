import Fixtures.KernelRfl
import Fixtures.PendingProgram
import Fixtures.RowsRealized

/-! # The code of the pending case as a term

The kernel reads the source and its sites here from literals. The equalities
that relate them to `Pending.program` are checked beside their use. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites
open Probe.RowsRealized (sourceExpr listExpr)

section
open Lean

def natsExpr (xs : List Nat) : Expr := listExpr (mkConst ``Nat) (xs.map mkNatLit)
def soloExpr : SoloMember → Expr
  | .statement first here => mkApp2 (mkConst ``SoloMember.statement) (natsExpr first) (natsExpr here)
  | .iteration loop => mkApp (mkConst ``SoloMember.iteration) (natsExpr loop)
def solosExpr (xs : List SoloMember) : Expr := listExpr (mkConst ``SoloMember) (xs.map soloExpr)
def siteExpr (s : SourceSite) : Expr :=
  let form := match s.form with
    | .run => ``SiteForm.run
    | .loop => ``SiteForm.loop
    | .certified => ``SiteForm.certified
  mkAppN (mkConst ``SourceSite.mk) #[mkStrLit s.fn, natsExpr s.first, mkNatLit s.count, mkConst form, solosExpr s.outer,
    listExpr (mkApp (mkConst ``List [.zero]) (mkConst ``SoloMember)) (s.inner.map solosExpr)]

open Elab Term in
elab "pending_source%" : term => return sourceExpr program.source

open Elab Term in
elab "pending_sites%" : term => return listExpr (mkConst ``SourceSite) (program.code.sites.map siteExpr)

end

def src : Source := pending_source%
def sites : List SourceSite := pending_sites%
def base : SourceCodeK := codeOf src
def termCode : Started SiteCode := ⟨⟨base, sites⟩, {}, EntryStart.formed_empty⟩

/-- The view of a site, without the point it is launched from. -/
def viewOf (s : SourceSite) : SiteView SitePlace :=
  (s.view src (((s.members base.params src).getD []).map (·.1))).getD (.run [])

end MemberProbe.CopyCases.Pending
