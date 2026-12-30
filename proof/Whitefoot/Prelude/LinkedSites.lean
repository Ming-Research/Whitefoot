import Whitefoot.Prelude.LinkedPoints
import Whitefoot.Prelude.Linked
import Whitefoot.SourceSitesFollow

/-! # Running source sites with supplied definitions

MemberAt has already redirected places to the owning activation and marked
the return point of a member. Translate the control points only. In
particular the callee can be a supplied entry while the continuation is
still a source point carrying its member. -/

namespace Kernel.Prelude
open LinkedPoints

/-- The site machine with the supplied table at the same point type.
The source entry and all member continuations remain source points. -/
structure LinkedSites where
  sites : SiteCode
  definitions : List (Definition SourcePt)

instance : Code LinkedSites SourcePt where
  entry c := c.sites.base.source.entryPt
  rowAt c := linkedRow c.definitions c.sites.rowAt

/-- Resolve calls, declarations and executable rows from one table.
An empty table is a successful link. A failed specialization has no code. -/
def LinkedSites.ofSource (inv : Inventory) (inputs : Inputs) (prm : RowParams) (src : Source)
    (apps : List Application) (calls : List ((String × Nat) × CallName)) : Option LinkedSites := do
  let definitions ← sourceDefinitions inv inputs apps
  let source := sourceWithDefinitions definitions src calls
  let params := linkedParams prm (executionCells inv inputs) apps (definitions.map (·.fn)) calls
  return { sites := siteCodeOf { source, params }, definitions }

theorem LinkedSites.rowAt_supplied {c : LinkedSites} {pt : SourcePt} {name : String}
    {row : ActId → Row SourcePt} (found : suppliedRow? c.definitions pt = some (name, row)) (a : ActId) :
    Code.rowAt c pt a = row a :=
  linkedRow_at found c.sites.rowAt a

theorem LinkedSites.rowAt_cases (c : LinkedSites) (pt : SourcePt) (a : ActId) :
    (suppliedRow? c.definitions pt = none ∧ Code.rowAt c pt a = Code.rowAt c.sites pt a) ∨
      ∃ name row, suppliedRow? c.definitions pt = some (name, row) ∧ Code.rowAt c pt a = row a := by
  cases h : suppliedRow? c.definitions pt with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    change linkedRow c.definitions c.sites.rowAt pt a = c.sites.rowAt pt a
    rw [linkedRow, h]
  | some pair =>
    obtain ⟨name, row⟩ := pair
    exact .inr ⟨name, row, rfl, rowAt_supplied h a⟩

/-- Only the site branch of a successful plain step implies source
membership. The other branch keeps the actual row and its control. -/
theorem LinkedSites.ran {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (formed : SitesFormed c.sites) {pt : SourcePt} {a : ActId} {reach : StrandReach}
    {s out : Store} {acc events : List RowEvent} {ctl : Control SourcePt} (plain : pt.caller = none)
    (ran : execRow reach (Code.rowAt c pt a) s acc = .ok out events ctl) :
    (c.sites.base.source.has pt ∧ suppliedRow? c.definitions pt = none ∧
      Code.rowAt c pt a = Code.rowAt c.sites pt a) ∨
    ∃ name row, suppliedRow? c.definitions pt = some (name, row) ∧
      execRow reach (row a) s acc = .ok out events ctl ∧
      ((∃ value, ctl = .ret [value]) ∨
        (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
          ∃ i after, pt = suppliedPt i ∧ suppliedRow? c.definitions (resumePt i) = some (name, after) ∧
            ∀ p ∈ ctl.continuations, p = resumePt i)) := by
  rcases c.rowAt_cases pt a with ⟨absent, eq⟩ | ⟨name, row, found, eq⟩
  · rw [eq] at ran
    exact .inl ⟨SiteCode.has_of_ran formed plain ran, absent, eq⟩
  · refine .inr ⟨name, row, found, ?_, linkedRow_control linked found (site := c.sites.rowAt) (a := a) ran⟩
    rw [eq] at ran
    exact ran

/-- Calls and starts cannot come from a supplied row. This conclusion
needs no hypothesis that excludes a supplied frame from the stack. -/
theorem LinkedSites.source_of_transfer {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (formed : SitesFormed c.sites) {pt : SourcePt} {a : ActId} {reach : StrandReach}
    {s out : Store} {acc events : List RowEvent} {ctl : Control SourcePt} (plain : pt.caller = none)
    (ran : execRow reach (Code.rowAt c pt a) s acc = .ok out events ctl)
    (transfer : ¬ ownedByNoKind ctl) (nonreturn : ∀ value, ctl ≠ .ret [value]) :
    c.sites.base.source.has pt ∧ Code.rowAt c pt a = Code.rowAt c.sites pt a := by
  rcases LinkedSites.ran linked formed plain ran with ⟨source, _, eq⟩ | ⟨_, _, _, _, control⟩
  · exact ⟨source, eq⟩
  · rcases control with ⟨v, eq⟩ | ⟨own, _⟩
    · exact (nonreturn v eq).elim
    · exact (transfer own).elim

private def linkControl : Control SourcePt → Control (CallPoint SourcePt)
  | .goto q => .goto (linkedAt q)
  | .call e args dests q => .call (linkedAt e) args dests (linkedAt q)
  | .ret vs => .ret vs
  | .tail e args rel => .tail (linkedAt e) args rel
  | .start e args dest q release => .start (linkedAt e) args dest (linkedAt q) release
  | .join q => .join (linkedAt q)
  | .joinOne dest q => .joinOne dest (linkedAt q)
  | .overlap ms cells q => .overlap (ms.map fun (e, args) => (linkedAt e, args)) cells (linkedAt q)
  | .create k walk v dest q => .create k walk v dest (linkedAt q)
  | .share o dest q => .share o dest (linkedAt q)
  | .close h dest q => .close h dest (linkedAt q)
  | .scopeExit ends rel q => .scopeExit ends rel (linkedAt q)
  | .atomicBegin o h q => .atomicBegin o h (linkedAt q)
  | .atomicEnd q => .atomicEnd (linkedAt q)
  | .host fn args waits dest writes q => .host fn args waits dest writes (linkedAt q)
  | .input dest q => .input dest (linkedAt q)
  | .endExecution fn args status dest => .endExecution fn args status dest

private def linkRow : Row SourcePt → Row (CallPoint SourcePt)
  | .read p k => .read p fun h => linkRow (k h)
  | .consume p k mark => .consume p (fun h => linkRow (k h)) mark
  | .write p v n => .write p v (linkRow n)
  | .claim p u k => .claim p u fun h => linkRow (k h)
  | .outside why => .outside why
  | .finish c => .finish (linkControl c)

/-- Install the derived site rows for the source of this link. The linked
definitions still dispatch their own entries and resumptions. -/
def LinkedCode.withSites (code : LinkedCode SourcePt) (src : Source) (prm : RowParams) : LinkedCode SourcePt :=
  let c := siteCodeOf { source := src, params := prm }
  { code with source := fun pt act => linkRow (c.rowAt pt act) }

end Kernel.Prelude
