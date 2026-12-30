import Whitefoot.Prelude.LinkedPoints
import Whitefoot.Prelude.Linked
import Whitefoot.SourceSitesFollow
import Whitefoot.StateProof.Basics
import Whitefoot.OwnProofs.Common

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

/-- Locate the unrenamed builder at the application index, retaining
the selected contract recorded by the linker. -/
theorem LinkedSites.definition_at {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    ∃ orig, supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some orig ∧
      c.definitions[i]? = some { orig with fn := { orig.fn with name := app.id }, selected := some sel } := by
  have bound : i < c.definitions.length := by
    rw [linkDefinitions_length linked]
    exact (List.getElem?_eq_some_iff.mp index).1
  have hd := List.getElem?_eq_getElem bound
  obtain ⟨_, _, orig, at_, spec, built, eq⟩ := linkDefinitions_at linked hd
  cases Option.some.inj (at_.symm.trans index)
  cases Option.some.inj (spec.symm.trans chosen)
  exact ⟨orig, built, hd.trans (congrArg some eq)⟩

/-- Both actual phases of a shared or frozen constructor. The walk
uses the selected parameter type and the execution's map inputs. -/
theorem LinkedSites.object_rows {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    {param : BoundaryParam Ty} {kind : ObjKind}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (params : sel.fn.boundary.params = [param])
    (creator : objectOp sel.fn.name (releaseWalk (executionCells inv inputs) param.type) =
      some (.create kind (releaseWalk (executionCells inv inputs) param.type))) :
    (∀ a, Code.rowAt c (suppliedPt i) a = takeArg (executionCells inv inputs) a param fun h =>
      (ObjectOp.create kind (releaseWalk (executionCells inv inputs) param.type)).apply h
        (resultPlace a) (resumePt i)) ∧
    (∀ a, Code.rowAt c (resumePt i) a = takeResult a) := by
  obtain ⟨orig, built, hd⟩ := LinkedSites.definition_at linked index chosen
  unfold supply at built
  split at built
  · simp only [params, supplyObject, creator] at built
    cases Option.some.inj built
    constructor
    · intro a
      change linkedRow c.definitions c.sites.rowAt (suppliedPt i) a = _
      rw [linkedRow, suppliedRow?_entry, hd]
      rfl
    · intro a
      change linkedRow c.definitions c.sites.rowAt (resumePt i) a = _
      rw [linkedRow, suppliedRow?_resume, hd]
      rfl
  · cases built

/-- The word constructor has no argument. Its first row creates Open
before a machine step is needed to assign the object's identity. -/
theorem LinkedSites.decision_rows {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : sel.fn.name = "decision_cell_new") (params : sel.fn.boundary.params = []) :
    (∀ a, Code.rowAt c (suppliedPt i) a = .finish (.create .word
      (releaseWalk (executionCells inv inputs) (Ty.prelude "DecisionState" []))
      (.agg false 0 .nil) (resultPlace a) (resumePt i))) ∧
    (∀ a, Code.rowAt c (resumePt i) a = takeResult a) := by
  obtain ⟨orig, built, hd⟩ := LinkedSites.definition_at linked index chosen
  have named : supplyNamed (executionCells inv inputs) inputs sel.fn (suppliedPt i) (resumePt i) =
      some orig := by
    unfold supply at built
    split at built
    · have noWindow : windowRows.find? (fun r => r.op.spelling == "decision_cell_new") = none := by rfl
      simp only [params, name, noWindow] at built
      obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
      exact built
    · cases built
  simp only [supplyNamed, name] at named
  cases named
  constructor
  · intro a
    change linkedRow c.definitions c.sites.rowAt (suppliedPt i) a = _
    rw [linkedRow, suppliedRow?_entry, hd]
    rfl
  · intro a
    change linkedRow c.definitions c.sites.rowAt (resumePt i) a = _
    rw [linkedRow, suppliedRow?_resume, hd]
    rfl

/-- A close has a private default result even if no state is handed
back. The receiver is the same place consumed by the continuation. -/
theorem LinkedSites.close_rows {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    {param : BoundaryParam Ty}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : sel.fn.name = "shared_close") (params : sel.fn.boundary.params = [param]) :
    (∀ a, Code.rowAt c (suppliedPt i) a =
      .write (resultPlace a) (.owned (.agg false 0 .nil))
        (.finish (.close (Place.binding a param.name) (resultPlace a) (resumePt i)))) ∧
    (∀ a, Code.rowAt c (resumePt i) a = takeResult a) := by
  obtain ⟨orig, built, hd⟩ := LinkedSites.definition_at linked index chosen
  have other : objectOp "shared_close" (releaseWalk (executionCells inv inputs) param.type) = none := by rfl
  unfold supply at built
  split at built
  · simp only [params, supplyObject, name, other, beq_self_eq_true, ↓reduceIte] at built
    cases Option.some.inj built
    constructor
    · intro a
      change linkedRow c.definitions c.sites.rowAt (suppliedPt i) a = _
      rw [linkedRow, suppliedRow?_entry, hd]
      rfl
    · intro a
      change linkedRow c.definitions c.sites.rowAt (resumePt i) a = _
      rw [linkedRow, suppliedRow?_resume, hd]
      rfl
  · cases built

/-- The result is the value at the redirected place immediately before
the actual consume, with the corresponding access appended to the prefix. -/
theorem takeResult_ran {P : Type} {a : ActId} {reach : StrandReach} {s out : Store}
    {acc events : List RowEvent} {ctl : Control P}
    (ran : execRow reach (takeResult a) s acc = .ok out events ctl) :
    let q := (resultPlace a).redirectBy reach.redirect
    ∃ value, ctl = .ret [value] ∧ s.get? q = some (.owned value) ∧ s.put q none = some out ∧
      events = acc ++ [.access { kind := .consume, place := q } none] := by
  simp only [takeResult, execRow] at ran
  split at ran
  · rename_i h t _ got put
    cases h with
    | owned v =>
      simp only [ret, execRow] at ran
      cases ran
      exact ⟨v, rfl, got, put, rfl⟩
    | ref | range => cases ran
  · cases ran

/-- The receiver gets the value from this step's pre-store. This holds
also with recording disabled and makes no assumption about scheduling. -/
theorem endOfLife_receiver {P : Type} {m n : Machine P} {s : StrandId} {o : ObjId}
    {dest : Place} {pend : List Pending}
    (step : endOfLife m s o (some dest) = .ok (n, pend)) :
    ∃ ob state, m.obj? o = some ob ∧
      m.store.get? ⟨ob.kind.root o, []⟩ = some state ∧
      n.store.get? dest = some state.received ∧ pend = [] := by
  simp only [endOfLife, Option.isSome_some, Machine.emit_store, Machine.setObj] at step
  split at step
  · cases step
  rename_i ob found
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  rename_i state got
  split at step
  · cases step
  rename_i out put
  cases step
  refine ⟨ob, state, found, got, ?_, rfl⟩
  rw [Machine.emit_store]
  exact StateProof.get?_put_self put

/-- Match the consumed result to this handback across an interval
that preserves the receiver. The interval and the object's freedom
from holders are separate obligations of the execution proof. -/
theorem close_result_value {P : Type} {m n : Machine P} {s : StrandId} {o : ObjId}
    {dest : Place} {pend : List Pending} {a : ActId} {reach : StrandReach}
    {store out : Store} {acc events : List RowEvent} {rs : List Owned}
    (step : endOfLife m s o (some dest) = .ok (n, pend))
    (shared : ∀ ob, m.obj? o = some ob → ob.kind = .shared)
    (kept : store.get? ((resultPlace a).redirectBy reach.redirect) = n.store.get? dest)
    (ran : execRow reach (takeResult a) store acc = .ok out events (Control.ret (P := P) rs)) :
    ∃ v, m.store.get? ⟨.state o, []⟩ = some (.owned v) ∧ rs = [.agg false 1 (.full v .nil)] := by
  obtain ⟨ob, state, found, got, wrote, _⟩ := endOfLife_receiver step
  obtain ⟨value, retEq, read, _, _⟩ := takeResult_ran ran
  rw [shared ob found] at got
  have eq := Option.some.inj (read.symm.trans (kept.trans wrote))
  cases state with
  | owned v =>
    cases eq
    cases retEq
    exact ⟨v, got, rfl⟩
  | ref | range => cases eq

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
