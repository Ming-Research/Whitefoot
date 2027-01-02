module

public import Whitefoot.Prelude.Supplied
public import Whitefoot.SuppliedConditions
public import Whitefoot.WindowRecords

/-!
# What the return of a library call takes of the program (#2274)

`SuppliedWriteReading` compares the declarations, rows and effects of the
library definitions with the views their callers read, and `SuppliedTables`
adds the operation table's part. Only `evaluated` speaks of an execution.
None of them speaks of the caller's versions or of the store after a call.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Prelude

/-- Selecting a named window part uses the window's own descriptor. -/
def WindowSlotsFixed (σ : StateSetting) : Prop :=
  ∀ ty a part i j, σ.rowSlots ty a (.window part) i = σ.rowSlots ty a (.window part) j

/-- The shapes of writes in the supplied boundaries. For a single
slot the operation must have a table row, so it is not widened. -/
inductive SuppliedRegion (op : Option String) : RowRegion → Prop where
  | whole : SuppliedRegion op { path := [] }
  | measure (x : String) : SuppliedRegion op { path := [], selection := .measure x }
  | window (part : String) (precise : op.isSome = true ∨ reachedPart part = part) :
      SuppliedRegion op { path := [], selection := .window part }

/-- #2173 reads both contexts from the same declaration. Membership
of invariant positions alone does not identify the ordered clauses. -/
def SuppliedContexts (R : Reader) (src : SourceProgram) : Prop :=
  ∀ caller offset t entry sig ty written d,
    (R.params src).target caller offset = some t → t.kind = .supplied entry →
    R.declaration src t.name = some (sig, ty, written) →
    (R.stateParams src).declared t.name = some d → sig.ctx = d.ctx

/-- #2173 reads the parameter modes of the selected close instance. -/
def CloseModes (R : Reader) (src : SourceProgram) : Prop :=
  ∀ caller offset t entry, (R.params src).target caller offset = some t →
    t.kind = .supplied entry → t.closes = true → ∀ p ∈ t.params, p.2 = .owned

/-- The code and point layout use the same instance. Only a definition
with a second phase has to identify a continuation in the layout. -/
def RowsFromSupplyFor {C : Type} [Code C SourcePt] (code : C) (layout : PointLayout SourcePt) : Prop :=
  ∀ pt name, layout.supplied pt = some name →
    ∃ tc inputs fn types consts entry next d row,
      supply tc inputs fn types consts entry next = some (d : Definition SourcePt) ∧
      (row = d.first ∨ d.after = some row) ∧
      (∀ a, Code.rowAt code pt a = row a) ∧
      (d.after.isSome = true → layout.supplied next = some name)

/-- `RowsFromSupplyFor` of the code and layout a reader executes. -/
abbrev RowsFromSupply (R : Reader) (src : SourceProgram) : Prop :=
  RowsFromSupplyFor (R.code src) (R.layout src)

/-- The declarations (#2474), the linked rows (#2452) and the chapter setting,
as the store after a library call reads them. None depends on an execution,
the places a call changed or a choice of valuation. -/
structure SuppliedWriteReading (R : Reader) (src : SourceProgram) : Prop where
  contexts : SuppliedContexts R src
  modes : CloseModes R src
  rows : RowsFromSupply R src
  slots : WindowSlotsFixed (R.setting src)
  regions : ∀ pt name, (R.layout src).supplied pt = some name →
    ∀ x r, (x, r) ∈ (R.setting src).rowWrites name → SuppliedRegion ((R.setting src).rowOp name) r

/-- The evaluation of a retained-window operation succeeds, with one window
for each place its operands name. `rowExecuted` alone holds where the
evaluation gives nothing. -/
def completeWindows (σ : StateSetting) (op : String) (before : Store)
    (params : List (RootEntry σ.toRelSetting)) : Bool :=
  (storeGives σ op before params).any fun out => out.1.length == (windowPlaces params).length

/-- The reference parameters of a signature with their positions among all
its parameters. -/
def signatureRefs {σ : StateSetting} (ps : List (String × σ.Ty × Bool)) (base : Nat) : List (String × Nat) :=
  (ps.zipIdx base).filterMap fun p => if p.1.2.2 then some (p.1.1, p.2) else none

/-- Each window a row of the table gives is an aggregate. -/
def WindowResultsShaped (σ : StateSetting) : Prop :=
  ∀ op row, windowRows.find? (·.op.spelling == op) = some row →
    ∀ xs ws x, σ.rowStored op xs = some (ws, x) → ∀ w ∈ ws, w.shape.isSome = true

/-- The two kinds of operation a library function can be: a row of the window
table, which takes a reference, or the construction of one instance, whose
reference parameters are ranges. The positions of the references are those of
the function's declaration. -/
structure SuppliedOperation (σ : StateSetting) (fn op : String) (sig : EntrySig σ) : Prop where
  positions : signatureRefs (σ := σ) sig.params 0 = σ.rowRefs fn
  form : ((∃ row, windowRows.find? (·.op.spelling == op) = some row) ∧ σ.rowRefs fn ≠ []) ∨
    (windowRows.find? (·.op.spelling == op) = none ∧
      ∀ x ty, (x, ty, true) ∈ sig.params → ∃ mode, sig.ranges.lookup x = some mode)

/-- A library function that is a row of the window table evaluated that row
where a call of it returned: at the operands its entry had the row gives a
result and every window. #2452 proves it of the definitions the reader links, with
`TableRowsFollowed` of the same execution. -/
def TableRowsEvaluated (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop :=
  ∀ m₀ s₀ st₀ f₀ m s st f fn sig ty written,
    SuppliedRuns (R := R) src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written →
    ∀ store evs rs, execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store evs (.ret rs) →
    ∀ op row, (R.setting src).rowOp fn = some op → windowRows.find? (·.op.spelling == op) = some row →
      (R.setting src).rowRefs fn ≠ [] →
      completeWindows (R.setting src) op m₀.store (R.enteredWith src sig m₀ s₀ f₀) = true

/-- What a returned library call takes of the program. The program
reader gives `slots`, `regions`, `records`, `shapes` and `operations`
(`DescribeProof/Returns/ProgramWindows.lean`). -/
structure SuppliedTables (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop where
  writes : SuppliedWriteReading R src
  records : WindowRecords.RecordRows (R.setting src)
  shapes : WindowResultsShaped (R.setting src)
  operations : ∀ pt name op sig ty written, (R.layout src).supplied pt = some name →
    (R.setting src).rowOp name = some op → R.declaration src name = some (sig, ty, written) →
      SuppliedOperation (R.setting src) name op sig
  evaluated : TableRowsEvaluated R src env start

end Kernel.DescribeProof.Returns
