module

public import Whitefoot.Prelude.Supplied
public import Whitefoot.PartUpdates

/-! # PRE-1 statements at the interfaces with L2, L4, L5 and L6 -/

@[expose] public section


namespace Kernel.Prelude

/-- The literal inventory is the entire grammar reader's result, including
contract subtrees. Every contract projects to a block. The syntax check
also compares the input lines with the current appendix on disk. -/
def InventoryAgreement : Prop :=
  readFunctions functionLines = some functions ∧
  (functions.map (·.name)).Nodup ∧ ∀ f ∈ functions, f.block.isSome = true

/-- Runtime discriminants and payload positions of operation results. -/
def ConstructorEncoding : Prop :=
  variantValue "True" [] = some (.bool true) ∧
  variantValue "False" [] = some (.bool false) ∧
  variantValue "Open" [] = some (.agg false 0 .nil) ∧
  variantValue "Written" [] = some (.agg false 1 .nil) ∧
  variantValue "Killed" [] = some (.agg false 2 .nil) ∧
  variantValue "None" [] = some (.agg false 0 .nil) ∧
  ∀ v, variantValue "Some" [v] = some (.agg false 1 (.full v .nil))

theorem constructorEncoding : ConstructorEncoding :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Even the absent key is readable, and so is every number of a map's
lengths. A hole made by a machine consumption is distinct from that value. The sparse support counts handles with their
multiplicities, including repeated handles of the same object. -/
def EntryStorage : Prop :=
  (∀ k, Sparse.bytes (Sparse.index k) = k) ∧
  (∀ i, (Sparse.nil false).get i = some (.agg false 0 .nil)) ∧
  (∀ i, (Sparse.nil true).get i = some (u64V i)) ∧
  (∀ k i, Sparse.unpack k i (some .nil) = none) ∧
  (∀ (s : Sparse) i w v, s.set? i w = some v →
    ∃ s' : Sparse, v = .keyed s' ∧ ∀ j, s'.get j = if j = i then w else s.get j) ∧
  (∀ o (s : Sparse) i w, (s.put i w).handles.count o + Sparse.count o (s.find? i) =
    s.handles.count o + Sparse.count o w) ∧
  ∀ (rest : Path) (i : Nat) (w w' : Owned) (x : Option Owned),
    w.setAt (i :: rest) x = some w' →
    w'.at? (i :: rest) = x ∧ ∀ q : Path, ¬ (i :: rest) <+: q → ¬ q <+: (i :: rest) →
      w'.at? q = w.at? q

theorem entryStorage : EntryStorage :=
  ⟨Sparse.bytes_index, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => Sparse.set_spec h,
    Sparse.put_count, Owned.setAt_reads⟩

/-- The path value which survives reference transfer and a loop header
recovers the entire key sequence, including empty and prefix keys. -/
def SelectionEncoding : Prop :=
  ∀ ks : KeySet, KeySet.capturedKeys ks.capture = some ks.keys

theorem selectionEncoding : SelectionEncoding := KeySet.capturedKeys_capture

/-- Equal selected targets never excuse a mismatch of selector places.
This includes the case where both sets are empty. -/
def SelectorAgreement : Prop :=
  ∀ (T : Type) [DecidableEq T] (b : RefCapture T) tc val st act ts support,
    b.matchesRecord tc val st act ts support = true → support.selectors = b.selectors

theorem selectorAgreement : SelectorAgreement := by
  intro T inst b tc val st act ts support h
  unfold RefCapture.matchesRecord at h
  split at h
  · cases h
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- At admitted, redirected places the row implements the same store
operation as OP-11, including when the two reads name the same place. -/
def ExchangeAgreement : Prop :=
  ∀ (P : Type) (r : StrandReach) (p q : Place) (s : Store) (acc : List RowEvent)
    (next : Row P) (a b : Held) (mid after : Store),
    let x := p.redirectBy r.redirect
    let y := q.redirectBy r.redirect
    s.get? x = some a → s.get? y = some b →
    s.put x (some b) = some mid → mid.put y (some a) = some after →
    Access.defined ⟨.read, x, false, false, []⟩ s r.holding = true →
    Access.defined ⟨.read, y, false, false, []⟩ s r.holding = true →
    Access.defined ⟨.write, x, false, false, []⟩ s r.writeHolding = true →
    Access.defined ⟨.write, y, false, false, []⟩ mid r.writeHolding = true →
    exchange s x y = some after ∧
      ∃ es, execRow r (.exchange p q next) s acc = execRow r next after es

theorem exchangeAgreement : ExchangeAgreement := fun P => execExchange (P := P)

/-- For every linked program, each supplied entry and its continuations
belong to its function, with no escape into source points, no other
calls, and exactly the declared number of returned values. -/
def LinkedEntriesConfined : Prop :=
  ∀ (P : Type) (inv : Inventory) (inputs : Inputs) (start : P) (apps : List Application)
    (source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P))
    (indirect : P → Bool) (code : LinkedCode P) (src : Realization Ty P) (val : Machine (CallPoint P) →
      Frame (CallPoint P) → Valuation),
    LinkedCode.ofInstances inv inputs start apps source indirect = some code →
    SuppliedCodeConfined code (code.definitions.map (·.fn)) (code.realization src val)

end Kernel.Prelude
